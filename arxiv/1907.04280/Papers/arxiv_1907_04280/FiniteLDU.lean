module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur Complements and Finite $LDU$ and Cholesky Factorizations

Formalization of Sections 2.1–2.2 (`paper.tex:204-369`, Propositions 1–2) of Manuel Mañas's
lecture notes *"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"*
(`arXiv:1907.04280`):

1. **Schur complement $LDU$ block factorization**: `schurComplement_ldu_factorization`.
2. **Unitriangular finite matrix calculus**: `det_of_finUnitLower`, `det_of_finUnitUpper`,
   `finUnitLower_mul`, `finUnitUpper_mul`, `finUnitLower_inv`, `finUnitUpper_inv`,
   `finLDU_unique_aux`, `finLDU_submatrix_le`, `finLDU_diag_eq_quasiDetLast`.
3. **Finite $LDU$ existence, uniqueness, and rank-$r$ partial $LU$ factorization**:
   `existsUnique_finLDU_of_leadingPrincipal_det_ne_zero`, `isUnit_of_hasFinLDU`,
   `finLDU_iff_leadingPrincipal_det_ne_zero`, `finLDU_of_rank_leadingPrincipal`,
   `finLDU_rank_converse_false`.
4. **Symmetric, Hermitian, and positive-definite Cholesky factorizations**:
   `cholesky_symm_of_finLDU`, `cholesky_hermitian_of_finLDU`, `cholesky_posDef_hermitian`,
   `cholesky_posDef_real`.

## Main declarations

* `Papers.arxiv_1907_04280.schurComplement_ldu_factorization`
* `Papers.arxiv_1907_04280.det_of_finUnitLower`,
  `Papers.arxiv_1907_04280.det_of_finUnitUpper`
* `Papers.arxiv_1907_04280.existsUnique_finLDU_of_leadingPrincipal_det_ne_zero`
* `Papers.arxiv_1907_04280.isUnit_of_hasFinLDU`,
  `Papers.arxiv_1907_04280.finLDU_iff_leadingPrincipal_det_ne_zero`,
  `Papers.arxiv_1907_04280.finLDU_of_rank_leadingPrincipal`,
  `Papers.arxiv_1907_04280.finLDU_rank_converse_false`
* `Papers.arxiv_1907_04280.cholesky_symm_of_finLDU`,
  `Papers.arxiv_1907_04280.cholesky_hermitian_of_finLDU`,
  `Papers.arxiv_1907_04280.cholesky_posDef_hermitian`,
  `Papers.arxiv_1907_04280.cholesky_posDef_real`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`):
  - Sections 2.1–2.2 (`paper.tex:204-369`, Propositions 1–2): existence and uniqueness of finite
    $LDU$ factorizations via leading principal minors, rank-$r$ partial $LU$ factorization, Schur
    complement block factorizations, and symmetric, Hermitian, and positive-definite Cholesky
    decompositions.

## Formalization notes

* At `paper.tex:235` (Section 2.1), uniqueness of finite $LDU$ requires nonsingularity
  (`∀ i, d i ≠ 0`, as in `HasFinLDU` and `finLDU_unique_aux`); singular matrices such as
  `diag(0, 1)` admit non-unique unit-triangular $LDU$ decompositions.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Schur Complement Block Factorization and Finite Unitriangular Calculus -/

section FiniteLDUAndSchur

variable {K : Type*} [Field K]

/-- Block $LDU$ factorization around an invertible `(1,1)` block `A` (`paper.tex:270-287`). -/
theorem schurComplement_ldu_factorization {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {A : Matrix p p K} (B : Matrix p q K) (C : Matrix q p K)
    (D : Matrix q q K) (hA : IsUnit A) :
    Matrix.fromBlocks A B C D =
      Matrix.blockLowerShear (C * A⁻¹) *
        Matrix.fromBlocks A 0 0 (schurComplement₁₁ A B C D) *
        Matrix.blockUpperShear (A⁻¹ * B) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [schurComplement₁₁_def, ← Matrix.genSchurComplement₁₁_def]
  exact Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ D
    (Matrix.nonsing_inv_mul_cancel_right A C hAdet)
    (by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left A B hAdet])

/-- Every unit lower triangular `N × N` matrix has determinant `1`. -/
theorem det_of_finUnitLower {N : ℕ} {L : Matrix (Fin N) (Fin N) K}
    (hL : IsFinUnitLower L) : L.det = 1 := by
  rw [isFinUnitLower_iff] at hL
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (-1) ^ i.succ.val * L 0 i.succ *
        (L.submatrix Fin.succ i.succ.succAbove).det = 0 :=
      sum_eq_zero fun i _ ↦ by rw [hL.1 0 i.succ (Fin.succ_pos i), mul_zero, zero_mul]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hL.2 0, one_mul, Fin.succAbove_zero]
    exact ih ⟨fun i j hij ↦ hL.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij), fun i ↦ hL.2 i.succ⟩

/-- Every unit upper triangular `N × N` matrix has determinant `1`. -/
theorem det_of_finUnitUpper {N : ℕ} {U : Matrix (Fin N) (Fin N) K}
    (hU : IsFinUnitUpper U) : U.det = 1 := by
  rw [isFinUnitUpper_iff] at hU
  rw [← Matrix.det_transpose]
  exact det_of_finUnitLower ((isFinUnitLower_iff Uᵀ).mpr
    ⟨fun i j hij ↦ hU.1 j i hij, fun i ↦ hU.2 i⟩)

/-- The product of two unit lower triangular matrices is unit lower triangular. -/
theorem finUnitLower_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) K}
    (hA : IsFinUnitLower A) (hB : IsFinUnitLower B) : IsFinUnitLower (A * B) := by
  have hA' := (isFinUnitLower_iff A).mp hA
  have hB' := (isFinUnitLower_iff B).mp hB
  refine (isFinUnitLower_iff (A * B)).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]; refine sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge i k with hik | hik
    · rw [hA'.1 i k hik, zero_mul]
    · rw [hB'.1 k j (lt_of_le_of_lt hik hij), mul_zero]
  · rw [Matrix.mul_apply, sum_eq_single i]
    · rw [hA'.2 i, hB'.2 i, mul_one]
    · intro k _ hki; rcases lt_or_gt_of_ne hki with h1 | h2
      · rw [hB'.1 k i h1, mul_zero]
      · rw [hA'.1 i k h2, zero_mul]
    · intro hi; exact absurd (mem_univ i) hi

/-- The product of two unit upper triangular matrices is unit upper triangular. -/
theorem finUnitUpper_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) K}
    (hA : IsFinUnitUpper A) (hB : IsFinUnitUpper B) : IsFinUnitUpper (A * B) := by
  have hA' := (isFinUnitUpper_iff A).mp hA
  have hB' := (isFinUnitUpper_iff B).mp hB
  refine (isFinUnitUpper_iff (A * B)).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]; refine sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k i with hki | hki
    · rw [hA'.1 i k hki, zero_mul]
    · rw [hB'.1 k j (lt_of_lt_of_le hji hki), mul_zero]
  · rw [Matrix.mul_apply, sum_eq_single i]
    · rw [hA'.2 i, hB'.2 i, mul_one]
    · intro k _ hki; rcases lt_or_gt_of_ne hki with h1 | h2
      · rw [hA'.1 i k h1, zero_mul]
      · rw [hB'.1 k i h2, mul_zero]
    · intro hi; exact absurd (mem_univ i) hi

/-- The inverse of a unit lower triangular matrix is unit lower triangular. -/
theorem finUnitLower_inv {N : ℕ} {L : Matrix (Fin N) (Fin N) K}
    (hL : IsFinUnitLower L) : IsFinUnitLower L⁻¹ := by
  have hL' := (isFinUnitLower_iff L).mp hL
  have hdet : IsUnit L.det := by rw [det_of_finUnitLower hL]; exact isUnit_one
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdet
  have hlt : ∀ i j : Fin N, i < j → L⁻¹ i j = 0 := by
    intro i j hij
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      have h0 : (L * L⁻¹) i j = 0 := by rw [hmul, Matrix.one_apply_ne hij.ne]
      rw [Matrix.mul_apply, sum_eq_single i] at h0
      · rwa [hL'.2 i, one_mul] at h0
      · intro x _ hxi; rcases lt_or_gt_of_ne hxi with hxlt | hxgt
        · rw [ih x.val (hi ▸ hxlt) x (lt_trans hxlt hij) rfl, mul_zero]
        · rw [hL'.1 i x hxgt, zero_mul]
      · intro hi'; exact absurd (mem_univ i) hi'
  refine (isFinUnitLower_iff L⁻¹).mpr ⟨hlt, fun i ↦ ?_⟩
  have h1 : (L * L⁻¹) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, sum_eq_single i] at h1
  · rwa [hL'.2 i, one_mul] at h1
  · intro x _ hxi; rcases lt_or_gt_of_ne hxi with hxlt | hxgt
    · rw [hlt x i hxlt, mul_zero]
    · rw [hL'.1 i x hxgt, zero_mul]
  · intro hi'; exact absurd (mem_univ i) hi'

/-- The inverse of a unit upper triangular matrix is unit upper triangular. -/
theorem finUnitUpper_inv {N : ℕ} {U : Matrix (Fin N) (Fin N) K}
    (hU : IsFinUnitUpper U) : IsFinUnitUpper U⁻¹ := by
  have hU' := (isFinUnitUpper_iff U).mp hU
  have hdet : IsUnit U.det := by rw [det_of_finUnitUpper hU]; exact isUnit_one
  have hLT : IsFinUnitLower Uᵀ :=
    (isFinUnitLower_iff Uᵀ).mpr ⟨fun i j hij ↦ hU'.1 j i hij, fun i ↦ hU'.2 i⟩
  have hinv := (isFinUnitLower_iff Uᵀ⁻¹).mp (finUnitLower_inv hLT)
  have hTinv : Uᵀ⁻¹ = U⁻¹ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hdet, Matrix.transpose_one]
  rw [hTinv] at hinv
  exact (isFinUnitUpper_iff U⁻¹).mpr ⟨fun i j hij ↦ hinv.1 j i hij, fun i ↦ hinv.2 i⟩

/-- Uniqueness of regular finite $LDU$ factors (`paper.tex:235`). -/
theorem finLDU_unique_aux {N : ℕ} {M L₁ U₁ L₂ U₂ : Matrix (Fin N) (Fin N) K}
    {d₁ d₂ : Fin N → K} (hL₁ : IsFinUnitLower L₁) (hU₁ : IsFinUnitUpper U₁)
    (hd₁ : ∀ i, d₁ i ≠ 0) (hM₁ : M = L₁ * Matrix.diagonal d₁ * U₁)
    (hL₂ : IsFinUnitLower L₂) (hU₂ : IsFinUnitUpper U₂)
    (hd₂ : ∀ i, d₂ i ≠ 0) (hM₂ : M = L₂ * Matrix.diagonal d₂ * U₂) :
    L₁ = L₂ ∧ d₁ = d₂ ∧ U₁ = U₂ := by
  have hL₂_det : IsUnit L₂.det := by rw [det_of_finUnitLower hL₂]; exact isUnit_one
  have hU₁_det : IsUnit U₁.det := by rw [det_of_finUnitUpper hU₁]; exact isUnit_one
  have hLprod := (isFinUnitLower_iff (L₂⁻¹ * L₁)).mp
    (finUnitLower_mul (finUnitLower_inv hL₂) hL₁)
  have hUprod := (isFinUnitUpper_iff (U₂ * U₁⁻¹)).mp
    (finUnitUpper_mul hU₂ (finUnitUpper_inv hU₁))
  have hcross : (L₂⁻¹ * L₁) * Matrix.diagonal d₁ = Matrix.diagonal d₂ * (U₂ * U₁⁻¹) := by
    calc
      (L₂⁻¹ * L₁) * Matrix.diagonal d₁
        = L₂⁻¹ * (L₁ * Matrix.diagonal d₁ * U₁) * U₁⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv U₁ hU₁_det, Matrix.mul_one]
      _ = L₂⁻¹ * (L₂ * Matrix.diagonal d₂ * U₂) * U₁⁻¹ := by rw [← hM₁, hM₂]
      _ = Matrix.diagonal d₂ * (U₂ * U₁⁻¹) := by
            simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L₂ hL₂_det, Matrix.one_mul]
  have h_entry : ∀ i j : Fin N, (L₂⁻¹ * L₁) i j * d₁ j = d₂ i * (U₂ * U₁⁻¹) i j := fun i j ↦ by
    have hij := congrFun (congrFun hcross i) j
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using hij
  have hd_eq : d₁ = d₂ := funext fun i ↦ by
    have h := h_entry i i; rwa [hLprod.2 i, hUprod.2 i, one_mul, mul_one] at h
  have hLprod_eq : L₂⁻¹ * L₁ = 1 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hLprod.1 i j hij, Matrix.one_apply_ne hij.ne]
    · rw [hLprod.2 i, Matrix.one_apply_eq]
    · have h := h_entry i j; rw [hUprod.1 i j hij, mul_zero] at h
      rw [Matrix.one_apply_ne hij.ne']; exact (mul_eq_zero.mp h).resolve_right (hd₁ j)
  have hUprod_eq : U₂ * U₁⁻¹ = 1 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hij
    · have h := h_entry i j; rw [hLprod.1 i j hij, zero_mul] at h
      rw [Matrix.one_apply_ne hij.ne]; exact (mul_eq_zero.mp h.symm).resolve_left (hd₂ i)
    · rw [hUprod.2 i, Matrix.one_apply_eq]
    · rw [hUprod.1 i j hij, Matrix.one_apply_ne hij.ne']
  refine ⟨?_, hd_eq, ?_⟩
  · have h := congrArg (fun X ↦ L₂ * X) hLprod_eq
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L₂ hL₂_det,
      Matrix.one_mul, Matrix.mul_one] at h
  · have h := congrArg (fun X ↦ X * U₁) hUprod_eq
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul U₁ hU₁_det, Matrix.mul_one, Matrix.one_mul] at h
    exact h.symm

/-- Leading principal truncation of a finite $LDU$ factorization is the $LDU$ factorization of
the leading principal submatrices. -/
theorem finLDU_submatrix_le {N k : ℕ} (hk : k ≤ N)
    {M L U : Matrix (Fin N) (Fin N) K} {d : Fin N → K}
    (hL : IsFinUnitLower L) (hM : M = L * Matrix.diagonal d * U) :
    M.submatrix (Fin.castLE hk) (Fin.castLE hk) =
      (L.submatrix (Fin.castLE hk) (Fin.castLE hk)) *
        Matrix.diagonal (fun i : Fin k ↦ d (Fin.castLE hk i)) *
        (U.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  have hL' := (isFinUnitLower_iff L).mp hL
  ext a b
  have hab := congrFun (congrFun hM (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal] at hab ⊢
  rw [hab, sum_fin_eq_sum_range, sum_fin_eq_sum_range, ← sum_subset (range_mono hk)]
  · refine sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
    simp [hm, Nat.lt_of_lt_of_le hm hk]
  · intro m hm hknot; rw [mem_range] at hm hknot
    simp only [hm, ↓reduceDIte]
    have hzero : L (Fin.castLE hk a) ⟨m, hm⟩ = 0 :=
      hL'.1 (Fin.castLE hk a) ⟨m, hm⟩ (by simp [Fin.lt_def]; omega)
    rw [sum_eq_zero]
    · simp
    · intro x _; by_cases hx : x = ⟨m, hm⟩
      · subst hx; simp [hzero]
      · simp [hx]

/-- Each diagonal entry `d i` in a finite $LDU$ factorization equals the scalar Schur complement
`quasiDetLast` of the `(i + 1) × (i + 1)` leading principal submatrix (`paper.tex:363-368`). -/
theorem finLDU_diag_eq_quasiDetLast {N : ℕ} {M L U : Matrix (Fin N) (Fin N) K}
    {d : Fin N → K} (hL : IsFinUnitLower L) (hU : IsFinUnitUpper U) (hd : ∀ i, d i ≠ 0)
    (hM : M = L * Matrix.diagonal d * U) (i : Fin N) :
    d i = quasiDetLast
      (M.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt))
        (Fin.castLE (Nat.succ_le_of_lt i.isLt))) := by
  have hL' := (isFinUnitLower_iff L).mp hL
  have hU' := (isFinUnitUpper_iff U).mp hU
  let hk := Nat.succ_le_of_lt i.isLt
  let M' := M.submatrix (Fin.castLE hk) (Fin.castLE hk)
  let L' := L.submatrix (Fin.castLE hk) (Fin.castLE hk)
  let U' := U.submatrix (Fin.castLE hk) (Fin.castLE hk)
  let d' : Fin (i.val + 1) → K := fun a ↦ d (Fin.castLE hk a)
  have hM' : M' = L' * Matrix.diagonal d' * U' := finLDU_submatrix_le hk hL hM
  have hL0 : ∀ a : Fin i.val, L' a.castSucc (Fin.last i.val) = 0 :=
    fun a ↦ hL'.1 _ _ (Fin.castSucc_lt_last a)
  have hU0 : ∀ b : Fin i.val, U' (Fin.last i.val) b.castSucc = 0 :=
    fun b ↦ hU'.1 _ _ (Fin.castSucc_lt_last b)
  have hL1 : L' (Fin.last i.val) (Fin.last i.val) = 1 := hL'.2 _
  have hU1 : U' (Fin.last i.val) (Fin.last i.val) = 1 := hU'.2 _
  let A : Matrix (Fin i.val) (Fin i.val) K := M'.submatrix Fin.castSucc Fin.castSucc
  let LA : Matrix (Fin i.val) (Fin i.val) K := fun a b ↦ L' a.castSucc b.castSucc
  let UA : Matrix (Fin i.val) (Fin i.val) K := fun a b ↦ U' a.castSucc b.castSucc
  let dA : Fin i.val → K := fun a ↦ d' a.castSucc
  let lrow : Matrix (Fin 1) (Fin i.val) K := fun _ b ↦ L' (Fin.last i.val) b.castSucc
  let ucol : Matrix (Fin i.val) (Fin 1) K := fun a _ ↦ U' a.castSucc (Fin.last i.val)
  let B : Matrix (Fin i.val) (Fin 1) K := fun a _ ↦ M' a.castSucc (Fin.last i.val)
  let C : Matrix (Fin 1) (Fin i.val) K := fun _ b ↦ M' (Fin.last i.val) b.castSucc
  have hLA_det : IsUnit LA.det := by
    rw [det_of_finUnitLower ((isFinUnitLower_iff LA).mpr
      ⟨fun a b hab ↦ hL'.1 _ _ hab, fun a ↦ hL'.2 _⟩)]; exact isUnit_one
  have hUA_det : IsUnit UA.det := by
    rw [det_of_finUnitUpper ((isFinUnitUpper_iff UA).mpr
      ⟨fun a b hab ↦ hU'.1 _ _ hab, fun a ↦ hU'.2 _⟩)]; exact isUnit_one
  have hdA_det : IsUnit (Matrix.diagonal dA).det := by
    rw [Matrix.det_diagonal]; exact IsUnit.mk0 _ (prod_ne_zero_iff.mpr fun a _ ↦ hd _)
  have hldu : ∀ {m p q : ℕ} (X : Matrix (Fin m) (Fin p) K) (v : Fin p → K)
      (Y : Matrix (Fin p) (Fin q) K) (a : Fin m) (b : Fin q),
      (X * Matrix.diagonal v * Y) a b = ∑ k : Fin p, X a k * v k * Y k b :=
    fun X v Y a b ↦ by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte]
  have hA_eq : A = LA * Matrix.diagonal dA * UA := by
    ext a b; have hab := congrFun (congrFun hM' a.castSucc) b.castSucc
    change M' a.castSucc b.castSucc = (LA * Matrix.diagonal dA * UA) a b
    rw [hab, hldu, hldu, Fin.sum_univ_castSucc]
    simp only [hL0, zero_mul, add_zero, LA, UA, dA]
  have hB_eq : B = LA * Matrix.diagonal dA * ucol := by
    ext a z; fin_cases z; have hab := congrFun (congrFun hM' a.castSucc) (Fin.last i.val)
    change M' a.castSucc (Fin.last i.val) = (LA * Matrix.diagonal dA * ucol) a 0
    rw [hab, hldu, hldu, Fin.sum_univ_castSucc]
    simp only [hL0, zero_mul, add_zero, LA, dA, ucol]
  have hC_eq : C = lrow * Matrix.diagonal dA * UA := by
    ext z b; fin_cases z; have hab := congrFun (congrFun hM' (Fin.last i.val)) b.castSucc
    change M' (Fin.last i.val) b.castSucc = (lrow * Matrix.diagonal dA * UA) 0 b
    rw [hab, hldu, hldu, Fin.sum_univ_castSucc]
    simp only [hU0, mul_zero, add_zero, lrow, dA, UA]
  have hlast_eq : M' (Fin.last i.val) (Fin.last i.val) =
      (lrow * Matrix.diagonal dA * ucol) 0 0 + d i := by
    have hab := congrFun (congrFun hM' (Fin.last i.val)) (Fin.last i.val)
    have hlast_idx : Fin.castLE hk (Fin.last i.val) = i := by ext; simp
    rw [hab, hldu, hldu, Fin.sum_univ_castSucc]
    simp only [hL1, hU1, mul_one, one_mul, lrow, dA, ucol, d', hlast_idx]
  have hAinv : A⁻¹ = UA⁻¹ * (Matrix.diagonal dA)⁻¹ * LA⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [hA_eq]
    calc
      LA * Matrix.diagonal dA * UA * (UA⁻¹ * (Matrix.diagonal dA)⁻¹ * LA⁻¹)
        = LA * (Matrix.diagonal dA * (UA * UA⁻¹) * (Matrix.diagonal dA)⁻¹) * LA⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = LA * (Matrix.diagonal dA * (Matrix.diagonal dA)⁻¹) * LA⁻¹ := by
            rw [Matrix.mul_nonsing_inv UA hUA_det, Matrix.mul_one]
      _ = LA * LA⁻¹ := by rw [Matrix.mul_nonsing_inv (Matrix.diagonal dA) hdA_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv LA hLA_det
  have hCAB : C * A⁻¹ * B = lrow * Matrix.diagonal dA * ucol := by
    rw [hC_eq, hB_eq, hAinv]
    calc
      lrow * Matrix.diagonal dA * UA * (UA⁻¹ * (Matrix.diagonal dA)⁻¹ * LA⁻¹) *
          (LA * Matrix.diagonal dA * ucol)
        = lrow * (Matrix.diagonal dA * (UA * UA⁻¹) * (Matrix.diagonal dA)⁻¹) *
            (LA⁻¹ * LA) * Matrix.diagonal dA * ucol := by simp only [Matrix.mul_assoc]
      _ = lrow * (Matrix.diagonal dA * (Matrix.diagonal dA)⁻¹) * Matrix.diagonal dA * ucol := by
            rw [Matrix.mul_nonsing_inv UA hUA_det, Matrix.mul_one,
              Matrix.nonsing_inv_mul LA hLA_det, Matrix.mul_one]
      _ = lrow * Matrix.diagonal dA * ucol := by
            rw [Matrix.mul_nonsing_inv (Matrix.diagonal dA) hdA_det, Matrix.mul_one]
  have h00 : (C * A⁻¹ * B) 0 0 = (lrow * Matrix.diagonal dA * ucol) 0 0 :=
    congrFun (congrFun hCAB 0) 0
  have hCAB_sum : (C * A⁻¹ * B) 0 0 =
      ∑ a : Fin i.val, ∑ b : Fin i.val,
        M' (Fin.last i.val) a.castSucc * (A⁻¹ a b) * M' b.castSucc (Fin.last i.val) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, sum_mul]
    exact Finset.sum_comm
  rw [quasiDetLast_def]
  change d i = M' (Fin.last i.val) (Fin.last i.val) -
    ∑ a : Fin i.val, ∑ b : Fin i.val,
      M' (Fin.last i.val) a.castSucc * (A⁻¹ a b) * M' b.castSucc (Fin.last i.val)
  rw [← hCAB_sum, h00, hlast_eq]; ring

end FiniteLDUAndSchur

/-! ### 2. Existence and Uniqueness of Finite $LDU$ and Rank-$r$ $LU$ Factorizations -/

section FiniteLDUExistence

variable {K : Type*} [Field K]

/-- Existence and uniqueness of regular $LDU$ factorization for any `N × N` matrix whose leading
principal minors are all nonzero, with diagonal entries given by scalar Schur complements
(`paper.tex:228-236, 302-369`). -/
theorem existsUnique_finLDU_of_leadingPrincipal_det_ne_zero {N : ℕ}
    {M : Matrix (Fin N) (Fin N) K}
    (hdet : ∀ (k : ℕ) (hk : k ≤ N), (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) :
    ∃ (L U : Matrix (Fin N) (Fin N) K) (d : Fin N → K),
      IsFinUnitLower L ∧ IsFinUnitUpper U ∧ (∀ i : Fin N, d i ≠ 0) ∧
      M = L * Matrix.diagonal d * U ∧
      (∀ i : Fin N,
        d i = quasiDetLast
          (M.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt))
            (Fin.castLE (Nat.succ_le_of_lt i.isLt)))) ∧
      ∀ (L' U' : Matrix (Fin N) (Fin N) K) (d' : Fin N → K),
        IsFinUnitLower L' → IsFinUnitUpper U' → (∀ i : Fin N, d' i ≠ 0) →
        M = L' * Matrix.diagonal d' * U' →
        L' = L ∧ d' = d ∧ U' = U := by
  suffices hex : ∃ (L U : Matrix (Fin N) (Fin N) K) (d : Fin N → K),
      IsFinUnitLower L ∧ IsFinUnitUpper U ∧ (∀ i : Fin N, d i ≠ 0) ∧
      M = L * Matrix.diagonal d * U by
    obtain ⟨L, U, d, hL, hU, hd, hM⟩ := hex
    exact ⟨L, U, d, hL, hU, hd, hM, fun i ↦ finLDU_diag_eq_quasiDetLast hL hU hd hM i,
      fun L' U' d' hL' hU' hd' hM' ↦ finLDU_unique_aux hL' hU' hd' hM' hL hU hd hM⟩
  induction N with
  | zero =>
    refine ⟨1, 1, Fin.elim0,
      (isFinUnitLower_iff 1).mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      (isFinUnitUpper_iff 1).mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    let M₀ : Matrix (Fin n) (Fin n) K := M.submatrix Fin.castSucc Fin.castSucc
    have hdet₀ : ∀ (k : ℕ) (hk : k ≤ n),
        (M₀.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := fun k hk ↦ by
      have hsub : M₀.submatrix (Fin.castLE hk) (Fin.castLE hk) =
          M.submatrix (Fin.castLE (Nat.le_succ_of_le hk))
            (Fin.castLE (Nat.le_succ_of_le hk)) := rfl
      rw [hsub]; exact hdet k (Nat.le_succ_of_le hk)
    obtain ⟨L₀, U₀, d₀, hL₀, hU₀, hd₀, hM₀⟩ := ih hdet₀
    have hL₀' := (isFinUnitLower_iff L₀).mp hL₀
    have hU₀' := (isFinUnitUpper_iff U₀).mp hU₀
    have hL₀_det : IsUnit L₀.det := by rw [det_of_finUnitLower hL₀]; exact isUnit_one
    have hU₀_det : IsUnit U₀.det := by rw [det_of_finUnitUpper hU₀]; exact isUnit_one
    have hd₀_det : IsUnit (Matrix.diagonal d₀).det := by
      rw [Matrix.det_diagonal]; exact IsUnit.mk0 _ (prod_ne_zero_iff.mpr fun i _ ↦ hd₀ i)
    let r : Fin n → K := fun j ↦ M (Fin.last n) j.castSucc
    let c : Fin n → K := fun i ↦ M i.castSucc (Fin.last n)
    let lrow : Fin n → K := (r ᵥ* U₀⁻¹) ᵥ* (Matrix.diagonal d₀)⁻¹
    let ucol : Fin n → K := (Matrix.diagonal d₀)⁻¹ *ᵥ (L₀⁻¹ *ᵥ c)
    let dn : K := M (Fin.last n) (Fin.last n) - lrow ⬝ᵥ (Matrix.diagonal d₀ *ᵥ ucol)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Fin.lastCases (Fin.lastCases 1 lrow) (fun i ↦ Fin.lastCases 0 (fun j ↦ L₀ i j))
    let d : Fin (n + 1) → K := Fin.lastCases dn d₀
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) (fun i ↦ Fin.lastCases (ucol i) (fun j ↦ U₀ i j))
    have hL : IsFinUnitLower L := by
      refine (isFinUnitLower_iff L).mpr ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · cases a using Fin.lastCases with
        | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
        | cast i => cases b using Fin.lastCases with
          | last => simp [L]
          | cast j => simp [L, hL₀'.1 i j (Fin.castSucc_lt_castSucc_iff.mp hab)]
      · cases a using Fin.lastCases <;> simp [L, hL₀'.2]
    have hU : IsFinUnitUpper U := by
      refine (isFinUnitUpper_iff U).mpr ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · cases a using Fin.lastCases with
        | last => cases b using Fin.lastCases with
          | last => exact absurd hab (lt_irrefl _)
          | cast j => simp [U]
        | cast i => cases b using Fin.lastCases with
          | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
          | cast j => simp [U, hU₀'.1 i j (Fin.castSucc_lt_castSucc_iff.mp hab)]
      · cases a using Fin.lastCases <;> simp [U, hU₀'.2]
    have hM_eq : M = L * Matrix.diagonal d * U := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte]
      rw [Fin.sum_univ_castSucc]
      cases a using Fin.lastCases with
      | last => cases b using Fin.lastCases with
        | last =>
          simp only [L, U, d, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, one_mul, dn,
            dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq,
            mem_univ, ↓reduceIte, mul_assoc]
          ring
        | cast j =>
          simp only [L, U, d, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
          have h1 : (lrow ᵥ* (Matrix.diagonal d₀ * U₀)) j = r j := by
            have hlrow_d : lrow ᵥ* Matrix.diagonal d₀ = r ᵥ* U₀⁻¹ := by
              dsimp only [lrow]
              rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hd₀_det, Matrix.vecMul_one]
            rw [← Matrix.vecMul_vecMul, hlrow_d, Matrix.vecMul_vecMul,
              Matrix.nonsing_inv_mul U₀ hU₀_det, Matrix.vecMul_one]
          simpa [r, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, mul_assoc] using h1.symm
      | cast i => cases b using Fin.lastCases with
        | last =>
          simp only [L, U, d, Fin.lastCases_castSucc, Fin.lastCases_last]
          have h1 : ((L₀ * Matrix.diagonal d₀) *ᵥ ucol) i = c i := by
            have hd_ucol : Matrix.diagonal d₀ *ᵥ ucol = L₀⁻¹ *ᵥ c := by
              dsimp only [ucol]
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd₀_det, Matrix.one_mulVec]
            rw [← Matrix.mulVec_mulVec, hd_ucol, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv L₀ hL₀_det, Matrix.one_mulVec]
          simpa [c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using h1.symm
        | cast j =>
          have hij := congrFun (congrFun hM₀ i) j
          simp only [M₀, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hij
          simpa [L, U, d] using hij
    have hdn : dn ≠ 0 := by
      intro hdn0
      have hdetM := congrArg Matrix.det hM_eq
      rw [Matrix.det_mul, Matrix.det_mul, det_of_finUnitLower hL, det_of_finUnitUpper hU,
        Matrix.det_diagonal, one_mul, mul_one, Fin.prod_univ_castSucc] at hdetM
      simp only [d, Fin.lastCases_last, hdn0, mul_zero] at hdetM
      have hM_all := hdet (n + 1) le_rfl
      have hsub : M.submatrix (Fin.castLE (le_rfl : n + 1 ≤ n + 1)) (Fin.castLE le_rfl) = M := by
        ext a b; rfl
      rw [hsub] at hM_all; exact hM_all hdetM
    refine ⟨L, U, d, hL, hU, fun i ↦ ?_, hM_eq⟩
    cases i using Fin.lastCases with
    | last => simpa [d] using hdn
    | cast i => simpa [d] using hd₀ i

/-- Any `N × N` matrix admitting a regular $LDU$ factorization is invertible. -/
theorem isUnit_of_hasFinLDU {N : ℕ} {M : Matrix (Fin N) (Fin N) K} (hM : HasFinLDU M) :
    IsUnit M := by
  obtain ⟨L, U, d, hL, hU, hd, hfac⟩ := (hasFinLDU_iff M).mp hM
  rw [Matrix.isUnit_iff_isUnit_det, hfac, Matrix.det_mul, Matrix.det_mul,
    det_of_finUnitLower hL, det_of_finUnitUpper hU, Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.mk0 _ (prod_ne_zero_iff.mpr fun i _ ↦ hd i)

/-- An `N × N` matrix admits a regular $LDU$ factorization if and only if all its leading
principal minors are nonzero (`paper.tex:230`). -/
theorem finLDU_iff_leadingPrincipal_det_ne_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) K} :
    HasFinLDU M ↔
      ∀ (k : ℕ) (hk : k ≤ N), (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
  rw [hasFinLDU_iff]
  refine ⟨?_, fun hdet ↦ ?_⟩
  · rintro ⟨L, U, d, hL, hU, hd, hfac⟩ k hk
    have hL' := (isFinUnitLower_iff L).mp hL
    have hU' := (isFinUnitUpper_iff U).mp hU
    rw [finLDU_submatrix_le hk hL hfac, Matrix.det_mul, Matrix.det_mul,
      det_of_finUnitLower ((isFinUnitLower_iff (L.submatrix (Fin.castLE hk) (Fin.castLE hk))).mpr
        ⟨fun i j hij ↦ hL'.1 _ _ hij, fun i ↦ hL'.2 _⟩),
      det_of_finUnitUpper ((isFinUnitUpper_iff (U.submatrix (Fin.castLE hk) (Fin.castLE hk))).mpr
        ⟨fun i j hij ↦ hU'.1 _ _ hij, fun i ↦ hU'.2 _⟩),
      Matrix.det_diagonal, one_mul, mul_one]
    exact prod_ne_zero_iff.mpr fun i _ ↦ hd (Fin.castLE hk i)
  · obtain ⟨L, U, d, hL, hU, hd, hfac, _, _⟩ :=
      existsUnique_finLDU_of_leadingPrincipal_det_ne_zero hdet
    exact ⟨L, U, d, hL, hU, hd, hfac⟩

/-- A matrix of rank `r` whose first `r` leading principal minors are nonzero admits a unit-lower /
upper triangular $LU$ factorization (`paper.tex:232`). -/
theorem finLDU_of_rank_leadingPrincipal {N r : ℕ} {M : Matrix (Fin N) (Fin N) K}
    (hr : M.rank = r)
    (hdet : ∀ (k : ℕ), k ≤ r → ∀ (hkN : k ≤ N),
      (M.submatrix (Fin.castLE hkN) (Fin.castLE hkN)).det ≠ 0) :
    ∃ (L U : Matrix (Fin N) (Fin N) K),
      IsFinUnitLower L ∧ (∀ i j : Fin N, j < i → U i j = 0) ∧ M = L * U := by
  have hrN : r ≤ N := by rw [← hr]; exact (M.rank_le_height).trans (by simp)
  let e : Fin N ≃ Fin r ⊕ Fin (N - r) :=
    (finCongr (by omega : N = r + (N - r))).trans finSumFinEquiv.symm
  have he_inl : ∀ a : Fin r, e.symm (Sum.inl a) = Fin.castLE hrN a := fun a ↦ by ext; simp [e]
  have he_lt_iff : ∀ a b : Fin N, a < b ↔ Sum.Lex (· < ·) (· < ·) (e a) (e b) := by
    intro a b
    rcases ha : e a with a₁ | a₂ <;> rcases hb : e b with b₁ | b₂
    · have ha' : a = e.symm (Sum.inl a₁) := by simpa using congrArg e.symm ha
      have hb' : b = e.symm (Sum.inl b₁) := by simpa using congrArg e.symm hb
      subst ha' hb'; simp [he_inl]
    · have ha' : a = e.symm (Sum.inl a₁) := by simpa using congrArg e.symm ha
      have hb' : b = e.symm (Sum.inr b₂) := by simpa using congrArg e.symm hb
      have hc : (e.symm (Sum.inl a₁)).val = a₁.val := by simp [e]
      have hd : (e.symm (Sum.inr b₂)).val = r + b₂.val := by simp [e]
      have := a₁.isLt; subst ha' hb'
      exact ⟨fun _ ↦ Sum.Lex.sep a₁ b₂, fun _ ↦ by simp only [Fin.lt_def, hc, hd]; omega⟩
    · have ha' : a = e.symm (Sum.inr a₂) := by simpa using congrArg e.symm ha
      have hb' : b = e.symm (Sum.inl b₁) := by simpa using congrArg e.symm hb
      have hc : (e.symm (Sum.inr a₂)).val = r + a₂.val := by simp [e]
      have hd : (e.symm (Sum.inl b₁)).val = b₁.val := by simp [e]
      have := b₁.isLt; subst ha' hb'
      exact ⟨fun h ↦ by simp only [Fin.lt_def, hc, hd] at h; omega,
        fun h ↦ absurd h Sum.lex_inr_inl⟩
    · have ha' : a = e.symm (Sum.inr a₂) := by simpa using congrArg e.symm ha
      have hb' : b = e.symm (Sum.inr b₂) := by simpa using congrArg e.symm hb
      subst ha' hb'; simp [e]
  let M' : Matrix (Fin r ⊕ Fin (N - r)) (Fin r ⊕ Fin (N - r)) K := M.submatrix e.symm e.symm
  let A : Matrix (Fin r) (Fin r) K := M'.submatrix Sum.inl Sum.inl
  let B : Matrix (Fin r) (Fin (N - r)) K := M'.submatrix Sum.inl Sum.inr
  let C : Matrix (Fin (N - r)) (Fin r) K := M'.submatrix Sum.inr Sum.inl
  let D : Matrix (Fin (N - r)) (Fin (N - r)) K := M'.submatrix Sum.inr Sum.inr
  have hM'_blocks : M' = Matrix.fromBlocks A B C D := by ext a b; cases a <;> cases b <;> rfl
  have hA_sub : A = M.submatrix (Fin.castLE hrN) (Fin.castLE hrN) := by
    ext a b; simp [A, M', he_inl]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hA_sub]; exact hdet r le_rfl hrN))
  have hD_eq : D = C * A⁻¹ * B :=
    (Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ hA_unit).mp (by
      rw [← hM'_blocks, Matrix.rank_submatrix, hr, Matrix.rank_of_isUnit A hA_unit,
        Fintype.card_fin])
  obtain ⟨LA, UA, dA, hLA, hUA, _, hA_ldu, _, _⟩ :=
    existsUnique_finLDU_of_leadingPrincipal_det_ne_zero fun k hk ↦ by
      have hsub : A.submatrix (Fin.castLE hk) (Fin.castLE hk) =
          M.submatrix (Fin.castLE (hk.trans hrN)) (Fin.castLE (hk.trans hrN)) := by
        ext a b; simp [hA_sub]
      rw [hsub]; exact hdet k hk (hk.trans hrN)
  have hLA' := (isFinUnitLower_iff LA).mp hLA
  have hUA' := (isFinUnitUpper_iff UA).mp hUA
  let L' : Matrix (Fin r ⊕ Fin (N - r)) (Fin r ⊕ Fin (N - r)) K :=
    Matrix.blockLowerShear (C * A⁻¹) * Matrix.fromBlocks LA 0 0 1
  let U' : Matrix (Fin r ⊕ Fin (N - r)) (Fin r ⊕ Fin (N - r)) K :=
    Matrix.fromBlocks (Matrix.diagonal dA * UA) 0 0 0 * Matrix.blockUpperShear (A⁻¹ * B)
  have hM'_fac : M' = L' * U' := by
    rw [hM'_blocks, schurComplement_ldu_factorization B C D hA_unit, schurComplement₁₁_def,
      hD_eq, sub_self]
    have hmid : Matrix.fromBlocks A (0 : Matrix (Fin r) (Fin (N - r)) K)
        (0 : Matrix (Fin (N - r)) (Fin r) K) 0 =
        Matrix.fromBlocks LA 0 0 1 * Matrix.fromBlocks (Matrix.diagonal dA * UA) 0 0 0 := by
      rw [hA_ldu]; simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    rw [hmid]; simp only [L', U', Matrix.mul_assoc]
  refine ⟨L'.submatrix e e, U'.submatrix e e, (isFinUnitLower_iff _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij; rw [he_lt_iff] at hij
    simp only [L', Matrix.blockLowerShear_def, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, Matrix.submatrix_apply]
    rcases hi : e i with i₁ | i₂ <;> rcases hj : e j with j₁ | j₂
    · rw [hi, hj] at hij; cases hij with | inl hlt => simp [hLA'.1 i₁ j₁ hlt]
    · simp
    · rw [hi, hj] at hij; exact absurd hij Sum.lex_inr_inl
    · rw [hi, hj] at hij; cases hij with | inr hlt => simp [hlt.ne]
  · intro i
    simp only [L', Matrix.blockLowerShear_def, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, Matrix.submatrix_apply]
    rcases hi : e i with i₁ | i₂ <;> simp [hLA'.2]
  · intro i j hji; rw [he_lt_iff] at hji
    simp only [U', Matrix.blockUpperShear_def, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.submatrix_apply]
    rcases hi : e i with i₁ | i₂ <;> rcases hj : e j with j₁ | j₂
    · rw [hi, hj] at hji; cases hji with
      | inl hlt =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.diagonal]
        refine sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i₁ = k
        · subst hik; simp [hUA'.1 i₁ j₁ hlt]
        · simp [hik]
    · rw [hi, hj] at hji; exact absurd hji Sum.lex_inr_inl
    · simp
    · simp
  · ext i j
    have hij := congrFun (congrFun hM'_fac (e i)) (e j)
    simp only [M', Matrix.submatrix_apply, Matrix.mul_apply] at hij ⊢
    rw [e.symm_apply_apply, e.symm_apply_apply] at hij
    rw [hij, ← e.sum_comp]

/-- The converse of `finLDU_of_rank_leadingPrincipal` fails (`paper.tex:232`): the rank-`1`
singular matrix `!![0, 0; 0, 1]` admits a unit-lower / upper-triangular $LU$ factorization
(`L = 1`, `U = M`), even though its first leading principal minor vanishes. -/
theorem finLDU_rank_converse_false :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    M.rank = 1 ∧
      (M.submatrix (Fin.castLE (by omega : 1 ≤ 2)) (Fin.castLE (by omega : 1 ≤ 2))).det = 0 ∧
      ∃ (L U : Matrix (Fin 2) (Fin 2) ℝ),
        IsFinUnitLower L ∧ (∀ i j : Fin 2, j < i → U i j = 0) ∧ M = L * U := by
  intro M
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := (Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv
  have he_inl : e (Sum.inl 0) = 1 := rfl
  have he_inr : e (Sum.inr 0) = 0 := rfl
  have hsub : M.submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [M, he_inl, he_inr]
  have hrank : M.rank = 1 := by
    rw [← Matrix.rank_submatrix M e e, hsub,
      (Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁
        (isUnit_one : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ))).mpr (by simp),
      Matrix.rank_of_isUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) isUnit_one, Fintype.card_fin]
  have hdet0 : (M.submatrix (Fin.castLE (by omega : 1 ≤ 2))
      (Fin.castLE (by omega : 1 ≤ 2))).det = 0 := by
    simp [M]
  refine ⟨hrank, hdet0, 1, M, (isFinUnitLower_iff 1).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩,
    fun i j hji ↦ ?_, (Matrix.one_mul M).symm⟩
  · simp [Matrix.one_apply_ne hij.ne]
  · simp
  · fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | simp [M]

end FiniteLDUExistence

/-! ### 3. Symmetric, Hermitian, and Positive-Definite Cholesky Factorizations -/

section Cholesky

variable {K : Type*} [Field K]

/-- Symmetric Cholesky uniqueness: if `M = L * diagonal d * U` with `Mᵀ = M`, then `U = Lᵀ` and
`IsSymmetricLDU M L d` (`paper.tex:240-243`). -/
theorem cholesky_symm_of_finLDU {N : ℕ} {M L U : Matrix (Fin N) (Fin N) K} {d : Fin N → K}
    (hL : IsFinUnitLower L) (hU : IsFinUnitUpper U) (hd : ∀ i, d i ≠ 0)
    (hM : M = L * Matrix.diagonal d * U) (hsymm : Mᵀ = M) :
    U = Lᵀ ∧ IsSymmetricLDU M L d := by
  have hL' := (isFinUnitLower_iff L).mp hL
  have hU' := (isFinUnitUpper_iff U).mp hU
  have hMT : M = Uᵀ * Matrix.diagonal d * Lᵀ := by
    calc
      M = Mᵀ := hsymm.symm
      _ = (L * Matrix.diagonal d * U)ᵀ := by rw [hM]
      _ = Uᵀ * Matrix.diagonal d * Lᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
  obtain ⟨hUL, _, _⟩ := finLDU_unique_aux
    ((isFinUnitLower_iff _).mpr ⟨fun i j hij ↦ hU'.1 j i hij, fun i ↦ hU'.2 i⟩)
    ((isFinUnitUpper_iff _).mpr ⟨fun i j hij ↦ hL'.1 j i hij, fun i ↦ hL'.2 i⟩)
    hd hMT hL hU hd hM
  have hU_eq : U = Lᵀ := by ext i j; exact congrFun (congrFun hUL j) i
  exact ⟨hU_eq, (isSymmetricLDU_iff M L d).mpr ⟨hL, hd, by rwa [hU_eq] at hM⟩⟩

/-- Hermitian Cholesky uniqueness: if `M = L * diagonal d * U` with `Mᴴ = M`, then `U = Lᴴ`,
`star (d i) = d i`, and `IsHermitianLDU M L d` (`paper.tex:245-248`). -/
theorem cholesky_hermitian_of_finLDU [StarRing K] {N : ℕ} {M L U : Matrix (Fin N) (Fin N) K}
    {d : Fin N → K} (hL : IsFinUnitLower L) (hU : IsFinUnitUpper U) (hd : ∀ i, d i ≠ 0)
    (hM : M = L * Matrix.diagonal d * U) (hherm : Mᴴ = M) :
    U = Lᴴ ∧ (∀ i : Fin N, star (d i) = d i) ∧ IsHermitianLDU M L d := by
  have hL' := (isFinUnitLower_iff L).mp hL
  have hU' := (isFinUnitUpper_iff U).mp hU
  have hMH : M = Uᴴ * Matrix.diagonal (fun i ↦ star (d i)) * Lᴴ := by
    calc
      M = Mᴴ := hherm.symm
      _ = (L * Matrix.diagonal d * U)ᴴ := by rw [hM]
      _ = Uᴴ * Matrix.diagonal (fun i ↦ star (d i)) * Lᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
              Matrix.mul_assoc]; rfl
  obtain ⟨hUL, hd_eq, _⟩ := finLDU_unique_aux
    ((isFinUnitLower_iff _).mpr ⟨fun i j hij ↦ by simp [Matrix.conjTranspose_apply, hU'.1 j i hij],
      fun i ↦ by simp [Matrix.conjTranspose_apply, hU'.2 i]⟩)
    ((isFinUnitUpper_iff _).mpr ⟨fun i j hij ↦ by simp [Matrix.conjTranspose_apply, hL'.1 j i hij],
      fun i ↦ by simp [Matrix.conjTranspose_apply, hL'.2 i]⟩)
    (fun i ↦ star_ne_zero.mpr (hd i)) hMH hL hU hd hM
  have hU_eq : U = Lᴴ := by have := congrArg Matrix.conjTranspose hUL; simpa using this
  exact ⟨hU_eq, fun i ↦ congrFun hd_eq i,
    (isHermitianLDU_iff M L d).mpr ⟨hL, hd, by rwa [hU_eq] at hM⟩⟩

end Cholesky

section PosDefCholesky

open scoped ComplexOrder

/-- Positive-definite Hermitian Cholesky existence and uniqueness: every positive-definite
matrix `M` over an `RCLike` field (`ℝ` or `ℂ`) admits a unique factorization
`M = L * diagonal d * Lᴴ` with unit lower triangular `L` and strictly positive real diagonal `d`
(`paper.tex:250`). -/
theorem cholesky_posDef_hermitian {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef) :
    ∃! (p : Matrix (Fin N) (Fin N) 𝕜 × (Fin N → ℝ)),
      IsHermitianLDU M p.1 (fun i ↦ (p.2 i : 𝕜)) ∧ ∀ i : Fin N, 0 < p.2 i := by
  have hdet : ∀ (k : ℕ) (hk : k ≤ N),
      (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
    intro k hk
    have hinj : Function.Injective (Fin.castLE hk) :=
      fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
    have hsub : (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).PosDef := hM.submatrix hinj
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hsub.isUnit).ne_zero
  obtain ⟨L, U, d, hL, hU, hd, hfac, _, _⟩ :=
    existsUnique_finLDU_of_leadingPrincipal_det_ne_zero hdet
  obtain ⟨hU_eq, _, hHerm⟩ := cholesky_hermitian_of_finLDU hL hU hd hfac hM.isHermitian
  have hL_det : IsUnit L.det := by rw [det_of_finUnitLower hL]; exact isUnit_one
  have hLH_det : IsUnit Lᴴ.det := by
    rw [Matrix.det_conjTranspose, det_of_finUnitLower hL, star_one]; exact isUnit_one
  have hL_unit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr hL_det
  have hLinv_unit : IsUnit L⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hL_unit
  have hdiag_eq : L⁻¹ * M * (L⁻¹)ᴴ = Matrix.diagonal d := by
    have hfac' : M = L * Matrix.diagonal d * Lᴴ := by rwa [hU_eq] at hfac
    rw [hfac', Matrix.conjTranspose_nonsing_inv]
    calc
      L⁻¹ * (L * Matrix.diagonal d * Lᴴ) * Lᴴ⁻¹
        = (L⁻¹ * L) * Matrix.diagonal d * (Lᴴ * Lᴴ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by
            rw [Matrix.nonsing_inv_mul L hL_det, Matrix.mul_nonsing_inv Lᴴ hLH_det,
              Matrix.one_mul, Matrix.mul_one]
  have hdiag_pd : (Matrix.diagonal d).PosDef := by
    rw [← hdiag_eq]
    exact hM.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hLinv_unit)
  have hd_pos : ∀ i : Fin N, 0 < d i := Matrix.posDef_diagonal_iff.mp hdiag_pd
  let dR : Fin N → ℝ := fun i ↦ RCLike.re (d i)
  have hd_eq : (fun i ↦ (dR i : 𝕜)) = d := funext fun i ↦ by
    have hpos := (RCLike.pos_iff (K := 𝕜)).mp (hd_pos i)
    have hre_im := RCLike.re_add_im (d i)
    rw [hpos.2, RCLike.ofReal_zero, zero_mul, add_zero] at hre_im
    exact hre_im
  have hdR_pos : ∀ i : Fin N, 0 < dR i := fun i ↦ ((RCLike.pos_iff (K := 𝕜)).mp (hd_pos i)).1
  refine ⟨⟨L, dR⟩, ⟨?_, hdR_pos⟩, ?_⟩
  · rwa [hd_eq]
  · rintro ⟨L', dR'⟩ ⟨hHerm', hdR'_pos⟩
    obtain ⟨hL', hd', hfac'⟩ := (isHermitianLDU_iff M L' (fun i ↦ (dR' i : 𝕜))).mp hHerm'
    have hL'H : IsFinUnitUpper L'ᴴ := by
      have hL'' := (isFinUnitLower_iff L').mp hL'
      exact (isFinUnitUpper_iff L'ᴴ).mpr
        ⟨fun i j hij ↦ by simp [Matrix.conjTranspose_apply, hL''.1 j i hij],
         fun i ↦ by simp [Matrix.conjTranspose_apply, hL''.2 i]⟩
    have hfac_L : M = L * Matrix.diagonal d * Lᴴ := by rwa [hU_eq] at hfac
    have hLH_upper : IsFinUnitUpper Lᴴ := by rwa [← hU_eq]
    obtain ⟨hLeq, hdeq, _⟩ := finLDU_unique_aux hL' hL'H hd' hfac' hL hLH_upper hd hfac_L
    ext1
    · exact hLeq
    · ext i
      have hi := congrFun hdeq i
      have hir := congrArg (RCLike.re (K := 𝕜)) hi
      simpa [dR] using hir

/-- Positive-definite real symmetric Cholesky existence and uniqueness: every positive-definite
real matrix `M` admits a unique factorization `M = L * diagonal d * Lᵀ` with unit lower triangular
`L` and strictly positive diagonal `d` (`paper.tex:250`). -/
theorem cholesky_posDef_real {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    ∃! (p : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)),
      IsSymmetricLDU M p.1 p.2 ∧ ∀ i : Fin N, 0 < p.2 i := by
  have hsymm_iff : ∀ (L : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ),
      IsSymmetricLDU M L d ↔ IsHermitianLDU M L (fun i ↦ (d i : ℝ)) := fun L d ↦ by
    rw [isSymmetricLDU_iff, isHermitianLDU_iff]
    rfl
  simpa only [hsymm_iff, RCLike.ofReal_real_eq_id, id_eq] using cholesky_posDef_hermitian hM

end PosDefCholesky

end Papers.arxiv_1907_04280
