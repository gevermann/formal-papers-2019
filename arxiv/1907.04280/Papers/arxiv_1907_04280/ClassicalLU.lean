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
public import Papers.arxiv_1907_04280.ClassicalOperators

/-!
# $LU$ Shift Relation and Squared-Norm Recurrence for Classical Weights

Formalization of Section 5 (Proposition 26, `paper.tex:1268-1278`) of Manuel Mañas's lecture notes
*"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`)
under standard Lean axioms:

1. **Symmetry of classical Gauss–Borel factors**: `GaussBorelData.S₂_eq_S₁_of_symm` and zeroth norm
   `gaussBorel_H_zero_eq`.
2. **$LU$ shift identity (`paper.tex:1271`)**: `classical_lu_shift_relation`, relating
   `S_γ D S_{γ+1}⁻¹` to `-(H_γ (S_{γ+1} (p₂'(Λ) + p_{1,γ}(Λ) + D p₂(Λ)) S_γ⁻¹)ᵀ H_{γ+1}⁻¹)`.
3. **Squared-norm recurrence (`paper.tex:1276`)**: `classical_normSq_step` and
   `classical_normSq_step_pos`.

## Main declarations

* `Papers.arxiv_1907_04280.GaussBorelData.S₂_eq_S₁_of_symm`
* `Papers.arxiv_1907_04280.gaussBorel_H_zero_eq`
* `Papers.arxiv_1907_04280.classical_lu_shift_relation`
* `Papers.arxiv_1907_04280.classical_normSq_step`
* `Papers.arxiv_1907_04280.classical_normSq_step_pos`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 5 (Proposition 26, `paper.tex:1268-1278`). Note that
  the subdiagonal entry formula `(S_γ)_{n+1,n}` (`paper.tex:1275`) is established in
  `ClassicalSpectrum.lean` from the diagonalization of `classicalDiffOp`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Symmetry of Factors and $LU$ Shift Relation (`paper.tex:1268-1278`) -/

section ClassicalLU

private def infTr {α : Type*} (A : ℕ → ℕ → α) : ℕ → ℕ → α := fun i j ↦ A j i

private lemma infMul_transpose {R : Type*} [CommSemiring R] {A B : ℕ → ℕ → R}
    (hA : Matrix.IsInfRowBounded A) (hB : Matrix.IsInfColBounded B) :
    infTr (Matrix.infMul A B) = Matrix.infMul (infTr B) (infTr A) := by
  ext i j
  obtain ⟨M₁, hM₁⟩ := hA j
  obtain ⟨M₂, hM₂⟩ := hB i
  dsimp only [infTr]
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := max M₁ M₂)
      (fun k hk ↦ hM₁ k ((le_max_left _ _).trans hk)),
    Matrix.infMul_eq_sum_range_of_col_bound (A := infTr B) (B := infTr A) (M := max M₁ M₂)
      (fun k hk ↦ hM₁ k ((le_max_left _ _).trans hk))]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma gaussBorelData_isQuasiDefinite {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    IsQuasiDefinite B := by
  rw [isQuasiDefinite_iff]
  intro N
  have hU₂ : Matrix.IsInfUnitUpperTriangular (infTr d.S₂) :=
    ⟨fun _ _ hij ↦ d.hS₂.1 _ _ hij, d.hS₂.2⟩
  have hfac' : gramMatrix B =
      Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
        (Matrix.infUpperInv (infTr d.S₂)) := d.hfac
  have h1 := congrArg (fun M ↦ Matrix.leadingPrincipal M N) hfac'
  rw [Matrix.leadingPrincipal_infMul_of_upper _
      (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂)),
    Matrix.leadingPrincipal_infMul_of_lower (Matrix.infLowerInv_isInfLowerTriangular d.S₁)] at h1
  rw [h1, Matrix.det_mul, Matrix.det_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [Matrix.IsLowerTriangular.det_ne_zero_iff
      (M := Matrix.leadingPrincipal (Matrix.infLowerInv d.S₁) N)
      (fun i j hij ↦ Matrix.infLowerInv_of_lt d.S₁ (OrderDual.toDual_lt_toDual.mp hij))]
    intro i
    simp only [Matrix.leadingPrincipal_apply, Matrix.diag_apply, Matrix.infLowerInv_diag,
      d.hS₁.2, inv_one]
    exact one_ne_zero
  · rw [Matrix.IsLowerTriangular.det_ne_zero_iff
      (M := Matrix.leadingPrincipal (Matrix.infDiag d.H) N)
      (fun i j hij ↦ by
        simp only [Matrix.leadingPrincipal_apply]
        exact Matrix.infDiag_apply_ne _
          (Fin.val_ne_of_ne (ne_of_lt (OrderDual.toDual_lt_toDual.mp hij))))]
    intro i
    simp only [Matrix.leadingPrincipal_apply, Matrix.diag_apply, Matrix.infDiag_apply_eq]
    exact d.hH i.val
  · rw [Matrix.IsUpperTriangular.det_ne_zero_iff
      (M := Matrix.leadingPrincipal (Matrix.infUpperInv (infTr d.S₂)) N)
      (fun i j hij ↦ Matrix.infUpperInv_of_gt (infTr d.S₂) hij)]
    intro i
    simp only [Matrix.leadingPrincipal_apply, Matrix.diag_apply, Matrix.infUpperInv_diag, hU₂.2,
      inv_one]
    exact one_ne_zero

/-- For a symmetric bilinear form `B`, the two Gauss–Borel triangular factors coincide:
`S₂ = S₁` (`G = S₁⁻¹ * diag(H) * S₁⁻ᵀ`). -/
theorem GaussBorelData.S₂_eq_S₁_of_symm {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (hB : ∀ p q : K[X], B p q = B q p)
    (d : GaussBorelData B) : d.S₂ = d.S₁ := by
  have hsymm : (gramMatrix B : Matrix ℕ ℕ K)ᵀ = gramMatrix B := by
    ext i j
    change gramMatrix B j i = gramMatrix B i j
    simp only [gramMatrix_apply]
    exact hB (X ^ j) (X ^ i)
  exact (gaussBorel_symm_eq (gaussBorelData_isQuasiDefinite d) d hsymm).symm

/-- The zeroth squared norm `H_0` equals the `(0, 0)` moment `G_{0, 0} = B(1, 1)`. -/
theorem gaussBorel_H_zero_eq {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    d.H 0 = gramMatrix B 0 0 := by
  have hfac' : gramMatrix B =
      Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
        (Matrix.infUpperInv (infTr d.S₂)) := d.hfac
  rw [hfac', Matrix.infMul_eq_sum_of_upper _
      (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂)),
    Finset.sum_range_one, Matrix.infMul_eq_sum_of_lower
      (Matrix.infLowerInv_isInfLowerTriangular d.S₁),
    Finset.sum_range_one, Matrix.infLowerInv_diag, d.hS₁.2 0, inv_one,
    Matrix.infUpperInv_diag]
  change d.H 0 = 1 * Matrix.infDiag d.H 0 0 * (d.S₂ 0 0)⁻¹
  rw [d.hS₂.2 0, inv_one, mul_one, one_mul, Matrix.infDiag_apply_eq]

/-- $LU$ shift identity for classical Pearson weights (`paper.tex:1271`):
`S_γ D S_{γ+1}⁻¹ = -H_γ (S_{γ+1} (p₂'(Λ) + p_{1,γ}(Λ) + D p₂(Λ)) S_γ⁻¹)ᵀ H_{γ+1}⁻¹`. -/
theorem classical_lu_shift_relation (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0)
    (d : GaussBorelData w.bilinearForm)
    (d' : GaussBorelData (w.shift hA').bilinearForm) :
    Matrix.infMul (Matrix.infMul d.S₁ derivInfMatrix) (Matrix.infLowerInv d'.S₁) =
      fun i j ↦
        -Matrix.infMul
          (Matrix.infMul (Matrix.infDiag d.H)
            (fun a b ↦
              Matrix.infMul
                (Matrix.infMul d'.S₁
                  (fun r s ↦
                    polyShiftOp (w.p₂.derivative + w.p₁) r s +
                      Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) r s))
                (Matrix.infLowerInv d.S₁) b a))
          (Matrix.infDiag fun k ↦ (d'.H k)⁻¹) i j := by
  let K : ℕ → ℕ → ℝ := fun r s ↦
    polyShiftOp (w.p₂.derivative + w.p₁) r s +
      Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) r s
  have hK_row : Matrix.IsInfRowBounded K := fun r ↦ by
    obtain ⟨M₁, hM₁⟩ := polyShiftOp_isInfRowBounded (w.p₂.derivative + w.p₁) r
    obtain ⟨M₂, hM₂⟩ :=
      ((Matrix.IsInfLowerTriangular.isInfRowBounded derivInfMatrix_isInfLowerTriangular).infMul
        (polyShiftOp_isInfRowBounded w.p₂)) r
    exact ⟨max M₁ M₂, fun s hs ↦ by
      dsimp only [K]; rw [hM₁ s ((le_max_left _ _).trans hs), hM₂ s ((le_max_right _ _).trans hs),
        add_zero]⟩
  have hK_col : Matrix.IsInfColBounded K := fun s ↦
    ⟨s + 2, fun r hr ↦ by
      dsimp only [K]
      rw [polyShiftOp_apply, derivInfMul_polyShiftOp_apply,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]⟩
  have hU₁ : Matrix.IsInfUnitUpperTriangular (infTr d.S₁) :=
    ⟨fun _ _ hij ↦ d.hS₁.1 _ _ hij, d.hS₁.2⟩
  have hU₁' : Matrix.IsInfUnitUpperTriangular (infTr d'.S₁) :=
    ⟨fun _ _ hij ↦ d'.hS₁.1 _ _ hij, d'.hS₁.2⟩
  have hLinv1 : Matrix.IsInfLowerTriangular (Matrix.infLowerInv d.S₁) :=
    Matrix.infLowerInv_isInfLowerTriangular d.S₁
  have hLinv1' : Matrix.IsInfLowerTriangular (Matrix.infLowerInv d'.S₁) :=
    Matrix.infLowerInv_isInfLowerTriangular d'.S₁
  have hUinv1 : Matrix.IsInfUpperTriangular (Matrix.infUpperInv (infTr d.S₁)) :=
    Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₁)
  have hUinv1' : Matrix.IsInfUpperTriangular (Matrix.infUpperInv (infTr d'.S₁)) :=
    Matrix.infUpperInv_isInfUpperTriangular (infTr d'.S₁)
  have hmom := classical_moment_matrix_symmetry w hA'
  rw [d.hfac, d'.hfac, d.S₂_eq_S₁_of_symm w.bilinearForm_symm,
    d'.S₂_eq_S₁_of_symm (w.shift hA').bilinearForm_symm] at hmom
  let H'inv : ℕ → ℕ → ℝ := Matrix.infDiag fun k ↦ (d'.H k)⁻¹
  have hH'inv_col : Matrix.IsInfColBounded H'inv :=
    (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded
  have hconj := congrArg (fun M ↦
      Matrix.infMul (Matrix.infMul d.S₁ M) (Matrix.infMul (infTr d'.S₁) H'inv)) hmom
  have hlhs : Matrix.infMul (Matrix.infMul d.S₁
      (Matrix.infMul derivInfMatrix
        (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d'.S₁) (Matrix.infDiag d'.H))
          (Matrix.infUpperInv d'.S₁ᵀ))))
      (Matrix.infMul (infTr d'.S₁) H'inv) =
    Matrix.infMul (Matrix.infMul d.S₁ derivInfMatrix) (Matrix.infLowerInv d'.S₁) := by
    change Matrix.infMul (Matrix.infMul d.S₁
        (Matrix.infMul derivInfMatrix
          (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d'.S₁) (Matrix.infDiag d'.H))
            (Matrix.infUpperInv (infTr d'.S₁)))))
        (Matrix.infMul (infTr d'.S₁) H'inv) =
      Matrix.infMul (Matrix.infMul d.S₁ derivInfMatrix) (Matrix.infLowerInv d'.S₁)
    have h1 : Matrix.infMul (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d'.S₁)
        (Matrix.infDiag d'.H)) (Matrix.infUpperInv (infTr d'.S₁)))
        (Matrix.infMul (infTr d'.S₁) H'inv) = Matrix.infLowerInv d'.S₁ := by
      rw [Matrix.infMul_assoc_of_col_bounded _ hUinv1'.isInfColBounded
          (hU₁'.1.isInfColBounded.infMul hH'inv_col),
        ← Matrix.infMul_assoc_of_col_bounded (Matrix.infUpperInv (infTr d'.S₁))
          hU₁'.1.isInfColBounded hH'inv_col,
        Matrix.infUpperInv_infMul hU₁'.1 (fun k ↦ by rw [hU₁'.2 k]; exact one_ne_zero),
        Matrix.infOne_infMul,
        Matrix.infMul_assoc_of_row_bounded hLinv1'.isInfRowBounded
          (Matrix.isInfDiag_isInfLowerTriangular d'.H).isInfRowBounded H'inv]
      have hHH : Matrix.infMul (Matrix.infDiag d'.H) H'inv = Matrix.infOne := by
        ext a b
        rw [Matrix.infDiag_infMul]
        by_cases hab : a = b
        · subst hab
          simp only [H'inv, Matrix.infDiag_apply_eq, Matrix.infOne_apply_eq]
          exact mul_inv_cancel₀ (d'.hH a)
        · simp only [H'inv, Matrix.infDiag_apply_ne _ hab, mul_zero, Matrix.infOne_apply_ne hab]
      rw [hHH, Matrix.infMul_infOne]
    rw [Matrix.infMul_assoc_of_row_col_bounded d.hS₁.1.isInfRowBounded _
        (hU₁'.1.isInfColBounded.infMul hH'inv_col),
      Matrix.infMul_assoc_of_row_col_bounded
        (Matrix.IsInfLowerTriangular.isInfRowBounded derivInfMatrix_isInfLowerTriangular) _
        (hU₁'.1.isInfColBounded.infMul hH'inv_col),
      h1, ← Matrix.infMul_assoc_of_row_bounded d.hS₁.1.isInfRowBounded
        (Matrix.IsInfLowerTriangular.isInfRowBounded derivInfMatrix_isInfLowerTriangular)
        (Matrix.infLowerInv d'.S₁)]
  rw [hlhs] at hconj
  ext i j
  rw [congrFun (congrFun hconj i) j]
  have hneg : ∀ (A B : ℕ → ℕ → ℝ) (_hA : Matrix.IsInfRowBounded A) (r s : ℕ),
      Matrix.infMul A (fun a b ↦ -B a b) r s = -Matrix.infMul A B r s := by
    intro A B hA r s; obtain ⟨M, hM⟩ := hA r
    rw [Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM,
      Matrix.infMul_eq_sum_range_of_row_bound (M := M) hM, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ mul_neg _ _
  have hneg2 : ∀ (A B : ℕ → ℕ → ℝ) (_hB : Matrix.IsInfColBounded B) (r s : ℕ),
      Matrix.infMul (fun a b ↦ -A a b) B r s = -Matrix.infMul A B r s := by
    intro A B hB r s; obtain ⟨M, hM⟩ := hB s
    rw [Matrix.infMul_eq_sum_range_of_col_bound (M := M) hM,
      Matrix.infMul_eq_sum_range_of_col_bound (M := M) hM, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ neg_mul _ _
  let R : ℕ → ℕ → ℝ := Matrix.infMul
    (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
      (Matrix.infUpperInv (infTr d.S₁))) (infTr K)
  have hneg_in : Matrix.infMul d.S₁ (fun a b ↦ -R a b) = fun r s ↦ -Matrix.infMul d.S₁ R r s := by
    ext r s; exact hneg d.S₁ R d.hS₁.1.isInfRowBounded r s
  change Matrix.infMul (Matrix.infMul d.S₁ (fun a b ↦ -R a b))
      (Matrix.infMul (infTr d'.S₁) H'inv) i j =
    -Matrix.infMul (Matrix.infMul (Matrix.infDiag d.H) (infTr (Matrix.infMul
      (Matrix.infMul d'.S₁ K) (Matrix.infLowerInv d.S₁)))) H'inv i j
  rw [hneg_in, hneg2 _ _ (hU₁'.1.isInfColBounded.infMul hH'inv_col)]
  congr 1
  have hKT_col : Matrix.IsInfColBounded (infTr K) := fun b ↦ hK_row b
  have h2 : Matrix.infMul (Matrix.infMul d.S₁ R) (Matrix.infMul (infTr d'.S₁) H'inv) =
    Matrix.infMul (Matrix.infMul (Matrix.infDiag d.H)
      (Matrix.infMul (Matrix.infMul (Matrix.infUpperInv (infTr d.S₁)) (infTr K)) (infTr d'.S₁)))
      H'inv := by
    dsimp only [R]
    rw [← Matrix.infMul_assoc_of_row_col_bounded d.hS₁.1.isInfRowBounded
        (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
          (Matrix.infUpperInv (infTr d.S₁))) hKT_col,
      ← Matrix.infMul_assoc_of_row_col_bounded d.hS₁.1.isInfRowBounded
        (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H)) hUinv1.isInfColBounded,
      ← Matrix.infMul_assoc_of_row_bounded d.hS₁.1.isInfRowBounded
        hLinv1.isInfRowBounded (Matrix.infDiag d.H),
      Matrix.infMul_infLowerInv d.hS₁.1 (fun k ↦ by rw [d.hS₁.2 k]; exact one_ne_zero),
      Matrix.infOne_infMul,
      ← Matrix.infMul_assoc_of_col_bounded
        (Matrix.infMul (Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (infTr d.S₁)))
          (infTr K)) hU₁'.1.isInfColBounded hH'inv_col]
    congr 1
    rw [Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag d.H) hUinv1.isInfColBounded hKT_col,
      Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag d.H)
        (hUinv1.isInfColBounded.infMul hKT_col) hU₁'.1.isInfColBounded]
  rw [congrFun (congrFun h2 i) j]
  congr 2
  have hinvT : infTr (Matrix.infLowerInv d.S₁) = Matrix.infUpperInv (infTr d.S₁) :=
    infLowerInv_transpose_eq_infUpperInv d.hS₁
  have htr1 : Matrix.infMul (infTr K) (infTr d'.S₁) = infTr (Matrix.infMul d'.S₁ K) :=
    (infMul_transpose d'.hS₁.1.isInfRowBounded hK_col).symm
  have htr2 : Matrix.infMul (infTr (Matrix.infLowerInv d.S₁)) (infTr (Matrix.infMul d'.S₁ K)) =
      infTr (Matrix.infMul (Matrix.infMul d'.S₁ K) (Matrix.infLowerInv d.S₁)) := by
    ext a b
    obtain ⟨M, hM⟩ := (d'.hS₁.1.isInfRowBounded.infMul hK_row) b
    dsimp only [infTr]
    rw [Matrix.infMul_eq_sum_range_of_col_bound (M := M) (fun k hk ↦ hM k hk),
      Matrix.infMul_eq_sum_range_of_row_bound (M := M) (fun k hk ↦ hM k hk)]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← hinvT, Matrix.infMul_assoc_of_col_bounded _ hKT_col hU₁'.1.isInfColBounded, htr1, htr2]

private lemma coeff_p₂_two (w : PearsonWeightData) : w.p₂.coeff 2 = w.a := by
  rw [w.p₂_def]; simp

private lemma pearson_K_eq_zero_of_lt (w : PearsonWeightData) {r s : ℕ} (hrs : r + 1 < s) :
    polyShiftOp (w.p₂.derivative + w.p₁) r s +
      Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) r s = 0 := by
  have hd1 := p₂_deriv_add_p₁_natDegree_le w
  have hd2 := p₂_natDegree_le w
  rw [polyShiftOp_apply, derivInfMul_polyShiftOp_apply]
  split_ifs with h1 h2 h3
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (w.p₂.derivative + w.p₁).natDegree < s - r),
      coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < s - (r - 1))]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (w.p₂.derivative + w.p₁).natDegree < s - r),
      add_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < s - (r - 1))]
    ring
  · ring

private lemma pearson_K_superdiag (w : PearsonWeightData) (n : ℕ) :
    polyShiftOp (w.p₂.derivative + w.p₁) n (n + 1) +
      Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) n (n + 1) =
      w.A + (n : ℝ) * w.a := by
  rw [polyShiftOp_apply, derivInfMul_polyShiftOp_apply,
    ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel_left, w.p₂_derivative_add_p₁]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, Nat.one_ne_zero, ↓reduceIte,
    add_zero]
  cases n with
  | zero => simp
  | succ n' =>
    rw [ite_eq_left_iff.mpr (by omega), show n' + 1 + 1 - (n' + 1 - 1) = 2 by omega,
      coeff_p₂_two, Nat.cast_add, Nat.cast_one]

/-- Recurrence relation for the squared norms `H_n` of classical orthogonal polynomials
(`paper.tex:1276`): `H_{γ, n + 1} = -((n + 1) / (A_γ + n a)) H_{γ+1, n}`. -/
theorem classical_normSq_step (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0)
    (d : GaussBorelData w.bilinearForm)
    (d' : GaussBorelData (w.shift hA').bilinearForm)
    (n : ℕ) (hAn : w.A + (n : ℝ) * w.a ≠ 0) :
    d.H (n + 1) = -(((n : ℝ) + 1) / (w.A + (n : ℝ) * w.a)) * d'.H n := by
  have hrel := congrFun (congrFun (classical_lu_shift_relation w hA' d d') (n + 1)) n
  simp only [Matrix.infDiag_infMul, Matrix.infMul_infDiag] at hrel
  have hK_row : Matrix.IsInfRowBounded (fun r s ↦
      polyShiftOp (w.p₂.derivative + w.p₁) r s +
        Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) r s) :=
    fun r ↦ ⟨r + 2, fun s hs ↦ pearson_K_eq_zero_of_lt w (by omega)⟩
  have hlhs : Matrix.infMul (Matrix.infMul d.S₁ derivInfMatrix) (Matrix.infLowerInv d'.S₁)
      (n + 1) n = (n : ℝ) + 1 := by
    rw [Matrix.infMul_assoc_of_row_bounded d.hS₁.1.isInfRowBounded
        (Matrix.IsInfLowerTriangular.isInfRowBounded derivInfMatrix_isInfLowerTriangular)
        (Matrix.infLowerInv d'.S₁),
      Matrix.infMul_eq_sum_of_lower d.hS₁.1 _ (n + 1) n,
      sum_eq_single_of_mem (n + 1) (mem_range.mpr (by omega))
        (fun m hm _hmn ↦ by
          rw [mem_range] at hm; rw [derivInfMatrix_infMul_apply]
          split_ifs with hm1
          · rw [Matrix.infLowerInv_of_lt d'.S₁ (by omega : m - 1 < n), mul_zero, mul_zero]
          · simp),
      d.hS₁.2 (n + 1), one_mul, derivInfMatrix_infMul_apply,
      ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel,
      Matrix.infLowerInv_diag, d'.hS₁.2 n, inv_one, mul_one, Nat.cast_add, Nat.cast_one]
  have hmid : Matrix.infMul
      (Matrix.infMul d'.S₁
        (fun r s ↦
          polyShiftOp (w.p₂.derivative + w.p₁) r s +
            Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) r s))
      (Matrix.infLowerInv d.S₁) n (n + 1) = w.A + (n : ℝ) * w.a := by
    rw [Matrix.infMul_assoc_of_row_bounded d'.hS₁.1.isInfRowBounded hK_row
        (Matrix.infLowerInv d.S₁),
      Matrix.infMul_eq_sum_of_lower d'.hS₁.1 _ n (n + 1),
      sum_eq_single_of_mem n (mem_range.mpr (by omega))
        (fun m hm _hmn ↦ by
          rw [mem_range] at hm
          have h0 : Matrix.infMul
              (fun r s ↦ polyShiftOp (w.p₂.derivative + w.p₁) r s +
                Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) r s)
              (Matrix.infLowerInv d.S₁) m (n + 1) = 0 := by
            rw [Matrix.infMul_eq_sum_range_of_row_bound (M := m + 2)
              (fun k hk ↦ pearson_K_eq_zero_of_lt w (by omega))]
            refine sum_eq_zero fun k hk ↦ ?_
            rw [mem_range] at hk
            rw [Matrix.infLowerInv_of_lt d.S₁ (by omega : k < n + 1), mul_zero]
          rw [h0, mul_zero]),
      d'.hS₁.2 n, one_mul,
      Matrix.infMul_eq_sum_range_of_row_bound (M := n + 2)
        (fun k hk ↦ pearson_K_eq_zero_of_lt w (by omega)),
      sum_eq_single_of_mem (n + 1) (mem_range.mpr (by omega))
        (fun k hk _hkn ↦ by
          rw [mem_range] at hk
          rw [Matrix.infLowerInv_of_lt d.S₁ (by omega : k < n + 1), mul_zero]),
      pearson_K_superdiag, Matrix.infLowerInv_diag, d.hS₁.2 (n + 1), inv_one, mul_one]
  rw [hlhs, hmid] at hrel
  have hHn' : d'.H n ≠ 0 := d'.hH n
  field_simp [hAn]
  field_simp [hHn'] at hrel
  linarith

/-- Index-shifted variant of `classical_normSq_step` for `1 ≤ n` (`paper.tex:1276`):
`H_{γ, n} = -(n / (A_γ + (n - 1) a)) H_{γ+1, n - 1}`. -/
theorem classical_normSq_step_pos (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0)
    (d : GaussBorelData w.bilinearForm)
    (d' : GaussBorelData (w.shift hA').bilinearForm)
    {n : ℕ} (hn : 1 ≤ n) (hAn : w.A + ((n : ℝ) - 1) * w.a ≠ 0) :
    d.H n = -((n : ℝ) / (w.A + ((n : ℝ) - 1) * w.a)) * d'.H (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast] at hAn ⊢
  simpa [Nat.cast_add, Nat.cast_one] using classical_normSq_step w hA' d d' m hAn

end ClassicalLU

end Papers.arxiv_1907_04280
