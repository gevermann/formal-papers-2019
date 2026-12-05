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
public import Papers.arxiv_1907_04280.FiniteLDU

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bilinear Forms, Gauss–Borel Biorthogonality, and Second-Kind Functions

Formalization of Section 2.3, the opening of Section 3 (Propositions 3–5), and Section 3.2
(Proposition 8) (`paper.tex:388-538, 722-753`) of Manuel Mañas's lecture notes *"Revisiting
Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`):

1. **Bilinear forms, Gram matrices, Schwartz adjoint, and Cauchy series** (`paper.tex:388-460`):
   `bilinearForm_eq_sum_gramMatrix`, `isHankel_gramMatrix_measure`,
   `isHankel_gramMatrix_linearFunctional`, `schwartzKernelMap`, `schwartzKernelMap_def`,
   `schwartzKernelMap_apply`, `schwartzKernel_adjoint`, `gramMatrix_eq_schwartzKernelMap`, and
   `tsum_monomialVec_mul_invMonomialVec`.
2. **Gauss–Borel uniqueness, symmetry, and biorthogonality** (`paper.tex:484-538`):
   `existsUnique_gaussBorel`, `infLowerInv_transpose_eq_infUpperInv`, `gaussBorel_symm_eq`,
   `pairing_poly₁_monomial_eq_infMul`, `pairing_monomial_poly₂_eq_infMul`,
   `orthogonality_poly₁_monomial`, `orthogonality_monomial_poly₂`, and `biorthogonality_poly`.
3. **Second-kind functions and $LU$ Laurent expansions** (`paper.tex:722-753`):
   `secondKindSeries₁_eq_infMul`, `secondKindSeries₂_eq_infMul`, `secondKindComplex₁_eq_tsum`,
   and `secondKindComplex₂_eq_tsum`.

## Main declarations

* `Papers.arxiv_1907_04280.bilinearForm_eq_sum_gramMatrix`
* `Papers.arxiv_1907_04280.isHankel_gramMatrix_measure`,
  `Papers.arxiv_1907_04280.isHankel_gramMatrix_linearFunctional`
* `Papers.arxiv_1907_04280.schwartzKernelMap`,
  `Papers.arxiv_1907_04280.schwartzKernelMap_apply`,
  `Papers.arxiv_1907_04280.schwartzKernel_adjoint`
* `Papers.arxiv_1907_04280.tsum_monomialVec_mul_invMonomialVec`
* `Papers.arxiv_1907_04280.existsUnique_gaussBorel`,
  `Papers.arxiv_1907_04280.infLowerInv_transpose_eq_infUpperInv`,
  `Papers.arxiv_1907_04280.gaussBorel_symm_eq`
* `Papers.arxiv_1907_04280.pairing_poly₁_monomial_eq_infMul`,
  `Papers.arxiv_1907_04280.pairing_monomial_poly₂_eq_infMul`
* `Papers.arxiv_1907_04280.orthogonality_poly₁_monomial`,
  `Papers.arxiv_1907_04280.orthogonality_monomial_poly₂`,
  `Papers.arxiv_1907_04280.biorthogonality_poly`
* `Papers.arxiv_1907_04280.leadingPrincipal_gram_posDef_of_pos`,
  `Papers.arxiv_1907_04280.isQuasiDefinite_of_pos_symm`,
  `Papers.arxiv_1907_04280.normSq_pos_of_pos_symm`,
  `Papers.arxiv_1907_04280.measureBilinearForm_leadingPrincipal_posDef`,
  `Papers.arxiv_1907_04280.measureBilinearForm_leadingPrincipal_det_pos`,
  `Papers.arxiv_1907_04280.measureBilinearForm_isQuasiDefinite`,
  `Papers.arxiv_1907_04280.measureBilinearForm_normSq_pos`
* `Papers.arxiv_1907_04280.secondKindSeries₁_eq_infMul`,
  `Papers.arxiv_1907_04280.secondKindSeries₂_eq_infMul`,
  `Papers.arxiv_1907_04280.secondKindComplex₁_eq_tsum`,
  `Papers.arxiv_1907_04280.secondKindComplex₂_eq_tsum`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`):
  - Section 2.3 (`paper.tex:388-460`): Gram matrix expansion, Hankel moment matrices, generalized
    kernel adjoint map $\mathcal{L}_u$, and Cauchy kernel geometric expansion.
  - Section 3 (`paper.tex:484-538`, Propositions 3–5) and Section 3.2 (`paper.tex:722-753`,
    Proposition 8): Gauss–Borel uniqueness, symmetry $S_1 = S_2$, positive-definiteness and
    $H_k > 0$ for positive Borel measures, orthogonality and biorthogonality of $P_{1,k}, P_{2,l}$,
    and $LU$ representation of second-kind functions.

## Formalization notes

* `paper.tex:389-390` (Section 2.3) starts the polynomial Gram expansion at $k = 1, l = 1$,
  omitting the $k = 0$ and $l = 0$ constant terms; formalized from $0$ (`range (natDegree + 1)`)
  in `bilinearForm_eq_sum_gramMatrix` and witnessed in `ErrataExamples.lean`.
* `paper.tex:459` (Section 2.3) states $(\chi(x))^\top \chi^*(y) = (x - y)^{-1}$ for $|y| < |x|$;
  formalized with $|x| < |y|$ and $(y - x)^{-1}$ in `tsum_monomialVec_mul_invMonomialVec`.
* `paper.tex:518` (Section 3, Proposition 4) prints $0 \le l < k$ alongside $\delta_{l,k} H_k$;
  `orthogonality_poly₁_monomial` and `orthogonality_monomial_poly₂` state the full range $l \le k$.
* `paper.tex:739` (Section 3.2, Proposition 8) writes $C_2(z) = H S_1^{-1} \chi^*(z)$; formalized
  with $S_1^{-\top}$ in `secondKindSeries₂_eq_infMul`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Bilinear Forms, Gram Matrices, Schwartz Adjoint, and Cauchy Series -/

section BilinearAndCauchy

/-- Monomial expansion of a bilinear form `B` on `K[X]` in terms of its Gram matrix
(`paper.tex:388-392`). -/
theorem bilinearForm_eq_sum_gramMatrix {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (P Q : K[X]) :
    B P Q = ∑ k ∈ range (P.natDegree + 1), ∑ l ∈ range (Q.natDegree + 1),
      P.coeff k * gramMatrix B k l * Q.coeff l := by
  have hP : P = ∑ k ∈ range (P.natDegree + 1), C (P.coeff k) * X ^ k := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using P.as_sum_range
  have hQ : Q = ∑ l ∈ range (Q.natDegree + 1), C (Q.coeff l) * X ^ l := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using Q.as_sum_range
  conv_lhs => rw [hP, hQ]
  simp only [map_sum, LinearMap.sum_apply, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, gramMatrix_apply, mul_sum]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- The Gram matrix of a measure-induced bilinear form is Hankel (`paper.tex:418-422`). -/
theorem isHankel_gramMatrix_measure (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ) :
    IsHankelMatrix (gramMatrix (measureBilinearForm μ hμ)) := by
  rw [isHankelMatrix_iff]
  intro i j
  rw [gramMatrix_apply, gramMatrix_apply, measureBilinearForm_apply, measureBilinearForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [eval_pow, eval_X]; ring

/-- The Gram matrix of a linear-functional bilinear form is Hankel (`paper.tex:418-427`). -/
theorem isHankel_gramMatrix_linearFunctional {K : Type*} [CommSemiring K]
    (u : K[X] →ₗ[K] K) :
    IsHankelMatrix (gramMatrix (linearFunctionalBilinearForm u)) := by
  rw [isHankelMatrix_iff]
  intro i j
  rw [gramMatrix_apply, gramMatrix_apply, linearFunctionalBilinearForm_apply,
    linearFunctionalBilinearForm_apply]
  congr 1; ring

/-- The generalized Schwartz kernel adjoint operator `𝓛_B : K[X] →ₗ[K] (K[X] →ₗ[K] K)` sending
`Q` to the linear functional `P ↦ B P Q` (`paper.tex:438`). -/
def schwartzKernelMap {K : Type*} [CommSemiring K] (B : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    K[X] →ₗ[K] (K[X] →ₗ[K] K) :=
  B.flip

theorem schwartzKernelMap_def {K : Type*} [CommSemiring K] (B : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    schwartzKernelMap B = B.flip := by
  rfl

@[simp] theorem schwartzKernelMap_apply {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (Q P : K[X]) :
    (schwartzKernelMap B Q) P = B P Q := by
  rfl

/-- Generalized kernel adjoint identity `B P Q = (schwartzKernelMap B Q) P` (`paper.tex:438`). -/
theorem schwartzKernel_adjoint {K : Type*} [CommSemiring K] (B : K[X] →ₗ[K] K[X] →ₗ[K] K)
    (P Q : K[X]) :
    B P Q = (schwartzKernelMap B Q) P := by
  rfl

/-- Gram matrix entrywise evaluation via the Schwartz kernel adjoint map (`paper.tex:436-438`). -/
theorem gramMatrix_eq_schwartzKernelMap {K : Type*} [CommSemiring K]
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k l : ℕ) :
    gramMatrix B k l = (schwartzKernelMap B (X ^ l)) (X ^ k) := by
  rw [gramMatrix_apply, schwartzKernelMap_apply]

/-- Cauchy kernel expansion `∑_{n=0}^∞ χ_n(x) χ*_n(y) = (y - x)⁻¹` for `‖x‖ < ‖y‖`
(repaired from `paper.tex:459`). -/
theorem tsum_monomialVec_mul_invMonomialVec {x y : ℂ} (hxy : ‖x‖ < ‖y‖) :
    ∑' n : ℕ, monomialVec x n * invMonomialVec y n = (y - x)⁻¹ := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg x) hxy
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hr : ‖x * y⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv]
    exact (mul_inv_lt_iff₀ hy_pos).mpr (by simpa using hxy)
  have hterm : (fun n : ℕ ↦ monomialVec x n * invMonomialVec y n) =
      fun n : ℕ ↦ y⁻¹ * (x * y⁻¹) ^ n := by
    ext n; rw [monomialVec_apply, invMonomialVec_apply, pow_succ', mul_pow]; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  have h1 : 1 - x * y⁻¹ ≠ 0 := by
    intro h0
    have hnorm : ‖x * y⁻¹‖ = 1 := by
      have : x * y⁻¹ = 1 := sub_eq_zero.mp (by linear_combination -h0)
      simp [this]
    linarith
  field_simp [hy_ne, h1]

end BilinearAndCauchy

/-! ### 2. Gauss–Borel Uniqueness, Symmetry, and Biorthogonality -/

section GaussBorelBiorthogonality

variable {K : Type*} [Field K]

/-- Existence and uniqueness of the Gauss–Borel factorization `G = S₁⁻¹ * diag(H) * S₂⁻ᵀ` for a
quasi-definite bilinear form (`paper.tex:484-493`). -/
theorem existsUnique_gaussBorel {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (hB : IsQuasiDefinite B) :
    ∃! _d : GaussBorelData B, True := by
  have hGB := (isQuasiDefinite_iff B).mp hB
  refine ⟨canonicalGaussBorel B hB, trivial, fun d _ ↦ ?_⟩
  let c := canonicalGaussBorel B hB
  change d = c
  obtain ⟨hS₁, hH, hS₂T⟩ := Matrix.unique_unitriangular_gaussBorel hGB
    d.hS₁ d.hH ⟨fun i j hij ↦ d.hS₂.1 j i hij, fun i ↦ d.hS₂.2 i⟩ d.hfac
    c.hS₁ c.hH ⟨fun i j hij ↦ c.hS₂.1 j i hij, fun i ↦ c.hS₂.2 i⟩ c.hfac
  exact GaussBorelData.ext hS₁ (by ext i j; exact congrFun (congrFun hS₂T j) i) hH

/-- The transpose of the semi-infinite lower triangular inverse `(L⁻¹)ᵀ` equals the upper
triangular inverse `(Lᵀ)⁻¹`. -/
theorem infLowerInv_transpose_eq_infUpperInv {L : ℕ → ℕ → K}
    (hL : Matrix.IsInfUnitLowerTriangular L) :
    ((Matrix.infLowerInv L : Matrix ℕ ℕ K)ᵀ : ℕ → ℕ → K) =
      Matrix.infUpperInv (L : Matrix ℕ ℕ K)ᵀ := by
  let LT : ℕ → ℕ → K := (L : Matrix ℕ ℕ K)ᵀ
  let LinvT : ℕ → ℕ → K := (Matrix.infLowerInv L : Matrix ℕ ℕ K)ᵀ
  have hLT : Matrix.IsInfUnitUpperTriangular LT := ⟨fun i j hij ↦ hL.1 j i hij, fun i ↦ hL.2 i⟩
  have hLinvT : Matrix.IsInfUnitUpperTriangular LinvT :=
    ⟨fun i j hij ↦ hL.infLowerInv.1 j i hij, fun i ↦ hL.infLowerInv.2 i⟩
  have hmul : Matrix.infMul LT LinvT = Matrix.infOne := by
    ext i j
    have hij := congrFun (congrFun
      (Matrix.infLowerInv_infMul hL.1 (fun k ↦ by rw [hL.2]; exact one_ne_zero)) j) i
    rw [Matrix.infMul_eq_sum_of_upper _ hLinvT.1]
    rw [Matrix.infMul_eq_sum_of_lower hL.infLowerInv.1] at hij
    have hsum : ∑ x ∈ range (j + 1), LT i x * LinvT x j =
        ∑ x ∈ range (j + 1), Matrix.infLowerInv L j x * L x i :=
      sum_congr rfl fun x _ ↦ by dsimp only [LT, LinvT]; rw [mul_comm]; rfl
    rw [hsum, hij]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.infOne_apply_ne h, Matrix.infOne_apply_ne (Ne.symm h)]
  calc
    LinvT
      = Matrix.infMul Matrix.infOne LinvT := (Matrix.infOne_infMul _).symm
    _ = Matrix.infMul (Matrix.infMul (Matrix.infUpperInv LT) LT) LinvT := by
          rw [Matrix.infUpperInv_infMul hLT.1 (fun k ↦ by rw [hLT.2]; exact one_ne_zero)]
    _ = Matrix.infMul (Matrix.infUpperInv LT) (Matrix.infMul LT LinvT) :=
          Matrix.infMul_assoc_of_col_bounded _ hLT.1.isInfColBounded hLinvT.1.isInfColBounded
    _ = Matrix.infUpperInv LT := by rw [hmul, Matrix.infMul_infOne]

/-- Symmetry of the Gram matrix implies `S₁ = S₂` (`paper.tex:497-501`). -/
theorem gaussBorel_symm_eq {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (hB : IsQuasiDefinite B)
    (d : GaussBorelData B) (hsymm : (gramMatrix B : Matrix ℕ ℕ K)ᵀ = gramMatrix B) :
    d.S₁ = d.S₂ := by
  have hGB := (isQuasiDefinite_iff B).mp hB
  let S₁T : ℕ → ℕ → K := (d.S₁ : Matrix ℕ ℕ K)ᵀ
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  have hd_U : Matrix.IsInfUnitUpperTriangular S₂T :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, fun i ↦ d.hS₂.2 i⟩
  have hfacT : gramMatrix B =
      Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₂) (Matrix.infDiag d.H))
        (Matrix.infUpperInv S₁T) := by
    have hT : (gramMatrix B : Matrix ℕ ℕ K)ᵀ =
        Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₂) (Matrix.infDiag d.H))
          (Matrix.infUpperInv S₁T) := by
      ext i j
      have hij := congrFun (congrFun d.hfac j) i
      change gramMatrix B j i =
        Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
          (Matrix.infUpperInv S₂T) j i at hij
      change gramMatrix B j i = _
      rw [hij, Matrix.infMul_eq_sum_of_upper _ (Matrix.infUpperInv_isInfUpperTriangular S₂T),
        Matrix.infMul_eq_sum_of_upper _ (Matrix.infUpperInv_isInfUpperTriangular S₁T)]
      have hLHS : ∑ k ∈ range (i + 1),
          Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H) j k *
            Matrix.infUpperInv S₂T k i =
          ∑ k ∈ range (max i j + 1),
            Matrix.infLowerInv d.S₁ j k * d.H k * Matrix.infUpperInv S₂T k i := by
        rw [← sum_subset (range_mono (by omega : i + 1 ≤ max i j + 1))]
        · exact sum_congr rfl fun k _ ↦ by rw [Matrix.infMul_infDiag]
        · intro k hk hknot; rw [mem_range] at hk hknot
          rw [Matrix.infUpperInv_of_gt S₂T (by omega), mul_zero]
      have hRHS : ∑ k ∈ range (j + 1),
          Matrix.infMul (Matrix.infLowerInv d.S₂) (Matrix.infDiag d.H) i k *
            Matrix.infUpperInv S₁T k j =
          ∑ k ∈ range (max i j + 1),
            Matrix.infLowerInv d.S₂ i k * d.H k * Matrix.infUpperInv S₁T k j := by
        rw [← sum_subset (range_mono (by omega : j + 1 ≤ max i j + 1))]
        · exact sum_congr rfl fun k _ ↦ by rw [Matrix.infMul_infDiag]
        · intro k hk hknot; rw [mem_range] at hk hknot
          rw [Matrix.infUpperInv_of_gt S₁T (by omega), mul_zero]
      rw [hLHS, hRHS]
      refine sum_congr rfl fun k _ ↦ ?_
      have h1 : Matrix.infUpperInv S₂T k i = Matrix.infLowerInv d.S₂ i k :=
        (congrFun (congrFun (infLowerInv_transpose_eq_infUpperInv d.hS₂) k) i).symm
      have h2 : Matrix.infUpperInv S₁T k j = Matrix.infLowerInv d.S₁ j k :=
        (congrFun (congrFun (infLowerInv_transpose_eq_infUpperInv d.hS₁) k) j).symm
      rw [h1, h2]; ring
    rwa [hsymm] at hT
  obtain ⟨hS₁₂, _, _⟩ := Matrix.unique_unitriangular_gaussBorel hGB
    d.hS₁ d.hH hd_U d.hfac d.hS₂ d.hH ⟨fun i j hij ↦ d.hS₁.1 j i hij, fun i ↦ d.hS₁.2 i⟩ hfacT
  exact hS₁₂

/-- Semi-infinite pairing matrix `B (P_{1,k}) (X^l) = (diag(H) * S₂⁻ᵀ)_{k,l}`. -/
theorem pairing_poly₁_monomial_eq_infMul {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (k l : ℕ) :
    B (poly₁ d k) (X ^ l) =
      Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (d.S₂ : Matrix ℕ ℕ K)ᵀ) k l := by
  have h1 : B (poly₁ d k) (X ^ l) = Matrix.infMul d.S₁ (gramMatrix B) k l := by
    rw [poly₁_def, map_sum, LinearMap.sum_apply, Matrix.infMul_eq_sum_of_lower d.hS₁.1]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, gramMatrix_apply]
  have h2 : Matrix.infMul d.S₁ (gramMatrix B) =
      Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (d.S₂ : Matrix ℕ ℕ K)ᵀ) := by
    rw [d.hfac, ← Matrix.infMul_assoc_of_row_bounded d.hS₁.1.isInfRowBounded
      ((Matrix.infLowerInv_isInfLowerTriangular d.S₁).infMul
        (Matrix.isInfDiag_isInfLowerTriangular d.H)).isInfRowBounded _,
      ← Matrix.infMul_assoc_of_row_bounded d.hS₁.1.isInfRowBounded
        (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded _,
      Matrix.infMul_infLowerInv d.hS₁.1 (fun i ↦ by rw [d.hS₁.2]; exact one_ne_zero),
      Matrix.infOne_infMul]
  rw [h1, h2]

/-- Semi-infinite pairing matrix `B (X^l) (P_{2,k}) = (S₁⁻¹ * diag(H))_{l,k}`. -/
theorem pairing_monomial_poly₂_eq_infMul {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B) (l k : ℕ) :
    B (X ^ l) (poly₂ d k) =
      Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H) l k := by
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  have hd_U : Matrix.IsInfUnitUpperTriangular S₂T :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, fun i ↦ d.hS₂.2 i⟩
  have h1 : B (X ^ l) (poly₂ d k) = Matrix.infMul (gramMatrix B) S₂T l k := by
    rw [poly₂_def, map_sum, Matrix.infMul_eq_sum_of_upper _ hd_U.1]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul, gramMatrix_apply, mul_comm]; rfl
  have h2 : Matrix.infMul (gramMatrix B) S₂T =
      Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H) := by
    rw [d.hfac, Matrix.infMul_assoc_of_col_bounded _
        (Matrix.infUpperInv_isInfUpperTriangular S₂T).isInfColBounded hd_U.1.isInfColBounded,
      Matrix.infUpperInv_infMul hd_U.1 (fun i ↦ by rw [hd_U.2]; exact one_ne_zero),
      Matrix.infMul_infOne]
  rw [h1, h2]

/-- Left orthogonality `B (P_{1,k}) (X^l) = δ_{l,k} H_k` for `l ≤ k` (`paper.tex:517`). -/
theorem orthogonality_poly₁_monomial {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    {k l : ℕ} (hlk : l ≤ k) :
    B (poly₁ d k) (X ^ l) = if l = k then d.H k else 0 := by
  let S₂T : ℕ → ℕ → K := (d.S₂ : Matrix ℕ ℕ K)ᵀ
  have hd_U : Matrix.IsInfUnitUpperTriangular S₂T :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, fun i ↦ d.hS₂.2 i⟩
  rw [pairing_poly₁_monomial_eq_infMul]
  change Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv S₂T) k l = _
  rw [Matrix.infDiag_infMul]
  by_cases h : l = k
  · subst h; simp only [↓reduceIte, Matrix.infUpperInv_diag, hd_U.2, inv_one, mul_one]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      Matrix.infUpperInv_of_gt S₂T (by omega), mul_zero]

/-- Right orthogonality `B (X^l) (P_{2,k}) = δ_{l,k} H_k` for `l ≤ k` (`paper.tex:518`). -/
theorem orthogonality_monomial_poly₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    {k l : ℕ} (hlk : l ≤ k) :
    B (X ^ l) (poly₂ d k) = if l = k then d.H k else 0 := by
  rw [pairing_monomial_poly₂_eq_infMul, Matrix.infMul_infDiag]
  by_cases h : l = k
  · subst h; simp only [↓reduceIte, Matrix.infLowerInv_diag, d.hS₁.2, inv_one, one_mul]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      Matrix.infLowerInv_of_lt d.S₁ (by omega), zero_mul]

/-- Biorthogonality `B (P_{1,k}) (P_{2,l}) = δ_{l,k} H_k` (`paper.tex:532`). -/
theorem biorthogonality_poly {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (k l : ℕ) :
    B (poly₁ d k) (poly₂ d l) = if l = k then d.H k else 0 := by
  rcases le_or_gt l k with hlk | hkl
  · rw [poly₂_def, map_sum, sum_eq_single l]
    · rw [← smul_eq_C_mul, map_smul, smul_eq_mul, d.hS₂.2 l, one_mul,
        orthogonality_poly₁_monomial d hlk]
    · intro j hj hjl; rw [mem_range] at hj
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul, orthogonality_poly₁_monomial d (by omega),
        ite_eq_right_iff.mpr (fun heq ↦ by omega), mul_zero]
    · intro hl; exact absurd (mem_range.mpr (Nat.lt_succ_self l)) hl
  · rw [ite_eq_right_iff.mpr (fun heq ↦ by omega), poly₁_def, map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun j hj ↦ ?_; rw [mem_range] at hj
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      orthogonality_monomial_poly₂ d (by omega),
      ite_eq_right_iff.mpr (fun heq ↦ by omega), mul_zero]

/-- For a symmetric positive-definite bilinear form on `ℝ[X]`, every leading principal
submatrix of its Gram matrix is positive definite (`paper.tex:497-498`). -/
theorem leadingPrincipal_gram_posDef_of_pos {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ}
    (hsymm : ∀ p q : ℝ[X], B p q = B q p) (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < B p p) (N : ℕ) :
    (Matrix.leadingPrincipal (gramMatrix B) N).PosDef := by
  let M := Matrix.leadingPrincipal (gramMatrix B) N
  have hHerm : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.leadingPrincipal_apply,
      gramMatrix_apply]
    exact hsymm (X ^ j.val) (X ^ i.val)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let P : ℝ[X] := ∑ i : Fin N, C (v i) * X ^ i.val
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    intro hP0
    have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff i₀.val) hP0
    rw [coeff_zero, finsetSum_coeff, sum_eq_single i₀] at hcoeff
    · simp only [coeff_C_mul_X_pow, ↓reduceIte] at hcoeff; exact hi₀ hcoeff
    · intro i _ hii₀
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hii₀]
    · intro hnot; exact absurd (mem_univ i₀) hnot
  have hP_eval : P = ∑ i : Fin N, v i • (X ^ i.val : ℝ[X]) :=
    sum_congr rfl fun i _ ↦ (smul_eq_C_mul _).symm
  have hquad : star v ⬝ᵥ (M *ᵥ v) = B P P := by
    calc star v ⬝ᵥ (M *ᵥ v)
        = ∑ i : Fin N, ∑ j : Fin N, v i * (v j * B (X ^ i.val) (X ^ j.val)) := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, M, Matrix.leadingPrincipal_apply,
            gramMatrix_apply]
          refine sum_congr rfl fun i _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
      _ = B P P := by
          rw [hP_eval]
          simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
          rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; exact hpos P hP_ne

/-- Any symmetric positive-definite bilinear form on `ℝ[X]` is quasi-definite. -/
theorem isQuasiDefinite_of_pos_symm {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ}
    (hsymm : ∀ p q : ℝ[X], B p q = B q p) (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < B p p) :
    IsQuasiDefinite B := by
  rw [isQuasiDefinite_iff]; intro N
  exact (leadingPrincipal_gram_posDef_of_pos hsymm hpos N).det_pos.ne'

/-- For a symmetric positive-definite bilinear form on `ℝ[X]`, every Gauss–Borel diagonal entry
is strictly positive (`paper.tex:502`). -/
theorem normSq_pos_of_pos_symm {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ}
    (hsymm : ∀ p q : ℝ[X], B p q = B q p) (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < B p p)
    (d : GaussBorelData B) (k : ℕ) : 0 < d.H k := by
  have hsymmG : (gramMatrix B : Matrix ℕ ℕ ℝ)ᵀ = gramMatrix B := by
    ext i j
    change gramMatrix B j i = gramMatrix B i j
    simp only [gramMatrix_apply]
    exact hsymm _ _
  have hS := gaussBorel_symm_eq (isQuasiDefinite_of_pos_symm hsymm hpos) d hsymmG
  have hpoly : poly₂ d k = poly₁ d k := by rw [poly₁_def, poly₂_def, hS]
  have hkk := biorthogonality_poly d k k
  rw [hpoly, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hkk
  rw [← hkk]
  exact hpos (poly₁ d k) (monic_poly₁ d k).ne_zero

/-- For a positive Borel measure `μ` on `ℝ`, every leading principal submatrix of its moment
matrix is positive definite (`paper.tex:497-498`). -/
theorem measureBilinearForm_leadingPrincipal_posDef (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < ∫ x : ℝ, p.eval x * p.eval x ∂μ) (N : ℕ) :
    (Matrix.leadingPrincipal (gramMatrix (measureBilinearForm μ hμ)) N).PosDef :=
  leadingPrincipal_gram_posDef_of_pos
    (fun p q ↦ by
      simp only [measureBilinearForm_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _))
    (fun p hp ↦ by rw [measureBilinearForm_apply]; exact hpos p hp) N

/-- For a positive Borel measure `μ` on `ℝ`, all leading principal minors of its moment matrix are
strictly positive (`paper.tex:497-498`). -/
theorem measureBilinearForm_leadingPrincipal_det_pos (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < ∫ x : ℝ, p.eval x * p.eval x ∂μ) (N : ℕ) :
    0 < (Matrix.leadingPrincipal (gramMatrix (measureBilinearForm μ hμ)) N).det :=
  (measureBilinearForm_leadingPrincipal_posDef μ hμ hpos N).det_pos

/-- Any positive Borel measure `μ` on `ℝ` with polynomial moments defines a quasi-definite
bilinear form (`paper.tex:497-502`). -/
theorem measureBilinearForm_isQuasiDefinite (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < ∫ x : ℝ, p.eval x * p.eval x ∂μ) :
    IsQuasiDefinite (measureBilinearForm μ hμ) := by
  rw [isQuasiDefinite_iff]; intro N
  exact (measureBilinearForm_leadingPrincipal_det_pos μ hμ hpos N).ne'

/-- For a positive Borel measure `μ` on `ℝ`, all Gauss–Borel diagonal squared norms `H_k` are
strictly positive (`paper.tex:502`). -/
theorem measureBilinearForm_normSq_pos (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < ∫ x : ℝ, p.eval x * p.eval x ∂μ)
    (d : GaussBorelData (measureBilinearForm μ hμ)) (k : ℕ) : 0 < d.H k :=
  normSq_pos_of_pos_symm
    (fun p q ↦ by
      simp only [measureBilinearForm_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _))
    (fun p hp ↦ by rw [measureBilinearForm_apply]; exact hpos p hp) d k

end GaussBorelBiorthogonality

/-! ### 3. Second-Kind Functions and $LU$ Representation -/

section SecondKindFunctions

/-- Semi-infinite $LU$ representation `C₁ = H * S₂⁻ᵀ` of the first second-kind Laurent
coefficients (`paper.tex:735`). -/
theorem secondKindSeries₁_eq_infMul {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n l : ℕ) :
    secondKindSeries₁ d n l =
      Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (d.S₂ : Matrix ℕ ℕ K)ᵀ) n l := by
  rw [secondKindSeries₁_apply, pairing_poly₁_monomial_eq_infMul]

/-- Semi-infinite $LU$ representation `C₂ = H * S₁⁻ᵀ` of the second second-kind Laurent
coefficients (repaired from `paper.tex:739`). -/
theorem secondKindSeries₂_eq_infMul {K : Type*} [Field K]
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n l : ℕ) :
    secondKindSeries₂ d n l =
      Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (d.S₁ : Matrix ℕ ℕ K)ᵀ) n l := by
  rw [secondKindSeries₂_apply, pairing_monomial_poly₂_eq_infMul, Matrix.infMul_infDiag,
    Matrix.infDiag_infMul, mul_comm]
  have h := congrFun (congrFun (infLowerInv_transpose_eq_infUpperInv d.hS₁) n) l
  rw [← h]; rfl

private lemma complex_cauchy_tsum_aux {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0) {z : ℂ} (hRz : R < ‖z‖)
    (P : ℂ[X]) :
    ∫ x : ℝ, P.eval (x : ℂ) * (z - (x : ℂ))⁻¹ ∂μ =
      ∑' l : ℕ, (∫ x : ℝ, P.eval (x : ℂ) * (x : ℂ) ^ l ∂μ) * invMonomialVec z l := by
  have hP_cont : Continuous (fun x : ℝ ↦ P.eval (x : ℂ)) :=
    P.continuous.comp Complex.continuous_ofReal
  obtain ⟨M, hM_nonneg, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-R) R, ‖P.eval (x : ℂ)‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_norm.comp hP_cont).continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hx' := hM₀ x hx
    simp only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] at hx'
    exact hx'.trans (le_max_left _ _)
  let f : ℕ → ℝ → ℂ := fun l ↦
    (Set.Icc (-R) R).indicator fun x ↦ P.eval (x : ℂ) * (x : ℂ) ^ l * invMonomialVec z l
  have hf_meas : ∀ l : ℕ, AEStronglyMeasurable (f l) μ := fun l ↦
    ((hP_cont.mul (Complex.continuous_ofReal.pow l)).mul
      continuous_const).aestronglyMeasurable.indicator measurableSet_Icc
  have hR_le : ∀ {x : ℝ}, x ∈ Set.Icc (-R) R → ‖(x : ℂ)‖ ≤ R := fun hx ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hx
  by_cases hIcc_empty : (Set.Icc (-R) R).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hIcc_empty
    have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (x₀ : ℂ)) (hR_le hx₀)
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR_nonneg hRz
    have hr_lt : R / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hRz
    have hbound : ∀ (l : ℕ) (x : ℝ), ‖f l x‖ ≤ M * ‖z‖⁻¹ * (R / ‖z‖) ^ l := by
      intro l x; by_cases hx : x ∈ Set.Icc (-R) R
      · simp only [f, Set.indicator_of_mem hx, norm_mul, norm_pow, invMonomialVec_apply,
          norm_inv, pow_succ]
        have hxR : ‖(x : ℂ)‖ ^ l ≤ R ^ l := pow_le_pow_left₀ (norm_nonneg _) (hR_le hx) l
        calc
          ‖P.eval (x : ℂ)‖ * ‖(x : ℂ)‖ ^ l * (‖z‖⁻¹ ^ l * ‖z‖⁻¹)
            ≤ M * R ^ l * (‖z‖⁻¹ ^ l * ‖z‖⁻¹) := by gcongr; exact hM x hx
          _ = M * ‖z‖⁻¹ * (R / ‖z‖) ^ l := by rw [div_eq_mul_inv, mul_pow]; ring
      · simp only [f, Set.indicator_of_notMem hx, norm_zero]; positivity
    have hsum_enorm : ∑' l : ℕ, ∫⁻ x : ℝ, ‖f l x‖ₑ ∂μ ≠ ⊤ := by
      have hterm_le : ∀ l : ℕ, ∫⁻ x : ℝ, ‖f l x‖ₑ ∂μ ≤
          ENNReal.ofReal (M * ‖z‖⁻¹ * (R / ‖z‖) ^ l) * μ Set.univ := fun l ↦ by
        calc
          ∫⁻ x : ℝ, ‖f l x‖ₑ ∂μ
            ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (M * ‖z‖⁻¹ * (R / ‖z‖) ^ l) ∂μ :=
              lintegral_mono fun x ↦ by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound l x)
          _ = ENNReal.ofReal (M * ‖z‖⁻¹ * (R / ‖z‖) ^ l) * μ Set.univ := by rw [lintegral_const]
      have hsum_real : Summable (fun l : ℕ ↦ M * ‖z‖⁻¹ * (R / ‖z‖) ^ l) :=
        (summable_geometric_of_lt_one (div_nonneg hR_nonneg hz_pos.le) hr_lt).mul_left
          (M * ‖z‖⁻¹)
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_le)
      rw [ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hsum_real]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
    have hae_lhs :
        (fun x : ℝ ↦ P.eval (x : ℂ) * (z - (x : ℂ))⁻¹) =ᵐ[μ] fun x : ℝ ↦ ∑' l : ℕ, f l x := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      have htsum : ∑' l : ℕ, f l x =
          P.eval (x : ℂ) * ∑' l : ℕ, monomialVec (x : ℂ) l * invMonomialVec z l := by
        simp only [f, Set.indicator_of_mem hx, monomialVec_apply, mul_assoc, tsum_mul_left]
      rw [htsum, tsum_monomialVec_mul_invMonomialVec (lt_of_le_of_lt (hR_le hx) hRz)]
    have hae_rhs : ∀ l : ℕ,
        ∫ x : ℝ, f l x ∂μ = (∫ x : ℝ, P.eval (x : ℂ) * (x : ℂ) ^ l ∂μ) * invMonomialVec z l := by
      intro l
      have hae_fl :
          f l =ᵐ[μ] fun x : ℝ ↦ P.eval (x : ℂ) * (x : ℂ) ^ l * invMonomialVec z l := by
        filter_upwards [ae_iff.mpr hsupp] with x hx
        simp [f, Set.indicator_of_mem hx]
      rw [integral_congr_ae hae_fl, integral_mul_const]
    rw [integral_congr_ae hae_lhs, integral_tsum hf_meas hsum_enorm]
    exact tsum_congr hae_rhs
  · rw [Set.not_nonempty_iff_eq_empty] at hIcc_empty
    rw [hIcc_empty, Set.compl_empty] at hsupp
    simp [Measure.measure_univ_eq_zero.mp hsupp]

/-- Laurent expansion of the first second-kind function `C_{1,n}(z)` outside `[-R, R]`
(`paper.tex:733-736`). -/
theorem secondKindComplex₁_eq_tsum {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {B : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ}
    (hB : ∀ p q : ℂ[X], B p q = ∫ x : ℝ, p.eval (x : ℂ) * q.eval (x : ℂ) ∂μ)
    (d : GaussBorelData B) (n : ℕ) {z : ℂ} (hRz : R < ‖z‖) :
    secondKindComplex₁ (poly₁ d) μ n z =
      ∑' l : ℕ, secondKindSeries₁ d n l * invMonomialVec z l := by
  rw [secondKindComplex₁_def, complex_cauchy_tsum_aux hsupp hRz (poly₁ d n)]
  exact tsum_congr fun l ↦ by rw [secondKindSeries₁_apply, hB]; simp

/-- Laurent expansion of the second second-kind function `C_{2,n}(z)` outside `[-R, R]`
(`paper.tex:737-740`). -/
theorem secondKindComplex₂_eq_tsum {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (Set.Icc (-R) R)ᶜ = 0)
    {B : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] ℂ}
    (hB : ∀ p q : ℂ[X], B p q = ∫ x : ℝ, p.eval (x : ℂ) * q.eval (x : ℂ) ∂μ)
    (d : GaussBorelData B) (n : ℕ) {z : ℂ} (hRz : R < ‖z‖) :
    secondKindComplex₂ (poly₂ d) μ n z =
      ∑' l : ℕ, secondKindSeries₂ d n l * invMonomialVec z l := by
  rw [secondKindComplex₂_def]
  have hcomm : (fun x : ℝ ↦ (z - (x : ℂ))⁻¹ * (poly₂ d n).eval (x : ℂ)) =
      fun x : ℝ ↦ (poly₂ d n).eval (x : ℂ) * (z - (x : ℂ))⁻¹ := by ext x; ring
  rw [hcomm, complex_cauchy_tsum_aux hsupp hRz (poly₂ d n)]
  refine tsum_congr fun l ↦ ?_; rw [secondKindSeries₂_apply, hB]
  have hcomm2 : (fun x : ℝ ↦ (poly₂ d n).eval (x : ℂ) * (x : ℂ) ^ l) =
      fun x : ℝ ↦ (X ^ l : ℂ[X]).eval (x : ℂ) * (poly₂ d n).eval (x : ℂ) := by
    ext x; simp [mul_comm]
  rw [hcomm2]

end SecondKindFunctions

end Papers.arxiv_1907_04280
