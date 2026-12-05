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

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Christoffel and Linear Spectral Transformations, Simple Perturbations

Formalization of Section 6.2 (Propositions 30, 32–33) and the simple-root part of Section 6.3
(Propositions 35–37) of Manuel Mañas's lecture notes *"Revisiting Biorthogonal Polynomials. An $LU$
factorization discussion"* (`arXiv:1907.04280`, `paper.tex:1393-1607`):

1. **Christoffel and linear spectral bilinear forms (`christoffelBilinearForm`,
   `IsLinearSpectralTransform`, `infPolyShift`)**: Gram matrix relations
   `christoffel_gramMatrix_eq` ($\hat{G} = W_C(\Lambda) G$) and `linearSpectral_gramMatrix_eq`
   ($\hat{G} W_G(\Lambda^\top) = W_C(\Lambda) G$), Hankel linear functional specialization
   `hankel_christoffel_linearFunctional`, and Markov function transformation identities
   `markov_christoffel_shift`, `markov_geronimus_shift`, and `markov_linearSpectral_shift`.
2. **Christoffel connectors and simple Christoffel perturbations (`christoffelConnector`,
   `simpleChristoffelConnector`)**: dual factorization `simpleChristoffelConnector_eq_right`,
   bidiagonal structure `simpleChristoffelConnector_bidiagonal`, polynomial connection formulas
   `simpleChristoffelConnector_poly₁` and `simpleChristoffelConnector_poly₂`, diagonal entry
   evaluation `simpleChristoffelConnector_diag_eq`, Christoffel–Darboux kernel shift
   `simpleChristoffel_cdKernel`, simple Christoffel formulas `simpleChristoffel_formulas`,
   quasi-determinant forms `simpleChristoffel_quasiDet`, and Hankel reductions
   `simpleChristoffel_hankel_formulas`.

## Main declarations

* `Papers.arxiv_1907_04280.christoffelBilinearForm`, `Papers.arxiv_1907_04280.infPolyShift`,
  `Papers.arxiv_1907_04280.christoffel_gramMatrix_eq`,
  `Papers.arxiv_1907_04280.IsLinearSpectralTransform`,
  `Papers.arxiv_1907_04280.linearSpectral_gramMatrix_eq`,
  `Papers.arxiv_1907_04280.hankel_christoffel_linearFunctional`,
  `Papers.arxiv_1907_04280.markov_christoffel_shift`,
  `Papers.arxiv_1907_04280.markov_geronimus_shift`,
  `Papers.arxiv_1907_04280.markov_linearSpectral_shift`
* `Papers.arxiv_1907_04280.christoffelConnector`,
  `Papers.arxiv_1907_04280.simpleChristoffelConnector`,
  `Papers.arxiv_1907_04280.simpleChristoffelConnector_eq_right`,
  `Papers.arxiv_1907_04280.simpleChristoffelConnector_bidiagonal`,
  `Papers.arxiv_1907_04280.simpleChristoffelConnector_poly₁`,
  `Papers.arxiv_1907_04280.simpleChristoffelConnector_poly₂`,
  `Papers.arxiv_1907_04280.simpleChristoffelConnector_diag_eq`,
  `Papers.arxiv_1907_04280.simpleChristoffel_cdKernel`,
  `Papers.arxiv_1907_04280.simpleChristoffel_formulas`,
  `Papers.arxiv_1907_04280.quasiDetLast_two`,
  `Papers.arxiv_1907_04280.simpleChristoffel_quasiDet`,
  `Papers.arxiv_1907_04280.simpleChristoffel_hankel_formulas`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`):
  - Section 6.2 (`paper.tex:1393-1495`, Propositions 30, 32–33): Christoffel, Geronimus, and
    linear spectral transformations of bilinear forms, Gram matrices, Hankel specializations, and
    Markov functions.
  - Section 6.3 (`paper.tex:1498-1607`, Propositions 35–37): Christoffel connectors, simple
    Christoffel perturbations via bidiagonal connectors, Christoffel–Darboux kernel connection,
    and quasi-determinant formulas.

## Formalization notes

* `paper.tex:1409` (Section 6.2, Proposition 30) prints
  $\langle P(x), Q(y) W_G(y) \rangle_{\hat{u}} = \langle P(x) W_C(x), Q(y) \rangle_u$ with an
  extraneous factor $W_G(y)$ for pure Christoffel perturbations ($\hat{u} = W_C u$); formalized
  with $W_G = 1$ in `christoffelBilinearForm` and `christoffel_isLinearSpectralTransform`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Christoffel and Linear Spectral Bilinear Forms, Gram Matrices, and Markov Shifts -/

section BilinearTransforms

variable {K : Type*}

/-- The *Christoffel transformation* of a bilinear form `B` on `K[X]` by `W_C : K[X]`,
defined by `⟨P, Q⟩_{\hat{u}} = ⟨P * W_C, Q⟩_u`. -/
def christoffelBilinearForm [CommSemiring K] (W_C : K[X])
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) : K[X] →ₗ[K] K[X] →ₗ[K] K where
  toFun P := B (P * W_C)
  map_add' P₁ P₂ := by rw [add_mul, map_add]
  map_smul' c P := by rw [smul_mul_assoc, map_smul, RingHom.id_apply]

@[simp] theorem christoffelBilinearForm_apply [CommSemiring K] (W_C : K[X])
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (P Q : K[X]) :
    christoffelBilinearForm W_C B P Q = B (P * W_C) Q := by
  rfl

/-- Semi-infinite shift polynomial `W(Λ) = ∑_{k=0}^{deg W} W_k Λ^k` acting on `ℕ → ℕ → K`. -/
def infPolyShift [Semiring K] (W : K[X]) : ℕ → ℕ → K :=
  ∑ k ∈ range (W.natDegree + 1), W.coeff k • (Matrix.infShiftPow k : ℕ → ℕ → K)

theorem infPolyShift_def [Semiring K] (W : K[X]) :
    infPolyShift W =
      ∑ k ∈ range (W.natDegree + 1), W.coeff k • (Matrix.infShiftPow k : ℕ → ℕ → K) := by
  rfl

theorem infPolyShift_apply [Semiring K] (W : K[X]) (i j : ℕ) :
    infPolyShift W i j =
      ∑ k ∈ range (W.natDegree + 1), W.coeff k * (Matrix.infShiftPow k : ℕ → ℕ → K) i j := by
  dsimp only [infPolyShift]; simp [Finset.sum_apply]

theorem infPolyShift_isInfUpperTriangular [Semiring K] (W : K[X]) :
    Matrix.IsInfUpperTriangular (infPolyShift W) := by
  intro i j hij; rw [infPolyShift_apply]
  exact sum_eq_zero fun k _ ↦ by simp [Matrix.infShiftPow_apply, show i + k ≠ j by omega]

theorem infPolyShift_of_lt [Semiring K] (W : K[X]) {i j : ℕ}
    (hij : i + W.natDegree + 1 ≤ j) : infPolyShift W i j = 0 := by
  rw [infPolyShift_apply]
  exact sum_eq_zero fun k hk ↦ by
    rw [mem_range] at hk; simp [Matrix.infShiftPow_apply, show i + k ≠ j by omega]

theorem infPolyShift_isInfRowBounded [Semiring K] (W : K[X]) :
    Matrix.IsInfRowBounded (infPolyShift W) :=
  fun i ↦ ⟨i + W.natDegree + 1, fun _ hj ↦ infPolyShift_of_lt W hj⟩

theorem infPolyShift_infMul_apply [Semiring K] (W : K[X]) (A : ℕ → ℕ → K) (i j : ℕ) :
    Matrix.infMul (infPolyShift W) A i j =
      ∑ k ∈ range (W.natDegree + 1), W.coeff k * A (i + k) j := by
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + W.natDegree + 1)
    (fun _ hm ↦ infPolyShift_of_lt W hm)]
  simp_rw [infPolyShift_apply, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  rw [sum_eq_single_of_mem (i + k) (mem_range.mpr (by omega))]
  · simp
  · intro m _ hmik; simp [Matrix.infShiftPow_apply, show i + k ≠ m by omega]

theorem infMul_infPolyShift_transpose_apply [CommSemiring K] (A : ℕ → ℕ → K)
    (W : K[X]) (i j : ℕ) :
    Matrix.infMul A (infPolyShift W)ᵀ i j =
      ∑ k ∈ range (W.natDegree + 1), A i (j + k) * W.coeff k := by
  have htr : ∀ a b, ((infPolyShift W)ᵀ : ℕ → ℕ → K) a b = infPolyShift W b a := fun _ _ ↦ rfl
  have hcol : ∀ m, j + W.natDegree + 1 ≤ m → ((infPolyShift W)ᵀ : ℕ → ℕ → K) m j = 0 :=
    fun m hm ↦ by rw [htr]; exact infPolyShift_of_lt W hm
  rw [Matrix.infMul_eq_sum_range_of_col_bound (M := j + W.natDegree + 1) hcol]
  simp_rw [htr, infPolyShift_apply, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  rw [sum_eq_single_of_mem (j + k) (mem_range.mpr (by omega))]
  · simp [mul_comm]
  · intro m _ hmjk; simp [Matrix.infShiftPow_apply, show j + k ≠ m by omega]

theorem infPolyShift_X_sub_C [Ring K] (a : K) :
    infPolyShift (X - C a) = Matrix.infShift - a • Matrix.infOne := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · ext i j; exact Subsingleton.elim _ _
  · ext i j
    rw [infPolyShift_apply, natDegree_X_sub_C, sum_range_succ, sum_range_one]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_add, coeff_neg, coeff_X_zero,
      coeff_C_zero, coeff_X_one, coeff_C_succ, Matrix.infShiftPow_apply, Nat.add_zero,
      Matrix.infShift_apply, sub_eq_add_neg]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.infOne_apply_eq]
      simp
    · rw [Matrix.infOne_apply_ne hij]
      simp [hij]

/-- **Christoffel Gram matrix identity**: `\hat{G} = W_C(Λ) G`. -/
theorem christoffel_gramMatrix_eq [CommSemiring K] (W_C : K[X])
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    gramMatrix (christoffelBilinearForm W_C B) =
      Matrix.infMul (infPolyShift W_C) (gramMatrix B) := by
  ext i j
  rw [gramMatrix_apply, christoffelBilinearForm_apply, infPolyShift_infMul_apply]
  have hpoly : X ^ i * W_C = ∑ k ∈ range (W_C.natDegree + 1), W_C.coeff k • X ^ (i + k) := by
    conv_lhs => rw [W_C.as_sum_range, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul, pow_add]; ring
  rw [hpoly, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, gramMatrix_apply, smul_eq_mul]

/-- A pair `(B, B_hat)` is a *linear spectral transformation* with polynomial pair `(W_C, W_G)`
when `B_hat P (Q * W_G) = B (P * W_C) Q` for all `P, Q : K[X]`. -/
def IsLinearSpectralTransform [CommSemiring K] (W_C W_G : K[X])
    (B B_hat : K[X] →ₗ[K] K[X] →ₗ[K] K) : Prop :=
  ∀ P Q : K[X], B_hat P (Q * W_G) = B (P * W_C) Q

theorem isLinearSpectralTransform_iff [CommSemiring K] (W_C W_G : K[X])
    (B B_hat : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    IsLinearSpectralTransform W_C W_G B B_hat ↔
      ∀ P Q : K[X], B_hat P (Q * W_G) = B (P * W_C) Q :=
  Iff.rfl

theorem christoffel_isLinearSpectralTransform [CommSemiring K] (W_C : K[X])
    (B : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    IsLinearSpectralTransform W_C 1 B (christoffelBilinearForm W_C B) := by
  intro P Q; simp

/-- **Linear spectral Gram matrix identity**: `\hat{G} W_G(Λ^\top) = W_C(Λ) G`. -/
theorem linearSpectral_gramMatrix_eq [CommSemiring K] {W_C W_G : K[X]}
    {B B_hat : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (h : IsLinearSpectralTransform W_C W_G B B_hat) :
    Matrix.infMul (gramMatrix B_hat) (infPolyShift W_G)ᵀ =
      Matrix.infMul (infPolyShift W_C) (gramMatrix B) := by
  ext i j
  rw [infMul_infPolyShift_transpose_apply, ← christoffel_gramMatrix_eq, gramMatrix_apply,
    christoffelBilinearForm_apply]
  have hpoly : X ^ j * W_G = ∑ k ∈ range (W_G.natDegree + 1), W_G.coeff k • X ^ (j + k) := by
    conv_lhs => rw [W_G.as_sum_range, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul, pow_add]; ring
  rw [← h (X ^ i) (X ^ j), hpoly, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, gramMatrix_apply, smul_eq_mul, mul_comm]

/-- **Hankel Christoffel transformation**: on `linearFunctionalBilinearForm u`, the Christoffel
transform by `W_C` multiplies `u` by `W_C`. -/
theorem hankel_christoffel_linearFunctional [CommSemiring K] (W_C : K[X])
    (u : K[X] →ₗ[K] K) :
    christoffelBilinearForm W_C (linearFunctionalBilinearForm u) =
      linearFunctionalBilinearForm (u ∘ₗ LinearMap.mulLeft K W_C) := by
  ext P Q
  simp only [christoffelBilinearForm_apply, linearFunctionalBilinearForm_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
  congr 1; ring

/-- **Markov function Christoffel shift**:
`∫ (x - r) / (y - x) dμ(x) = (y - r) ∫ (y - x)⁻¹ dμ(x) - ∫ 1 dμ(x)`. -/
theorem markov_christoffel_shift (μ : Measure ℝ) [IsFiniteMeasure μ] (r y : ℝ)
    (hy : ∀ᵐ x ∂μ, x ≠ y) (hint : Integrable (fun x : ℝ ↦ (y - x)⁻¹) μ) :
    ∫ x : ℝ, (x - r) * (y - x)⁻¹ ∂μ =
      (y - r) * (∫ x : ℝ, (y - x)⁻¹ ∂μ) - ∫ _ : ℝ, (1 : ℝ) ∂μ := by
  have hae : (fun x : ℝ ↦ (x - r) * (y - x)⁻¹) =ᵐ[μ]
      (fun x : ℝ ↦ (y - r) * (y - x)⁻¹ - 1) := by
    filter_upwards [hy] with x hx
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hx.symm
    field_simp; ring
  rw [integral_congr_ae hae, integral_sub (hint.const_mul (y - r)) (integrable_const (1 : ℝ)),
    integral_const_mul]

/-- **Markov function Geronimus shift**:
`∫ ((x - q)(y - x))⁻¹ dμ(x) + ξ (y - q)⁻¹ = (C₀(y) - C₀(q) + ξ) / (y - q)`. -/
theorem markov_geronimus_shift (μ : Measure ℝ) (q y ξ : ℝ) (hyq : y ≠ q)
    (hy : ∀ᵐ x ∂μ, x ≠ y) (hq : ∀ᵐ x ∂μ, x ≠ q)
    (hint_y : Integrable (fun x : ℝ ↦ (y - x)⁻¹) μ)
    (hint_q : Integrable (fun x : ℝ ↦ (q - x)⁻¹) μ) :
    (∫ x : ℝ, ((x - q) * (y - x))⁻¹ ∂μ) + ξ * (y - q)⁻¹ =
      ((∫ x : ℝ, (y - x)⁻¹ ∂μ) - (∫ x : ℝ, (q - x)⁻¹ ∂μ) + ξ) / (y - q) := by
  have hyq' : y - q ≠ 0 := sub_ne_zero.mpr hyq
  have hae : (fun x : ℝ ↦ ((x - q) * (y - x))⁻¹) =ᵐ[μ]
      (fun x : ℝ ↦ (y - q)⁻¹ * ((y - x)⁻¹ - (q - x)⁻¹)) := by
    filter_upwards [hy, hq] with x hxy hxq
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hqx : q - x ≠ 0 := sub_ne_zero.mpr hxq.symm
    have hxq' : x - q ≠ 0 := sub_ne_zero.mpr hxq
    field_simp; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_sub hint_y hint_q]
  field_simp

/-- **Markov function linear spectral shift**: combined Christoffel–Geronimus shift for
`C₀(z) = ∫ (z - x)⁻¹ dμ(x)`. -/
theorem markov_linearSpectral_shift (μ : Measure ℝ) (r q y ξ : ℝ) (hyq : y ≠ q)
    (hy : ∀ᵐ x ∂μ, x ≠ y) (hq : ∀ᵐ x ∂μ, x ≠ q)
    (hint_y : Integrable (fun x : ℝ ↦ (y - x)⁻¹) μ)
    (hint_q : Integrable (fun x : ℝ ↦ (q - x)⁻¹) μ) :
    (∫ x : ℝ, (x - r) * ((x - q) * (y - x))⁻¹ ∂μ) + ξ * (q - r) * (y - q)⁻¹ =
      ((y - r) * (∫ x : ℝ, (y - x)⁻¹ ∂μ) -
        (q - r) * (∫ x : ℝ, (q - x)⁻¹ ∂μ) + (q - r) * ξ) / (y - q) := by
  have hyq' : y - q ≠ 0 := sub_ne_zero.mpr hyq
  have hae : (fun x : ℝ ↦ (x - r) * ((x - q) * (y - x))⁻¹) =ᵐ[μ]
      (fun x : ℝ ↦ (y - q)⁻¹ * ((y - r) * (y - x)⁻¹ - (q - r) * (q - x)⁻¹)) := by
    filter_upwards [hy, hq] with x hxy hxq
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hqx : q - x ≠ 0 := sub_ne_zero.mpr hxq.symm
    have hxq' : x - q ≠ 0 := sub_ne_zero.mpr hxq
    field_simp; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub (hint_y.const_mul (y - r)) (hint_q.const_mul (q - r)),
    integral_const_mul, integral_const_mul]
  field_simp

end BilinearTransforms

/-! ### 2. Christoffel Connectors and Simple Christoffel Perturbations -/

section ChristoffelConnector

variable {K : Type*} [Field K]

private def infTr (A : ℕ → ℕ → K) : ℕ → ℕ → K := fun i j ↦ A j i

private lemma transpose_infMul {A : ℕ → ℕ → K} (hA : Matrix.IsInfRowBounded A)
    (B : ℕ → ℕ → K) :
    infTr (Matrix.infMul A B) = Matrix.infMul (infTr B) (infTr A) := by
  ext i j
  obtain ⟨M, hM⟩ := hA j
  dsimp only [infTr]
  rw [Matrix.infMul_eq_sum_range_of_row_bound hM,
    Matrix.infMul_eq_sum_range_of_col_bound (M := M) (fun k hk ↦ hM k hk)]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma transpose_infLowerInv {L : ℕ → ℕ → K}
    (hL : Matrix.IsInfUnitLowerTriangular L) :
    infTr (Matrix.infLowerInv L) = Matrix.infUpperInv (infTr L) := by
  have hLT : Matrix.IsInfUnitUpperTriangular (infTr L) := ⟨fun i j hij ↦ hL.1 j i hij, hL.2⟩
  have hinvT : Matrix.IsInfUpperTriangular (infTr (Matrix.infLowerInv L)) :=
    fun i j hij ↦ Matrix.infLowerInv_of_lt L hij
  have hmul : Matrix.infMul (infTr L) (infTr (Matrix.infLowerInv L)) = Matrix.infOne := by
    rw [← transpose_infMul (Matrix.infLowerInv_isInfLowerTriangular L).isInfRowBounded,
      Matrix.infLowerInv_infMul hL.1 (fun i ↦ by rw [hL.2]; exact one_ne_zero)]
    ext i j; change Matrix.infOne j i = Matrix.infOne i j
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Matrix.infOne_apply_ne hij, Matrix.infOne_apply_ne (Ne.symm hij)]
  have h1 : infTr (Matrix.infLowerInv L) =
      Matrix.infMul (Matrix.infMul (Matrix.infUpperInv (infTr L)) (infTr L))
        (infTr (Matrix.infLowerInv L)) := by
    rw [Matrix.infUpperInv_infMul hLT.1 (fun i ↦ by rw [hLT.2]; exact one_ne_zero),
      Matrix.infOne_infMul]
  rw [h1, Matrix.infMul_assoc_of_col_bounded _ hLT.1.isInfColBounded hinvT.isInfColBounded,
    hmul, Matrix.infMul_infOne]

private lemma infDiag_infMul_infTr (D : ℕ → K) (M : ℕ → ℕ → K) (i j : ℕ) :
    Matrix.infMul (Matrix.infDiag D) (infTr M) i j = D i * M j i := by
  rw [Matrix.infDiag_infMul]; rfl

/-- The *Christoffel connector* `ω = \hat{S}_1 W_C(\Lambda) S_1^{-1}`. -/
def christoffelConnector (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) : ℕ → ℕ → K :=
  Matrix.infMul (Matrix.infMul d_hat.S₁ (infPolyShift W_C)) (Matrix.infLowerInv d.S₁)

theorem christoffelConnector_def (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) :
    christoffelConnector W_C d d_hat =
      Matrix.infMul (Matrix.infMul d_hat.S₁ (infPolyShift W_C)) (Matrix.infLowerInv d.S₁) := by
  rfl

/-- Right-factor representation of the general Christoffel connector:
`ω = \hat{H} (S_2 \hat{S}_2^{-1})^\top H^{-1}`. -/
theorem christoffelConnector_eq_right (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) :
    christoffelConnector W_C d d_hat =
      Matrix.infMul
        (Matrix.infMul (Matrix.infDiag d_hat.H)
          (Matrix.infMul d.S₂ (Matrix.infLowerInv d_hat.S₂))ᵀ)
        (Matrix.infDiag fun k ↦ (d.H k)⁻¹) := by
  have hS₂T : Matrix.IsInfUnitUpperTriangular (infTr d.S₂) :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, d.hS₂.2⟩
  have hG : gramMatrix (christoffelBilinearForm W_C B) =
      Matrix.infMul (infPolyShift W_C) (gramMatrix B) := christoffel_gramMatrix_eq W_C B
  rw [d_hat.hfac, d.hfac] at hG
  have hleft :
      Matrix.infMul (Matrix.infDiag d_hat.H) (Matrix.infUpperInv (infTr d_hat.S₂)) =
        Matrix.infMul (christoffelConnector W_C d d_hat)
          (Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (infTr d.S₂))) := by
    have hmul :
        Matrix.infMul d_hat.S₁
          (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d_hat.S₁) (Matrix.infDiag d_hat.H))
            (Matrix.infUpperInv (infTr d_hat.S₂))) =
        Matrix.infMul d_hat.S₁
          (Matrix.infMul (infPolyShift W_C)
            (Matrix.infMul (Matrix.infMul (Matrix.infLowerInv d.S₁) (Matrix.infDiag d.H))
              (Matrix.infUpperInv (infTr d.S₂)))) := congrArg (Matrix.infMul d_hat.S₁) hG
    rw [← Matrix.infMul_assoc_of_row_col_bounded d_hat.hS₁.1.isInfRowBounded _
          (Matrix.infUpperInv_isInfUpperTriangular (infTr d_hat.S₂)).isInfColBounded,
        ← Matrix.infMul_assoc_of_row_bounded d_hat.hS₁.1.isInfRowBounded
          (Matrix.infLowerInv_isInfLowerTriangular d_hat.S₁).isInfRowBounded _,
        Matrix.infMul_infLowerInv d_hat.hS₁.1 (fun i ↦ by rw [d_hat.hS₁.2]; exact one_ne_zero),
        Matrix.infOne_infMul] at hmul
    have hrow : Matrix.IsInfRowBounded (christoffelConnector W_C d d_hat) :=
      (d_hat.hS₁.1.isInfRowBounded.infMul (infPolyShift_isInfRowBounded W_C)).infMul
        (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded
    rw [hmul]
    conv_lhs =>
      arg 2
      rw [← Matrix.infMul_assoc_of_row_col_bounded (infPolyShift_isInfRowBounded W_C) _
            (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂)).isInfColBounded]
    rw [← Matrix.infMul_assoc_of_row_col_bounded d_hat.hS₁.1.isInfRowBounded _
          (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂)).isInfColBounded,
        ← Matrix.infMul_assoc_of_row_bounded d_hat.hS₁.1.isInfRowBounded
          (infPolyShift_isInfRowBounded W_C) _,
        ← Matrix.infMul_assoc_of_row_bounded
          (d_hat.hS₁.1.isInfRowBounded.infMul (infPolyShift_isInfRowBounded W_C))
          (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded _,
        ← christoffelConnector_def W_C d d_hat,
        Matrix.infMul_assoc_of_row_col_bounded hrow _
          (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂)).isInfColBounded]
  have hright := congrArg
    (fun M ↦ Matrix.infMul (Matrix.infMul M (infTr d.S₂)) (Matrix.infDiag fun k ↦ (d.H k)⁻¹))
    hleft
  have h_id_rhs :
      Matrix.infMul
        (Matrix.infMul
          (Matrix.infMul (christoffelConnector W_C d d_hat)
            (Matrix.infMul (Matrix.infDiag d.H) (Matrix.infUpperInv (infTr d.S₂))))
          (infTr d.S₂))
        (Matrix.infDiag fun k ↦ (d.H k)⁻¹) =
      christoffelConnector W_C d d_hat := by
    rw [Matrix.infMul_assoc_of_col_bounded (christoffelConnector W_C d d_hat)
          ((Matrix.isInfDiag_isInfUpperTriangular d.H).infMul
            (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂))).isInfColBounded
          hS₂T.1.isInfColBounded,
        Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag d.H)
          (Matrix.infUpperInv_isInfUpperTriangular (infTr d.S₂)).isInfColBounded
          hS₂T.1.isInfColBounded,
        Matrix.infUpperInv_infMul hS₂T.1 (fun i ↦ by rw [hS₂T.2]; exact one_ne_zero),
        Matrix.infMul_infOne,
        Matrix.infMul_assoc_of_col_bounded (christoffelConnector W_C d d_hat)
          (Matrix.isInfDiag_isInfUpperTriangular d.H).isInfColBounded
          (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded]
    have hdiag : Matrix.infMul (Matrix.infDiag d.H) (Matrix.infDiag fun k ↦ (d.H k)⁻¹) =
        Matrix.infOne := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (d.hH i)]
      · simp [hij]
    rw [hdiag, Matrix.infMul_infOne]
  rw [h_id_rhs] at hright
  change _ = Matrix.infMul
    (Matrix.infMul (Matrix.infDiag d_hat.H)
      (infTr (Matrix.infMul d.S₂ (Matrix.infLowerInv d_hat.S₂))))
    (Matrix.infDiag fun k ↦ (d.H k)⁻¹)
  rw [← hright, transpose_infMul d.hS₂.1.isInfRowBounded, transpose_infLowerInv d_hat.hS₂,
    Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag d_hat.H)
      (Matrix.infUpperInv_isInfUpperTriangular (infTr d_hat.S₂)).isInfColBounded
      hS₂T.1.isInfColBounded]

theorem christoffelConnector_of_lt (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) {i j : ℕ} (hij : j < i) :
    christoffelConnector W_C d d_hat i j = 0 := by
  rw [christoffelConnector_eq_right, Matrix.infMul_infDiag]
  change Matrix.infMul (Matrix.infDiag d_hat.H)
    (infTr (Matrix.infMul d.S₂ (Matrix.infLowerInv d_hat.S₂))) i j * (d.H j)⁻¹ = 0
  rw [infDiag_infMul_infTr]
  have hM := d.hS₂.1.infMul (Matrix.infLowerInv_isInfLowerTriangular d_hat.S₂)
  rw [hM j i hij, mul_zero, zero_mul]

theorem christoffelConnector_diag (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) (k : ℕ) :
    christoffelConnector W_C d d_hat k k = d_hat.H k * (d.H k)⁻¹ := by
  rw [christoffelConnector_eq_right, Matrix.infMul_infDiag]
  change Matrix.infMul (Matrix.infDiag d_hat.H)
    (infTr (Matrix.infMul d.S₂ (Matrix.infLowerInv d_hat.S₂))) k k * (d.H k)⁻¹ = _
  rw [infDiag_infMul_infTr]
  have hM := d.hS₂.infMul d_hat.hS₂.infLowerInv
  rw [hM.2 k, mul_one]

private lemma infMul_S1_polyShift_row_bound (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) (i m : ℕ)
    (hm : i + W_C.natDegree + 1 ≤ m) :
    Matrix.infMul d_hat.S₁ (infPolyShift W_C) i m = 0 := by
  rw [Matrix.infMul_eq_sum_of_lower d_hat.hS₁.1, sum_eq_zero]
  intro r hr; rw [mem_range] at hr
  rw [infPolyShift_of_lt W_C (by omega), mul_zero]

theorem christoffelConnector_of_gt (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) {i j : ℕ}
    (hij : i + W_C.natDegree < j) :
    christoffelConnector W_C d d_hat i j = 0 := by
  dsimp only [christoffelConnector]
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + W_C.natDegree + 1)
      (infMul_S1_polyShift_row_bound W_C d_hat i)]
  refine sum_eq_zero fun m hm ↦ ?_; rw [mem_range] at hm
  rw [Matrix.infLowerInv_of_lt d.S₁ (by omega), mul_zero]

theorem christoffelConnector_superdiag_top {W_C : K[X]} (hW : W_C.Monic)
    {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) (k : ℕ) :
    christoffelConnector W_C d d_hat k (k + W_C.natDegree) = 1 := by
  dsimp only [christoffelConnector]
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := k + W_C.natDegree + 1)
      (infMul_S1_polyShift_row_bound W_C d_hat k),
    sum_eq_single_of_mem (k + W_C.natDegree) (mem_range.mpr (by omega))]
  · rw [Matrix.infLowerInv_diag, d.hS₁.2, inv_one, mul_one,
      Matrix.infMul_eq_sum_of_lower d_hat.hS₁.1,
      sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · rw [d_hat.hS₁.2, one_mul, infPolyShift_apply,
        sum_eq_single_of_mem W_C.natDegree (mem_range.mpr (by omega))]
      · simp [Matrix.infShiftPow_apply, hW.coeff_natDegree]
      · intro r _ hrW; simp [Matrix.infShiftPow_apply, hrW]
    · intro r hr hrk; rw [mem_range] at hr
      rw [infPolyShift_of_lt W_C (by omega), mul_zero]
  · intro m hm _
    rw [mem_range] at hm; rw [Matrix.infLowerInv_of_lt d.S₁ (by omega), mul_zero]

/-- General `poly₁` connection formula for the Christoffel connector `ω`:
`∑_{m=k}^{k + deg W_C} ω_{k, m} P_{1, m}(X) = W_C(X) \hat{P}_{1, k}(X)`. -/
theorem christoffelConnector_poly₁ (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) (k : ℕ) :
    ∑ m ∈ Ico k (k + W_C.natDegree + 1),
      christoffelConnector W_C d d_hat k m • poly₁ d m = W_C * poly₁ d_hat k := by
  have hmul : Matrix.infMul (christoffelConnector W_C d d_hat) d.S₁ =
      Matrix.infMul d_hat.S₁ (infPolyShift W_C) := by
    dsimp only [christoffelConnector]
    rw [Matrix.infMul_assoc_of_row_bounded
        (d_hat.hS₁.1.isInfRowBounded.infMul (infPolyShift_isInfRowBounded W_C))
        (Matrix.infLowerInv_isInfLowerTriangular d.S₁).isInfRowBounded d.S₁,
      Matrix.infLowerInv_infMul d.hS₁.1 (fun i ↦ by rw [d.hS₁.2]; exact one_ne_zero),
      Matrix.infMul_infOne]
  ext r
  rw [← lcoeff_apply, map_sum]
  have hlhs : ∑ m ∈ Ico k (k + W_C.natDegree + 1),
      lcoeff K r (christoffelConnector W_C d d_hat k m • poly₁ d m) =
      Matrix.infMul (christoffelConnector W_C d d_hat) d.S₁ k r := by
    rw [Matrix.infMul_eq_sum_range_of_row_bound (M := k + W_C.natDegree + 1)
        (fun m hm ↦ christoffelConnector_of_gt W_C d d_hat (by omega)),
      range_eq_Ico,
      ← Ico_union_Ico_eq_Ico (Nat.zero_le k) (by omega : k ≤ k + W_C.natDegree + 1),
      sum_union (disjoint_left.mpr fun m hm1 hm2 ↦ by simp only [mem_Ico] at hm1 hm2; omega)]
    have hpre : ∑ m ∈ Ico 0 k, christoffelConnector W_C d d_hat k m * d.S₁ m r = 0 :=
      sum_eq_zero fun m hm ↦ by
        rw [christoffelConnector_of_lt W_C d d_hat (mem_Ico.mp hm).2, zero_mul]
    rw [hpre, zero_add]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [lcoeff_apply, smul_eq_C_mul, coeff_C_mul]; congr 1
    by_cases hrm : r ≤ m
    · exact coeff_poly₁_of_le d hrm
    · rw [coeff_poly₁_of_gt d (by omega), d.hS₁.1 m r (by omega)]
  rw [hlhs, hmul, Matrix.infMul_eq_sum_of_lower d_hat.hS₁.1, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (poly₁ d_hat k).coeff a * W_C.coeff b),
    Nat.succ_eq_add_one]
  let M := min k r
  have hsub1 : range (M + 1) ⊆ range (k + 1) := range_mono (Nat.succ_le_succ (min_le_left k r))
  have hsub2 : range (M + 1) ⊆ range (r + 1) := range_mono (Nat.succ_le_succ (min_le_right k r))
  rw [← sum_subset hsub1, ← sum_subset hsub2]
  · refine sum_congr rfl fun s hs ↦ ?_; rw [mem_range] at hs
    have hsk : s ≤ k := by omega
    have hsr : s ≤ r := by omega
    rw [coeff_poly₁_of_le d_hat hsk, infPolyShift_apply]; congr 1
    by_cases hrsW : r - s ≤ W_C.natDegree
    · rw [sum_eq_single_of_mem (r - s) (mem_range.mpr (by omega))]
      · simp [Matrix.infShiftPow_apply, Nat.add_sub_of_le hsr]
      · intro t _ hts; simp [Matrix.infShiftPow_apply, show s + t ≠ r by omega]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sum_eq_zero]
      intro t ht; rw [mem_range] at ht
      simp [Matrix.infShiftPow_apply, show s + t ≠ r by omega]
  · intro s hs hsm; rw [mem_range] at hs hsm
    rw [coeff_poly₁_of_gt d_hat (by omega), zero_mul]
  · intro s hs hsm; rw [mem_range] at hs hsm
    rw [infPolyShift_isInfUpperTriangular W_C s r (by omega), mul_zero]

/-- General `poly₂` connection formula for the Christoffel connector `ω`:
`∑_{k=0}^m \hat{P}_{2, k}(y) \hat{H}_k^{-1} ω_{k, m} = P_{2, m}(y) H_m^{-1}`. -/
theorem christoffelConnector_poly₂ (W_C : K[X]) {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm W_C B)) (m : ℕ) (y : K) :
    ∑ k ∈ range (m + 1),
      (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ * christoffelConnector W_C d d_hat k m =
      (poly₂ d m).eval y * (d.H m)⁻¹ := by
  have hS₂T : Matrix.IsInfUnitUpperTriangular (infTr d.S₂) :=
    ⟨fun i j hij ↦ d.hS₂.1 j i hij, d.hS₂.2⟩
  have hS₂hatT : Matrix.IsInfUnitUpperTriangular (infTr d_hat.S₂) :=
    ⟨fun i j hij ↦ d_hat.hS₂.1 j i hij, d_hat.hS₂.2⟩
  have hstep1 :
      Matrix.infMul (Matrix.infDiag fun k ↦ (d_hat.H k)⁻¹) (christoffelConnector W_C d d_hat) =
        Matrix.infMul
          (Matrix.infMul (Matrix.infUpperInv (infTr d_hat.S₂)) (infTr d.S₂))
          (Matrix.infDiag fun k ↦ (d.H k)⁻¹) := by
    have hright : christoffelConnector W_C d d_hat =
        Matrix.infMul
          (Matrix.infMul (Matrix.infDiag d_hat.H)
            (infTr (Matrix.infMul d.S₂ (Matrix.infLowerInv d_hat.S₂))))
          (Matrix.infDiag fun k ↦ (d.H k)⁻¹) := christoffelConnector_eq_right W_C d d_hat
    rw [hright, transpose_infMul d.hS₂.1.isInfRowBounded, transpose_infLowerInv d_hat.hS₂,
      ← Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag fun k ↦ (d_hat.H k)⁻¹)
        ((Matrix.isInfDiag_isInfUpperTriangular d_hat.H).infMul
          ((Matrix.infUpperInv_isInfUpperTriangular (infTr d_hat.S₂)).infMul
            hS₂T.1)).isInfColBounded
        (Matrix.isInfDiag_isInfUpperTriangular _).isInfColBounded,
      ← Matrix.infMul_assoc_of_col_bounded (Matrix.infDiag fun k ↦ (d_hat.H k)⁻¹)
        (Matrix.isInfDiag_isInfUpperTriangular d_hat.H).isInfColBounded
        ((Matrix.infUpperInv_isInfUpperTriangular (infTr d_hat.S₂)).infMul
          hS₂T.1).isInfColBounded]
    have hdiag :
        Matrix.infMul (Matrix.infDiag fun k ↦ (d_hat.H k)⁻¹) (Matrix.infDiag d_hat.H) =
          Matrix.infOne := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (d_hat.hH i)]
      · simp [hij]
    rw [hdiag, Matrix.infOne_infMul]
  have hstep2 :
      Matrix.infMul (infTr d_hat.S₂)
        (Matrix.infMul (Matrix.infDiag fun k ↦ (d_hat.H k)⁻¹) (christoffelConnector W_C d d_hat)) =
        Matrix.infMul (infTr d.S₂) (Matrix.infDiag fun k ↦ (d.H k)⁻¹) := by
    have hassoc1 := Matrix.infMul_assoc_of_col_bounded (infTr d_hat.S₂)
      ((Matrix.infUpperInv_isInfUpperTriangular (infTr d_hat.S₂)).infMul hS₂T.1).isInfColBounded
      (Matrix.isInfDiag_isInfUpperTriangular fun k ↦ (d.H k)⁻¹).isInfColBounded
    have hassoc2 := Matrix.infMul_assoc_of_col_bounded (infTr d_hat.S₂)
      (Matrix.infUpperInv_isInfUpperTriangular (infTr d_hat.S₂)).isInfColBounded
      hS₂T.1.isInfColBounded
    rw [hstep1, ← hassoc1, ← hassoc2,
      Matrix.infMul_infUpperInv hS₂hatT.1 (fun i ↦ by rw [hS₂hatT.2]; exact one_ne_zero),
      Matrix.infOne_infMul]
  have hentry : ∀ j ∈ range (m + 1),
      ∑ k ∈ range (m + 1),
        d_hat.S₂ k j * (d_hat.H k)⁻¹ * christoffelConnector W_C d d_hat k m =
        d.S₂ m j * (d.H m)⁻¹ := by
    intro j _
    have hjm := congrFun (congrFun hstep2 j) m
    rw [Matrix.infMul_eq_sum_of_upper (infTr d_hat.S₂)
        ((Matrix.isInfDiag_isInfUpperTriangular _).infMul
          (fun a b hab ↦ christoffelConnector_of_lt W_C d d_hat hab)),
      Matrix.infMul_infDiag] at hjm
    dsimp only [infTr] at hjm
    simpa [mul_assoc] using hjm
  calc
    ∑ k ∈ range (m + 1),
        (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ * christoffelConnector W_C d d_hat k m
      = ∑ k ∈ range (m + 1),
          (∑ j ∈ range (m + 1), d_hat.S₂ k j * y ^ j) *
            (d_hat.H k)⁻¹ * christoffelConnector W_C d d_hat k m := by
          refine sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk; congr 2
          rw [poly₂_def, ← coe_evalRingHom, map_sum,
            ← sum_subset (range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp hk)))]
          · exact sum_congr rfl fun j _ ↦ by simp
          · intro j hj hjk; rw [mem_range] at hj hjk; simp [d_hat.hS₂.1 k j (by omega)]
    _ = ∑ j ∈ range (m + 1),
          (∑ k ∈ range (m + 1),
            d_hat.S₂ k j * (d_hat.H k)⁻¹ * christoffelConnector W_C d d_hat k m) * y ^ j := by
          simp_rw [sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j ∈ range (m + 1), (d.S₂ m j * (d.H m)⁻¹) * y ^ j :=
          sum_congr rfl fun j hj ↦ by rw [hentry j hj]
    _ = (poly₂ d m).eval y * (d.H m)⁻¹ := by
          rw [poly₂_def, ← coe_evalRingHom, map_sum, sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- The *simple Christoffel connector* `ω = \hat{S}_1 (\Lambda - a) S_1^{-1}` for `W_C = X - a`. -/
def simpleChristoffelConnector {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) : ℕ → ℕ → K :=
  Matrix.infMul (Matrix.infMul d_hat.S₁ (Matrix.infShift - a • Matrix.infOne))
    (Matrix.infLowerInv d.S₁)

theorem simpleChristoffelConnector_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) :
    simpleChristoffelConnector a d d_hat =
      Matrix.infMul (Matrix.infMul d_hat.S₁ (Matrix.infShift - a • Matrix.infOne))
        (Matrix.infLowerInv d.S₁) := by
  rfl

theorem simpleChristoffelConnector_eq_christoffelConnector {B : K[X] →ₗ[K] K[X] →ₗ[K] K}
    (a : K) (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) :
    simpleChristoffelConnector a d d_hat = christoffelConnector (X - C a) d d_hat := by
  dsimp only [simpleChristoffelConnector, christoffelConnector]
  rw [infPolyShift_X_sub_C]

/-- **Right representation of the simple Christoffel connector**:
`\hat{\omega} = \hat{H} (S_2 \hat{S}_2^{-1})^\top H^{-1}`. -/
theorem simpleChristoffelConnector_eq_right {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) :
    simpleChristoffelConnector a d d_hat =
      Matrix.infMul
        (Matrix.infMul (Matrix.infDiag d_hat.H)
          (Matrix.infMul d.S₂ (Matrix.infLowerInv d_hat.S₂))ᵀ)
        (Matrix.infDiag fun k ↦ (d.H k)⁻¹) := by
  rw [simpleChristoffelConnector_eq_christoffelConnector]
  exact christoffelConnector_eq_right (X - C a) d d_hat

/-- **Upper bidiagonal structure of the simple Christoffel connector**:
`ω_{k, k} = \hat{H}_k H_k^{-1}`, `ω_{k, k + 1} = 1`, and `ω_{k, j} = 0` for `j ∉ {k, k + 1}`. -/
theorem simpleChristoffelConnector_bidiagonal {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) :
    (∀ k : ℕ, simpleChristoffelConnector a d d_hat k k = d_hat.H k * (d.H k)⁻¹) ∧
    (∀ k : ℕ, simpleChristoffelConnector a d d_hat k (k + 1) = 1) ∧
    (∀ k j : ℕ, j ≠ k ∧ j ≠ k + 1 → simpleChristoffelConnector a d d_hat k j = 0) := by
  simp_rw [simpleChristoffelConnector_eq_christoffelConnector]
  refine ⟨christoffelConnector_diag (X - C a) d d_hat, ?_, ?_⟩
  · intro k; have hsup := christoffelConnector_superdiag_top (monic_X_sub_C a) d d_hat k
    rwa [natDegree_X_sub_C] at hsup
  · intro k j hkj
    rcases lt_or_gt_of_ne hkj.1 with hlt | hgt
    · exact christoffelConnector_of_lt (X - C a) d d_hat hlt
    · exact christoffelConnector_of_gt (X - C a) d d_hat (by rw [natDegree_X_sub_C]; omega)

/-- **First polynomial connection formula**:
`ω_{k, k} P_{1, k} + P_{1, k + 1} = (X - a) \hat{P}_{1, k}`. -/
theorem simpleChristoffelConnector_poly₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) (k : ℕ) :
    simpleChristoffelConnector a d d_hat k k • poly₁ d k + poly₁ d (k + 1) =
      (X - C a) * poly₁ d_hat k := by
  have h := christoffelConnector_poly₁ (X - C a) d d_hat k
  rw [natDegree_X_sub_C, ← simpleChristoffelConnector_eq_christoffelConnector] at h
  have hsum : ∑ m ∈ Ico k (k + 1 + 1),
      simpleChristoffelConnector a d d_hat k m • poly₁ d m =
      simpleChristoffelConnector a d d_hat k k • poly₁ d k + poly₁ d (k + 1) := by
    rw [sum_Ico_succ_top (Nat.le_add_right k 1), Nat.Ico_succ_singleton, sum_singleton]
    simp [(simpleChristoffelConnector_bidiagonal a d d_hat).2.1 k]
  rwa [hsum] at h

/-- **Second polynomial connection formula**:
`∑_{k=0}^m \hat{P}_{2, k}(y) \hat{H}_k^{-1} ω_{k, m} = P_{2, m}(y) H_m^{-1}`. -/
theorem simpleChristoffelConnector_poly₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) (m : ℕ) (y : K) :
    ∑ k ∈ range (m + 1),
      (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ * simpleChristoffelConnector a d d_hat k m =
      (poly₂ d m).eval y * (d.H m)⁻¹ := by
  simp_rw [simpleChristoffelConnector_eq_christoffelConnector]
  exact christoffelConnector_poly₂ (X - C a) d d_hat m y

/-- **Connector diagonal evaluation**: assuming `P_{1, n}(a) ≠ 0`,
`ω_{n, n} = -P_{1, n + 1}(a) / P_{1, n}(a) = \hat{H}_n / H_n`. -/
theorem simpleChristoffelConnector_diag_eq {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B)) (n : ℕ)
    (ha : (poly₁ d n).eval a ≠ 0) :
    simpleChristoffelConnector a d d_hat n n =
      -(poly₁ d (n + 1)).eval a / (poly₁ d n).eval a ∧
    simpleChristoffelConnector a d d_hat n n = d_hat.H n / d.H n := by
  have heval := congrArg (Polynomial.eval a) (simpleChristoffelConnector_poly₁ a d d_hat n)
  simp only [eval_add, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_X,
    sub_self, zero_mul] at heval
  have h1 : simpleChristoffelConnector a d d_hat n n =
      -(poly₁ d (n + 1)).eval a / (poly₁ d n).eval a := by
    rw [eq_div_iff ha]; linear_combination heval
  exact ⟨h1, by rw [(simpleChristoffelConnector_bidiagonal a d d_hat).1 n, div_eq_mul_inv]⟩

/-- **Christoffel–Darboux kernel shift**:
`(x - a) \hat{K}_n(x, y) - \hat{P}_{2, n}(y) \hat{H}_n^{-1} P_{1, n + 1}(x) = K_n(x, y)`. -/
theorem simpleChristoffel_cdKernel {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B))
    (n : ℕ) (x y : K) :
    (x - a) * cdKernel d_hat n x y -
      (poly₂ d_hat n).eval y * (d_hat.H n)⁻¹ * (poly₁ d (n + 1)).eval x =
      cdKernel d n x y := by
  have hbidiag := simpleChristoffelConnector_bidiagonal a d d_hat
  have hpoly₁ : ∀ k : ℕ,
      simpleChristoffelConnector a d d_hat k k * (poly₁ d k).eval x +
        (poly₁ d (k + 1)).eval x = (x - a) * (poly₁ d_hat k).eval x := by
    intro k
    have hev := congrArg (Polynomial.eval x) (simpleChristoffelConnector_poly₁ a d d_hat k)
    simpa [eval_add, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_X] using hev
  rw [cdKernel_def, cdKernel_def]
  calc
    (x - a) *
        (∑ k ∈ range (n + 1), (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ * (poly₁ d_hat k).eval x) -
        (poly₂ d_hat n).eval y * (d_hat.H n)⁻¹ * (poly₁ d (n + 1)).eval x
      = (∑ k ∈ range (n + 1), (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ *
          (simpleChristoffelConnector a d d_hat k k * (poly₁ d k).eval x +
            (poly₁ d (k + 1)).eval x)) -
        (poly₂ d_hat n).eval y * (d_hat.H n)⁻¹ * (poly₁ d (n + 1)).eval x := by
          rw [mul_sum]
          refine congrArg (· - _) (sum_congr rfl fun k _ ↦ ?_)
          rw [← mul_assoc, hpoly₁]; ring
    _ = ∑ m ∈ range (n + 1),
          (∑ k ∈ range (m + 1), (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ *
            simpleChristoffelConnector a d d_hat k m) * (poly₁ d m).eval x := by
          induction n with
          | zero => simp [hbidiag.1 0]; ring
          | succ m ih =>
            have hstep := eq_add_of_sub_eq ih
            have hrhs : ∑ k ∈ range (m + 1 + 1),
                (poly₂ d_hat k).eval y * (d_hat.H k)⁻¹ *
                  simpleChristoffelConnector a d d_hat k (m + 1) =
                (poly₂ d_hat m).eval y * (d_hat.H m)⁻¹ * 1 +
                  (poly₂ d_hat (m + 1)).eval y * (d_hat.H (m + 1))⁻¹ *
                    simpleChristoffelConnector a d d_hat (m + 1) (m + 1) := by
              rw [sum_range_succ, sum_range_succ, sum_eq_zero, zero_add, hbidiag.2.1 m]
              intro k hk; rw [mem_range] at hk
              rw [hbidiag.2.2 k (m + 1) ⟨by omega, by omega⟩, mul_zero]
            conv_rhs => rw [sum_range_succ]
            rw [sum_range_succ, hstep, hrhs]; ring
    _ = ∑ m ∈ range (n + 1), (poly₂ d m).eval y * (d.H m)⁻¹ * (poly₁ d m).eval x :=
          sum_congr rfl fun m _ ↦ by rw [simpleChristoffelConnector_poly₂ a d d_hat m y]

/-! ### 3. Simple Christoffel Formulas, Quasi-Determinants, and Hankel Reduction -/

/-- **Simple Christoffel formulas**: for `W_C(X) = X - a` with `P_{1, n}(a) ≠ 0` and `x ≠ a`,
`\hat{P}_{1, n}(x)`, `\hat{P}_{2, n}(y)`, and `\hat{H}_n` are given explicitly in terms of
`P_{1, n}`, `P_{1, n + 1}`, `K_n(a, y)`, and `H_n`. -/
theorem simpleChristoffel_formulas {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B))
    (n : ℕ) (x y : K) (ha : (poly₁ d n).eval a ≠ 0) (hxa : x ≠ a) :
    (poly₁ d_hat n).eval x =
      (x - a)⁻¹ *
        ((poly₁ d (n + 1)).eval x -
          ((poly₁ d (n + 1)).eval a / (poly₁ d n).eval a) * (poly₁ d n).eval x) ∧
    (poly₂ d_hat n).eval y = (cdKernel d n a y / (poly₁ d n).eval a) * d.H n ∧
    d_hat.H n = -((poly₁ d (n + 1)).eval a / (poly₁ d n).eval a) * d.H n := by
  obtain ⟨hdiag1, hdiag2⟩ := simpleChristoffelConnector_diag_eq a d d_hat n ha
  have hH_hat : d_hat.H n = -((poly₁ d (n + 1)).eval a / (poly₁ d n).eval a) * d.H n := by
    have h := hdiag1.symm.trans hdiag2
    rw [eq_div_iff (d.hH n)] at h
    linear_combination -h
  have hP₁_succ : (poly₁ d (n + 1)).eval a ≠ 0 := by
    intro h0; apply d_hat.hH n; rw [hH_hat, h0, zero_div, neg_zero, zero_mul]
  have hxa' : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have hP₁ : (poly₁ d_hat n).eval x =
      (x - a)⁻¹ *
        ((poly₁ d (n + 1)).eval x -
          ((poly₁ d (n + 1)).eval a / (poly₁ d n).eval a) * (poly₁ d n).eval x) := by
    have hev := congrArg (Polynomial.eval x) (simpleChristoffelConnector_poly₁ a d d_hat n)
    simp only [eval_add, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_X] at hev
    rw [hdiag1] at hev
    rw [eq_inv_mul_iff_mul_eq₀ hxa', ← hev]; ring
  have hP₂ : (poly₂ d_hat n).eval y = (cdKernel d n a y / (poly₁ d n).eval a) * d.H n := by
    have hcd := simpleChristoffel_cdKernel a d d_hat n a y
    simp only [sub_self, zero_mul, zero_sub] at hcd
    have hH_inv : (d_hat.H n)⁻¹ =
        -(poly₁ d n).eval a / ((poly₁ d (n + 1)).eval a * d.H n) := by
      rw [hH_hat]; field_simp [ha, hP₁_succ, d.hH n]
    rw [hH_inv] at hcd
    have hdH := d.hH n
    field_simp [ha, hP₁_succ, hdH] at hcd ⊢
    rw [hcd, mul_comm]
  exact ⟨hP₁, hP₂, hH_hat⟩

/-- Explicit formula for the `2 × 2` bordered scalar quasi-determinant `quasiDetLast`. -/
theorem quasiDetLast_two (M : Matrix (Fin 2) (Fin 2) K) :
    quasiDetLast M = M 1 1 - M 1 0 * (M 0 0)⁻¹ * M 0 1 := by
  rw [quasiDetLast_def]
  simp only [Fin.sum_univ_one]
  have hinv : (M.submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 0 = (M 0 0)⁻¹ := by
    rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
    simp [Matrix.submatrix_apply]
  rw [hinv]
  rfl

/-- **Quasi-determinant form of the simple Christoffel formulas**: expresses `\hat{P}_{1, n}(x)`,
`\hat{P}_{2, n}(y)`, and `\hat{H}_n` via `2 × 2` bordered quasi-determinants `Θ_*`. -/
theorem simpleChristoffel_quasiDet {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B))
    (n : ℕ) (x y : K) (ha : (poly₁ d n).eval a ≠ 0) (hxa : x ≠ a) :
    (poly₁ d_hat n).eval x =
      (x - a)⁻¹ *
        quasiDetLast !![(poly₁ d n).eval a, (poly₁ d n).eval x;
          (poly₁ d (n + 1)).eval a, (poly₁ d (n + 1)).eval x] ∧
    (poly₂ d_hat n).eval y =
      -quasiDetLast !![(poly₁ d n).eval a, d.H n; cdKernel d n a y, 0] ∧
    d_hat.H n =
      quasiDetLast !![(poly₁ d n).eval a, d.H n; (poly₁ d (n + 1)).eval a, 0] := by
  obtain ⟨hP₁, hP₂, hH⟩ := simpleChristoffel_formulas a d d_hat n x y ha hxa
  refine ⟨?_, ?_, ?_⟩
  · rw [hP₁, quasiDetLast_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_mul_inv]
  · rw [hP₂, quasiDetLast_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_mul_inv]; ring
  · rw [hH, quasiDetLast_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      div_eq_mul_inv]; ring

/-- **Hankel reduction of simple Christoffel formulas**: when `S₁ = S₂` and `\hat{S}_1 = \hat{S}_2`,
the two `2 × 2` quasi-determinant expressions for `\hat{P}_n(x)` coincide. -/
theorem simpleChristoffel_hankel_formulas {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (a : K)
    (d : GaussBorelData B)
    (d_hat : GaussBorelData (christoffelBilinearForm (X - C a) B))
    (hS : d.S₁ = d.S₂) (hS_hat : d_hat.S₁ = d_hat.S₂)
    (n : ℕ) (x : K) (ha : (poly₂ d n).eval a ≠ 0) (hxa : x ≠ a) :
    (poly₂ d_hat n).eval x =
      (x - a)⁻¹ *
        quasiDetLast !![(poly₂ d n).eval a, (poly₂ d n).eval x;
          (poly₂ d (n + 1)).eval a, (poly₂ d (n + 1)).eval x] ∧
    (poly₂ d_hat n).eval x =
      -quasiDetLast !![(poly₂ d n).eval a, d.H n; cdKernel d n a x, 0] := by
  have hpoly : poly₁ d = poly₂ d := by ext k; rw [poly₁_def, poly₂_def, hS]
  have hpoly_hat : poly₁ d_hat = poly₂ d_hat := by ext k; rw [poly₁_def, poly₂_def, hS_hat]
  have ha₁ : (poly₁ d n).eval a ≠ 0 := by rwa [hpoly]
  obtain ⟨h1, h2, _⟩ := simpleChristoffel_quasiDet a d d_hat n x x ha₁ hxa
  rw [hpoly_hat, hpoly] at h1
  rw [hpoly] at h2
  exact ⟨h1, h2⟩

end ChristoffelConnector

end Papers.arxiv_1907_04280
