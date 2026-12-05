module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GaussBorel
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Core Definitions for Gauss–Borel Biorthogonal Polynomials

Foundational definitions and `@[simp]` / `_def` evaluation API for Manuel Mañas's lecture notes
*"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`):

1. **Finite $LDU$ and Cholesky factorizations**: `IsFinUnitLower`, `IsFinUnitUpper`,
   `HasFinLDU`, `IsSymmetricLDU`, `IsHermitianLDU`, and block Schur complements
   `schurComplement₁₁`, `schurComplement₂₂`.
2. **Bilinear forms on polynomials and Gram matrices**: `gramMatrix`, `IsHankelMatrix`,
   `measureBilinearForm`, `linearFunctionalBilinearForm`, `integralKernelBilinearForm`, and
   monomial basis vectors `monomialVec`, `invMonomialVec`.
3. **Quasi-definite bilinear forms and Gauss–Borel biorthogonal polynomials**:
   `IsQuasiDefinite`, `GaussBorelData`, `canonicalGaussBorel`, `poly₁`, `poly₂`, and the
   semi-infinite derivation matrix `derivInfMatrix`.
4. **Quasi-determinants, second-kind functions, spectral matrices, and Christoffel–Darboux
   kernels**: `quasiDet₁`, `quasiDet₂`, `quasiDetLast`, `secondKindSeries₁`, `secondKindSeries₂`,
   `secondKindComplex₁`, `secondKindComplex₂`, `spectralMatrix₁`, `spectralMatrix₂`,
   `cdKernel`, `cdKernelX`, `cdKernelY`, and `mixedCdKernel`.

## Main declarations

* `Papers.arxiv_1907_04280.IsFinUnitLower`, `Papers.arxiv_1907_04280.IsFinUnitUpper`,
  `Papers.arxiv_1907_04280.HasFinLDU`, `Papers.arxiv_1907_04280.IsSymmetricLDU`,
  `Papers.arxiv_1907_04280.IsHermitianLDU`, `Papers.arxiv_1907_04280.schurComplement₁₁`,
  `Papers.arxiv_1907_04280.schurComplement₁₁_def`, `Papers.arxiv_1907_04280.schurComplement₂₂`,
  `Papers.arxiv_1907_04280.schurComplement₂₂_def`
* `Papers.arxiv_1907_04280.gramMatrix`, `Papers.arxiv_1907_04280.IsHankelMatrix`,
  `Papers.arxiv_1907_04280.measureBilinearForm`,
  `Papers.arxiv_1907_04280.linearFunctionalBilinearForm`,
  `Papers.arxiv_1907_04280.integralKernelBilinearForm`,
  `Papers.arxiv_1907_04280.monomialVec`, `Papers.arxiv_1907_04280.invMonomialVec`
* `Papers.arxiv_1907_04280.IsQuasiDefinite`, `Papers.arxiv_1907_04280.GaussBorelData`,
  `Papers.arxiv_1907_04280.canonicalGaussBorel`,
  `Papers.arxiv_1907_04280.poly₁`, `Papers.arxiv_1907_04280.poly₂`,
  `Papers.arxiv_1907_04280.derivInfMatrix`
* `Papers.arxiv_1907_04280.quasiDet₁`, `Papers.arxiv_1907_04280.quasiDet₁_def`,
  `Papers.arxiv_1907_04280.quasiDet₂`, `Papers.arxiv_1907_04280.quasiDet₂_def`,
  `Papers.arxiv_1907_04280.quasiDetLast`, `Papers.arxiv_1907_04280.quasiDetLast_def`,
  `Papers.arxiv_1907_04280.secondKindSeries₁`, `Papers.arxiv_1907_04280.secondKindSeries₂`,
  `Papers.arxiv_1907_04280.secondKindComplex₁`,
  `Papers.arxiv_1907_04280.secondKindComplex₁_def`,
  `Papers.arxiv_1907_04280.secondKindComplex₂`,
  `Papers.arxiv_1907_04280.secondKindComplex₂_def`,
  `Papers.arxiv_1907_04280.spectralMatrix₁`, `Papers.arxiv_1907_04280.spectralMatrix₂`,
  `Papers.arxiv_1907_04280.cdKernel`, `Papers.arxiv_1907_04280.cdKernelX`,
  `Papers.arxiv_1907_04280.cdKernelX_def`, `Papers.arxiv_1907_04280.cdKernelY`,
  `Papers.arxiv_1907_04280.cdKernelY_def`, `Papers.arxiv_1907_04280.mixedCdKernel`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`):
  - Section 2 (`paper.tex:189-475`): finite $LDU$/Cholesky predicates, Schur complements,
    bilinear forms on $K[X]$, Gram matrices, Hankel symmetry, and monomial vectors $\chi, \chi^*$.
  - Section 3 (`paper.tex:477-938`, Definitions 1–4): quasi-definite bilinear forms, Gauss–Borel
    factorization $G = S_1^{-1} H S_2^{-\top}$, biorthogonal polynomials $P_{1,k}, P_{2,k}$,
    quasi-determinants $\Theta_1, \Theta_2, \Theta_*$, second-kind functions $C_{1,n}, C_{2,n}$,
    spectral matrices $J_1, J_2$, and Christoffel–Darboux kernels $K_n, K_n^{\mathrm{mix}}$.

## Formalization notes

`HasFinLDU` includes the nonsingularity guard `∀ i, d i ≠ 0` required for LDU uniqueness
(`paper.tex:235`, Section 2.1); see `README.md` (`## Formalization Notes`) for full notes.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Finite $LDU$, Cholesky, and Schur Complement Definitions -/

section FiniteLDU

variable {K : Type*}

/-- A finite `N × N` matrix `L` is *unit lower triangular* if `L i j = 0` for `i < j` and
`L i i = 1` for all `i`. -/
def IsFinUnitLower [Zero K] [One K] {N : ℕ} (L : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ i j : Fin N, i < j → L i j = 0) ∧ (∀ i : Fin N, L i i = 1)

theorem isFinUnitLower_iff [Zero K] [One K] {N : ℕ} (L : Matrix (Fin N) (Fin N) K) :
    IsFinUnitLower L ↔ (∀ i j : Fin N, i < j → L i j = 0) ∧ (∀ i : Fin N, L i i = 1) := by
  exact Iff.rfl

/-- A finite `N × N` matrix `U` is *unit upper triangular* if `U i j = 0` for `j < i` and
`U i i = 1` for all `i`. -/
def IsFinUnitUpper [Zero K] [One K] {N : ℕ} (U : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ i j : Fin N, j < i → U i j = 0) ∧ (∀ i : Fin N, U i i = 1)

theorem isFinUnitUpper_iff [Zero K] [One K] {N : ℕ} (U : Matrix (Fin N) (Fin N) K) :
    IsFinUnitUpper U ↔ (∀ i j : Fin N, j < i → U i j = 0) ∧ (∀ i : Fin N, U i i = 1) := by
  exact Iff.rfl

/-- A finite `N × N` matrix `A` admits a regular *$LDU$ factorization* `A = L * diagonal d * U`
with unit lower triangular `L`, invertible diagonal `d`, and unit upper triangular `U`. -/
def HasFinLDU [Field K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (L U : Matrix (Fin N) (Fin N) K) (d : Fin N → K),
    IsFinUnitLower L ∧ IsFinUnitUpper U ∧ (∀ i : Fin N, d i ≠ 0) ∧
      A = L * Matrix.diagonal d * U

theorem hasFinLDU_iff [Field K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) :
    HasFinLDU A ↔ ∃ (L U : Matrix (Fin N) (Fin N) K) (d : Fin N → K),
      IsFinUnitLower L ∧ IsFinUnitUpper U ∧ (∀ i : Fin N, d i ≠ 0) ∧
        A = L * Matrix.diagonal d * U := by
  exact Iff.rfl

/-- Symmetric Cholesky factorization `A = L * diagonal d * Lᵀ` with unit lower triangular `L`. -/
def IsSymmetricLDU [Field K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (L : Matrix (Fin N) (Fin N) K) (d : Fin N → K) : Prop :=
  IsFinUnitLower L ∧ (∀ i : Fin N, d i ≠ 0) ∧ A = L * Matrix.diagonal d * Lᵀ

theorem isSymmetricLDU_iff [Field K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (L : Matrix (Fin N) (Fin N) K) (d : Fin N → K) :
    IsSymmetricLDU A L d ↔
      IsFinUnitLower L ∧ (∀ i : Fin N, d i ≠ 0) ∧ A = L * Matrix.diagonal d * Lᵀ := by
  exact Iff.rfl

/-- Hermitian Cholesky factorization `A = L * diagonal d * Lᴴ` with unit lower triangular `L`. -/
def IsHermitianLDU [Field K] [StarRing K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (L : Matrix (Fin N) (Fin N) K) (d : Fin N → K) : Prop :=
  IsFinUnitLower L ∧ (∀ i : Fin N, d i ≠ 0) ∧ A = L * Matrix.diagonal d * Lᴴ

theorem isHermitianLDU_iff [Field K] [StarRing K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (L : Matrix (Fin N) (Fin N) K) (d : Fin N → K) :
    IsHermitianLDU A L d ↔
      IsFinUnitLower L ∧ (∀ i : Fin N, d i ≠ 0) ∧ A = L * Matrix.diagonal d * Lᴴ := by
  exact Iff.rfl

/-- Block Schur complement `M \ A = D - C * A⁻¹ * B` with respect to the top-left block `A`. -/
def schurComplement₁₁ [Field K] {p q : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p p K) (B : Matrix p q K) (C : Matrix q p K) (D : Matrix q q K) :
    Matrix q q K :=
  Matrix.genSchurComplement₁₁ B C D A⁻¹

theorem schurComplement₁₁_def [Field K] {p q : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p p K) (B : Matrix p q K) (C : Matrix q p K) (D : Matrix q q K) :
    schurComplement₁₁ A B C D = D - C * A⁻¹ * B := by
  exact Matrix.genSchurComplement₁₁_def B C D A⁻¹

/-- Block Schur complement `M \ D = A - B * D⁻¹ * C` with respect to the bottom-right block `D`. -/
def schurComplement₂₂ [Field K] {p q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p p K) (B : Matrix p q K) (C : Matrix q p K) (D : Matrix q q K) :
    Matrix p p K :=
  Matrix.genSchurComplement₂₂ A B C D⁻¹

theorem schurComplement₂₂_def [Field K] {p q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p p K) (B : Matrix p q K) (C : Matrix q p K) (D : Matrix q q K) :
    schurComplement₂₂ A B C D = A - B * D⁻¹ * C := by
  exact Matrix.genSchurComplement₂₂_def A B C D⁻¹

end FiniteLDU

/-! ### 2. Bilinear Forms on Polynomials, Gram Matrices, and Monomial Vectors -/

section BilinearForms

variable {K : Type*}

/-- Semi-infinite Gram matrix `G_{k, l} = B (X ^ k) (X ^ l)` of a bilinear form `B` on `K[X]`. -/
def gramMatrix [CommSemiring K] (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k l : ℕ) : K :=
  B (X ^ k) (X ^ l)

@[simp] theorem gramMatrix_apply [CommSemiring K] (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (k l : ℕ) :
    gramMatrix B k l = B (X ^ k) (X ^ l) := by
  rfl

/-- A semi-infinite matrix `G : ℕ → ℕ → K` is a *Hankel matrix* if `G (i + 1) j = G i (j + 1)`
for all `i, j : ℕ`. -/
def IsHankelMatrix (G : ℕ → ℕ → K) : Prop :=
  ∀ i j : ℕ, G (i + 1) j = G i (j + 1)

theorem isHankelMatrix_iff (G : ℕ → ℕ → K) :
    IsHankelMatrix G ↔ ∀ i j : ℕ, G (i + 1) j = G i (j + 1) := by
  exact Iff.rfl

/-- Bilinear form on `ℝ[X]` induced by a Borel measure `μ` on `ℝ` with finite moments:
`⟨P, Q⟩_μ = ∫ x, P.eval x * Q.eval x ∂μ`. -/
def measureBilinearForm (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ) :
    ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ ∫ x : ℝ, p.eval x * q.eval x ∂μ
      map_add' := fun q₁ q₂ ↦ by
        have h : (fun x ↦ p.eval x * (q₁ + q₂).eval x) =
            (fun x ↦ p.eval x * q₁.eval x + p.eval x * q₂.eval x) := by
          ext x; rw [eval_add, mul_add]
        rw [h]
        exact integral_add (hμ p q₁) (hμ p q₂)
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h : (fun x ↦ p.eval x * (c • q).eval x) =
            (fun x ↦ c * (p.eval x * q.eval x)) := by
          ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
        rw [h, integral_const_mul] }
  map_add' p₁ p₂ := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have h : (fun x ↦ (p₁ + p₂).eval x * q.eval x) =
        (fun x ↦ p₁.eval x * q.eval x + p₂.eval x * q.eval x) := by
      ext x; rw [eval_add, add_mul]
    rw [h]
    exact integral_add (hμ p₁ q) (hμ p₂ q)
  map_smul' c p := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    have h : (fun x ↦ (c • p).eval x * q.eval x) =
        (fun x ↦ c * (p.eval x * q.eval x)) := by
      ext x; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
    rw [h, integral_const_mul]

@[simp] theorem measureBilinearForm_apply (μ : Measure ℝ)
    (hμ : ∀ p q : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ) (p q : ℝ[X]) :
    measureBilinearForm μ hμ p q = ∫ x : ℝ, p.eval x * q.eval x ∂μ := by
  rfl

/-- Bilinear form on `K[X]` induced by a linear functional `u : K[X] →ₗ[K] K`:
`⟨P, Q⟩_u = u (P * Q)`. -/
def linearFunctionalBilinearForm [CommSemiring K] (u : K[X] →ₗ[K] K) :
    K[X] →ₗ[K] K[X] →ₗ[K] K where
  toFun p :=
    { toFun := fun q ↦ u (p * q)
      map_add' := fun q₁ q₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun c q ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  map_add' p₁ p₂ := by
    refine LinearMap.ext fun q ↦ ?_
    simp [add_mul, map_add]
  map_smul' c p := by
    refine LinearMap.ext fun q ↦ ?_
    simp [map_smul]

@[simp] theorem linearFunctionalBilinearForm_apply [CommSemiring K] (u : K[X] →ₗ[K] K)
    (p q : K[X]) :
    linearFunctionalBilinearForm u p q = u (p * q) := by
  rfl

/-- Bilinear form on `ℝ[X]` induced by an integrable bivariate kernel `w : ℝ → ℝ → ℝ` on
`volume.prod volume`: `⟨P, Q⟩_w = ∫ z : ℝ × ℝ, P.eval z.1 * w z.1 z.2 * Q.eval z.2`. -/
def integralKernelBilinearForm (w : ℝ → ℝ → ℝ)
    (hw : ∀ p q : ℝ[X],
      Integrable (fun z : ℝ × ℝ ↦ p.eval z.1 * w z.1 z.2 * q.eval z.2)
        (volume.prod volume)) :
    ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ ∫ z : ℝ × ℝ, p.eval z.1 * w z.1 z.2 * q.eval z.2 ∂(volume.prod volume)
      map_add' := fun q₁ q₂ ↦ by
        have h : (fun z : ℝ × ℝ ↦ p.eval z.1 * w z.1 z.2 * (q₁ + q₂).eval z.2) =
            (fun z : ℝ × ℝ ↦
              p.eval z.1 * w z.1 z.2 * q₁.eval z.2 + p.eval z.1 * w z.1 z.2 * q₂.eval z.2) := by
          ext z; rw [eval_add]; ring
        rw [h]
        exact integral_add (hw p q₁) (hw p q₂)
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h : (fun z : ℝ × ℝ ↦ p.eval z.1 * w z.1 z.2 * (c • q).eval z.2) =
            (fun z : ℝ × ℝ ↦ c * (p.eval z.1 * w z.1 z.2 * q.eval z.2)) := by
          ext z; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
        rw [h, integral_const_mul] }
  map_add' p₁ p₂ := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have h : (fun z : ℝ × ℝ ↦ (p₁ + p₂).eval z.1 * w z.1 z.2 * q.eval z.2) =
        (fun z : ℝ × ℝ ↦
          p₁.eval z.1 * w z.1 z.2 * q.eval z.2 + p₂.eval z.1 * w z.1 z.2 * q.eval z.2) := by
      ext z; rw [eval_add]; ring
    rw [h]
    exact integral_add (hw p₁ q) (hw p₂ q)
  map_smul' c p := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    have h : (fun z : ℝ × ℝ ↦ (c • p).eval z.1 * w z.1 z.2 * q.eval z.2) =
        (fun z : ℝ × ℝ ↦ c * (p.eval z.1 * w z.1 z.2 * q.eval z.2)) := by
      ext z; rw [smul_eq_C_mul, eval_mul, eval_C]; ring
    rw [h, integral_const_mul]

@[simp] theorem integralKernelBilinearForm_apply (w : ℝ → ℝ → ℝ)
    (hw : ∀ p q : ℝ[X],
      Integrable (fun z : ℝ × ℝ ↦ p.eval z.1 * w z.1 z.2 * q.eval z.2)
        (volume.prod volume))
    (p q : ℝ[X]) :
    integralKernelBilinearForm w hw p q =
      ∫ z : ℝ × ℝ, p.eval z.1 * w z.1 z.2 * q.eval z.2 ∂(volume.prod volume) := by
  rfl

/-- Semi-infinite monomial vector `χ(x) = (1, x, x^2, …)ᵀ` with `n`-th entry `x ^ n`. -/
def monomialVec [Semiring K] (x : K) (n : ℕ) : K :=
  x ^ n

@[simp] theorem monomialVec_apply [Semiring K] (x : K) (n : ℕ) :
    monomialVec x n = x ^ n := by
  rfl

/-- Semi-infinite inverse monomial vector `χ*(z) = (z⁻¹, z⁻², z⁻³, …)ᵀ` with `n`-th entry
`z⁻¹ ^ (n + 1)`. -/
def invMonomialVec [DivisionSemiring K] (z : K) (n : ℕ) : K :=
  z⁻¹ ^ (n + 1)

@[simp] theorem invMonomialVec_apply [DivisionSemiring K] (z : K) (n : ℕ) :
    invMonomialVec z n = z⁻¹ ^ (n + 1) := by
  rfl

end BilinearForms

/-! ### 3. Quasi-Definite Bilinear Forms, Gauss–Borel Data, and Biorthogonal Polynomials -/

section Biorthogonal

variable {K : Type*} [Field K]

/-- A bilinear form `B` on `K[X]` is *quasi-definite* if all leading principal minors of its
Gram matrix are nonzero. -/
def IsQuasiDefinite (B : K[X] →ₗ[K] K[X] →ₗ[K] K) : Prop :=
  Matrix.HasGaussBorel (@gramMatrix K _ B)

theorem isQuasiDefinite_iff (B : K[X] →ₗ[K] K[X] →ₗ[K] K) :
    IsQuasiDefinite B ↔ Matrix.HasGaussBorel (@gramMatrix K _ B) := by
  exact Iff.rfl

/-- Gauss–Borel ($LDU$) factorization data `G = S₁⁻¹ * diag(H) * S₂⁻ᵀ` for a bilinear form `B`
on `K[X]`, where `S₁, S₂` are unit lower triangular and `H_k ≠ 0` for all `k`. -/
@[ext] structure GaussBorelData (B : K[X] →ₗ[K] K[X] →ₗ[K] K) where
  /-- First unit lower triangular factor `S₁`. -/
  S₁ : ℕ → ℕ → K
  /-- Second unit lower triangular factor `S₂`. -/
  S₂ : ℕ → ℕ → K
  /-- Diagonal sequence of squared norms `H_k`. -/
  H : ℕ → K
  /-- `S₁` is unit lower triangular. -/
  hS₁ : Matrix.IsInfUnitLowerTriangular S₁
  /-- `S₂` is unit lower triangular. -/
  hS₂ : Matrix.IsInfUnitLowerTriangular S₂
  /-- All diagonal entries `H_k` are nonzero. -/
  hH : ∀ k : ℕ, H k ≠ 0
  /-- Gauss–Borel factorization `G = S₁⁻¹ * diag(H) * S₂⁻ᵀ`. -/
  hfac : gramMatrix B =
    Matrix.infMul (Matrix.infMul (Matrix.infLowerInv S₁) (Matrix.infDiag H))
      (Matrix.infUpperInv S₂ᵀ)

/-- Canonical Gauss–Borel factorization of a quasi-definite bilinear form `B`. -/
def canonicalGaussBorel (B : K[X] →ₗ[K] K[X] →ₗ[K] K) (hB : IsQuasiDefinite B) :
    GaussBorelData B :=
  have hGB : Matrix.HasGaussBorel (@gramMatrix K _ B) := hB
  let ex := Matrix.exists_unitriangular_gaussBorel hGB
  let L := Classical.choose ex
  let hL_rest := Classical.choose_spec ex
  let d := Classical.choose hL_rest
  let hd_rest := Classical.choose_spec hL_rest
  let U := Classical.choose hd_rest
  let hU_rest := Classical.choose_spec hd_rest
  { S₁ := L
    S₂ := Uᵀ
    H := d
    hS₁ := hU_rest.1
    hS₂ := ⟨fun i j hij ↦ hU_rest.2.2.1.1 j i hij, fun i ↦ hU_rest.2.2.1.2 i⟩
    hH := hU_rest.2.1
    hfac := by
      have hTT : (Uᵀ)ᵀ = U := by ext i j; rfl
      rw [hTT]
      exact hU_rest.2.2.2 }

/-- First family of monic biorthogonal polynomials `P_{1,k}(X) = ∑_{j=0}^k (S₁)_{k,j} X^j`. -/
def poly₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) : K[X] :=
  ∑ j ∈ range (k + 1), C (d.S₁ k j) * X ^ j

theorem poly₁_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    poly₁ d k = ∑ j ∈ range (k + 1), C (d.S₁ k j) * X ^ j := by
  rfl

@[simp] theorem coeff_poly₁_of_le {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    {k j : ℕ} (hjk : j ≤ k) :
    (poly₁ d k).coeff j = d.S₁ k j := by
  rw [poly₁_def, ← lcoeff_apply, map_sum, sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [lcoeff_apply, Ne.symm hmj]
  · intro hj
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hjk)) hj

@[simp] theorem coeff_poly₁_of_gt {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    {k j : ℕ} (hkj : k < j) :
    (poly₁ d k).coeff j = 0 := by
  rw [poly₁_def, ← lcoeff_apply, map_sum]
  refine sum_eq_zero fun m hm ↦ ?_
  rw [mem_range] at hm
  simp [lcoeff_apply, show j ≠ m by omega]

theorem coeff_poly₁_self {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₁ d k).coeff k = 1 := by
  rw [coeff_poly₁_of_le d le_rfl, d.hS₁.2 k]

@[simp] theorem degree_poly₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₁ d k).degree = k := by
  refine le_antisymm ?_ ?_
  · rw [poly₁_def]
    refine (degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [mem_range] at hm
    exact (degree_C_mul_X_pow_le m (d.S₁ k m)).trans (by exact_mod_cast (by omega : m ≤ k))
  · exact le_degree_of_ne_zero (by rw [coeff_poly₁_self]; exact one_ne_zero)

@[simp] theorem natDegree_poly₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₁ d k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_poly₁ d k)

theorem monic_poly₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₁ d k).Monic := by
  rw [Monic, leadingCoeff, natDegree_poly₁, coeff_poly₁_self]

/-- Second family of monic biorthogonal polynomials `P_{2,k}(X) = ∑_{j=0}^k (S₂)_{k,j} X^j`. -/
def poly₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) : K[X] :=
  ∑ j ∈ range (k + 1), C (d.S₂ k j) * X ^ j

theorem poly₂_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    poly₂ d k = ∑ j ∈ range (k + 1), C (d.S₂ k j) * X ^ j := by
  rfl

@[simp] theorem coeff_poly₂_of_le {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    {k j : ℕ} (hjk : j ≤ k) :
    (poly₂ d k).coeff j = d.S₂ k j := by
  rw [poly₂_def, ← lcoeff_apply, map_sum, sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [lcoeff_apply, Ne.symm hmj]
  · intro hj
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hjk)) hj

@[simp] theorem coeff_poly₂_of_gt {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    {k j : ℕ} (hkj : k < j) :
    (poly₂ d k).coeff j = 0 := by
  rw [poly₂_def, ← lcoeff_apply, map_sum]
  refine sum_eq_zero fun m hm ↦ ?_
  rw [mem_range] at hm
  simp [lcoeff_apply, show j ≠ m by omega]

theorem coeff_poly₂_self {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₂ d k).coeff k = 1 := by
  rw [coeff_poly₂_of_le d le_rfl, d.hS₂.2 k]

@[simp] theorem degree_poly₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₂ d k).degree = k := by
  refine le_antisymm ?_ ?_
  · rw [poly₂_def]
    refine (degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [mem_range] at hm
    exact (degree_C_mul_X_pow_le m (d.S₂ k m)).trans (by exact_mod_cast (by omega : m ≤ k))
  · exact le_degree_of_ne_zero (by rw [coeff_poly₂_self]; exact one_ne_zero)

@[simp] theorem natDegree_poly₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₂ d k).natDegree = k :=
  natDegree_eq_of_degree_eq_some (degree_poly₂ d k)

theorem monic_poly₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (k : ℕ) :
    (poly₂ d k).Monic := by
  rw [Monic, leadingCoeff, natDegree_poly₂, coeff_poly₂_self]

end Biorthogonal

/-! ### 4. Semi-Infinite Derivation Matrix -/

section DerivMatrix

variable {K : Type*}

/-- Semi-infinite derivation matrix `D_{i,j} = i` if `i = j + 1` and `0` otherwise, modeling
`D χ(x) = χ'(x)`. -/
def derivInfMatrix [NatCast K] [Zero K] (i j : ℕ) : K :=
  if i = j + 1 then (i : K) else 0

@[simp] theorem derivInfMatrix_apply_succ [NatCast K] [Zero K] (j : ℕ) :
    (derivInfMatrix : ℕ → ℕ → K) (j + 1) j = ((j + 1 : ℕ) : K) := by
  simp [derivInfMatrix]

@[simp] theorem derivInfMatrix_apply_ne [NatCast K] [Zero K] {i j : ℕ} (h : i ≠ j + 1) :
    (derivInfMatrix : ℕ → ℕ → K) i j = 0 := by
  simp [derivInfMatrix, h]

end DerivMatrix

/-! ### 5. Quasi-Determinants, Second-Kind Functions, Spectral Matrices, and CD Kernels -/

section QuasidetSpectralCD

variable {K : Type*} [Field K]

/-- First block quasi-determinant `Θ₁(M) = M_{2,2} - M_{2,1} * M_{1,1}⁻¹ * M_{1,2}` of a `2 × 2`
block matrix `M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`. -/
def quasiDet₁ {p q : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (p ⊕ q) (p ⊕ q) K) : Matrix q q K :=
  schurComplement₁₁ (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inl Sum.inr)
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)

theorem quasiDet₁_def {p q : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (p ⊕ q) (p ⊕ q) K) :
    quasiDet₁ M =
      M.submatrix Sum.inr Sum.inr -
        M.submatrix Sum.inr Sum.inl * (M.submatrix Sum.inl Sum.inl)⁻¹ *
          M.submatrix Sum.inl Sum.inr := by
  rw [quasiDet₁, schurComplement₁₁_def]

/-- Second block quasi-determinant `Θ₂(M) = M_{1,1} - M_{1,2} * M_{2,2}⁻¹ * M_{2,1}` of a `2 × 2`
block matrix `M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`. -/
def quasiDet₂ {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix (p ⊕ q) (p ⊕ q) K) : Matrix p p K :=
  schurComplement₂₂ (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inl Sum.inr)
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)

theorem quasiDet₂_def {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix (p ⊕ q) (p ⊕ q) K) :
    quasiDet₂ M =
      M.submatrix Sum.inl Sum.inl -
        M.submatrix Sum.inl Sum.inr * (M.submatrix Sum.inr Sum.inr)⁻¹ *
          M.submatrix Sum.inr Sum.inl := by
  rw [quasiDet₂, schurComplement₂₂_def]

/-- Bordered scalar quasi-determinant `Θ_*` of an `(n + 1) × (n + 1)` matrix with respect to its
leading `n × n` block: `M n n - ∑_{i,j < n} M n i * (M^{[n]})⁻¹ i j * M j n`. -/
def quasiDetLast {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : K :=
  M (Fin.last n) (Fin.last n) -
    ∑ i : Fin n, ∑ j : Fin n,
      M (Fin.last n) i.castSucc *
        ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ i j) *
        M j.castSucc (Fin.last n)

theorem quasiDetLast_def {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    quasiDetLast M =
      M (Fin.last n) (Fin.last n) -
        ∑ i : Fin n, ∑ j : Fin n,
          M (Fin.last n) i.castSucc *
            ((M.submatrix Fin.castSucc Fin.castSucc)⁻¹ i j) *
            M j.castSucc (Fin.last n) := by
  rfl

/-- Formal Laurent coefficient of `z⁻¹ ^ (l + 1)` in the first second-kind function
`C_{1,n}(z) = ∑_{l=0}^∞ ⟨P_{1,n}(x), y^l⟩ z⁻¹ ^ (l + 1)`. -/
def secondKindSeries₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (n l : ℕ) : K :=
  B (poly₁ d n) (X ^ l)

@[simp] theorem secondKindSeries₁_apply {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (n l : ℕ) :
    secondKindSeries₁ d n l = B (poly₁ d n) (X ^ l) := by
  rfl

/-- Formal Laurent coefficient of `z⁻¹ ^ (l + 1)` in the second second-kind function
`C_{2,n}(z) = ∑_{l=0}^∞ ⟨x^l, P_{2,n}(y)⟩ z⁻¹ ^ (l + 1)`. -/
def secondKindSeries₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (n l : ℕ) : K :=
  B (X ^ l) (poly₂ d n)

@[simp] theorem secondKindSeries₂_apply {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (n l : ℕ) :
    secondKindSeries₂ d n l = B (X ^ l) (poly₂ d n) := by
  rfl

/-- Analytic first second-kind function `C_{1,n}(z) = ∫ (P_{1,n}(x) / (z - x)) ∂μ(x)` for a
complex-valued polynomial paired against a real Borel measure `μ`. -/
def secondKindComplex₁ (P : ℕ → ℂ[X]) (μ : Measure ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (P n).eval (x : ℂ) * (z - (x : ℂ))⁻¹ ∂μ

theorem secondKindComplex₁_def (P : ℕ → ℂ[X]) (μ : Measure ℝ) (n : ℕ) (z : ℂ) :
    secondKindComplex₁ P μ n z = ∫ x : ℝ, (P n).eval (x : ℂ) * (z - (x : ℂ))⁻¹ ∂μ := by
  rfl

/-- Analytic second second-kind function `C_{2,n}(z) = ∫ ((z - x)⁻¹ * P_{2,n}(x)) ∂μ(x)`. -/
def secondKindComplex₂ (P : ℕ → ℂ[X]) (μ : Measure ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (z - (x : ℂ))⁻¹ * (P n).eval (x : ℂ) ∂μ

theorem secondKindComplex₂_def (P : ℕ → ℂ[X]) (μ : Measure ℝ) (n : ℕ) (z : ℂ) :
    secondKindComplex₂ P μ n z = ∫ x : ℝ, (z - (x : ℂ))⁻¹ * (P n).eval (x : ℂ) ∂μ := by
  rfl

/-- First dressed spectral matrix `J₁ = S₁ * Λ * S₁⁻¹` modeling multiplication by `x` on `P₁`. -/
def spectralMatrix₁ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) : ℕ → ℕ → K :=
  Matrix.infMul (Matrix.infMul d.S₁ Matrix.infShift) (Matrix.infLowerInv d.S₁)

theorem spectralMatrix₁_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    spectralMatrix₁ d =
      Matrix.infMul (Matrix.infMul d.S₁ Matrix.infShift) (Matrix.infLowerInv d.S₁) := by
  rfl

/-- Second dressed spectral matrix `J₂ = S₂ * Λ * S₂⁻¹` modeling multiplication by `y` on `P₂`. -/
def spectralMatrix₂ {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) : ℕ → ℕ → K :=
  Matrix.infMul (Matrix.infMul d.S₂ Matrix.infShift) (Matrix.infLowerInv d.S₂)

theorem spectralMatrix₂_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) :
    spectralMatrix₂ d =
      Matrix.infMul (Matrix.infMul d.S₂ Matrix.infShift) (Matrix.infLowerInv d.S₂) := by
  rfl

/-- The `n`-th Christoffel–Darboux kernel `K_n(x, y) = ∑_{k=0}^n P_{2,k}(y) H_k⁻¹ P_{1,k}(x)`. -/
def cdKernel {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n : ℕ) (x y : K) : K :=
  ∑ k ∈ range (n + 1), (poly₂ d k).eval y * (d.H k)⁻¹ * (poly₁ d k).eval x

theorem cdKernel_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n : ℕ) (x y : K) :
    cdKernel d n x y =
      ∑ k ∈ range (n + 1), (poly₂ d k).eval y * (d.H k)⁻¹ * (poly₁ d k).eval x := by
  rfl

/-- The `n`-th Christoffel–Darboux kernel viewed as a polynomial in the first variable `x` for
fixed `y : K`: `x ↦ K_n(x, y)`. -/
def cdKernelX {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n : ℕ) (y : K) : K[X] :=
  ∑ k ∈ range (n + 1), C ((poly₂ d k).eval y * (d.H k)⁻¹) * poly₁ d k

theorem cdKernelX_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n : ℕ) (y : K) :
    cdKernelX d n y =
      ∑ k ∈ range (n + 1), C ((poly₂ d k).eval y * (d.H k)⁻¹) * poly₁ d k := by
  rfl

@[simp] theorem eval_cdKernelX {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (n : ℕ) (x y : K) :
    (cdKernelX d n y).eval x = cdKernel d n x y := by
  rw [cdKernelX, cdKernel, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp

/-- The `n`-th Christoffel–Darboux kernel viewed as a polynomial in the second variable `y` for
fixed `x : K`: `y ↦ K_n(x, y)`. -/
def cdKernelY {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n : ℕ) (x : K) : K[X] :=
  ∑ k ∈ range (n + 1), C ((d.H k)⁻¹ * (poly₁ d k).eval x) * poly₂ d k

theorem cdKernelY_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B) (n : ℕ) (x : K) :
    cdKernelY d n x =
      ∑ k ∈ range (n + 1), C ((d.H k)⁻¹ * (poly₁ d k).eval x) * poly₂ d k := by
  rfl

@[simp] theorem eval_cdKernelY {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (n : ℕ) (x y : K) :
    (cdKernelY d n x).eval y = cdKernel d n x y := by
  rw [cdKernelY, cdKernel, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C]
  ring

/-- Mixed Christoffel–Darboux kernel `K_n^{(mix)}(x, y) = ∑_{k=0}^n P_{2,k}(y) H_k⁻¹ C_{1,k}(x)`
given an evaluation family `C₁ : ℕ → K → K` of the first second-kind functions. -/
def mixedCdKernel {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (C₁ : ℕ → K → K) (n : ℕ) (x y : K) : K :=
  ∑ k ∈ range (n + 1), (poly₂ d k).eval y * (d.H k)⁻¹ * C₁ k x

theorem mixedCdKernel_def {B : K[X] →ₗ[K] K[X] →ₗ[K] K} (d : GaussBorelData B)
    (C₁ : ℕ → K → K) (n : ℕ) (x y : K) :
    mixedCdKernel d C₁ n x y =
      ∑ k ∈ range (n + 1), (poly₂ d k).eval y * (d.H k)⁻¹ * C₁ k x := by
  rfl

end QuasidetSpectralCD

end Papers.arxiv_1907_04280
