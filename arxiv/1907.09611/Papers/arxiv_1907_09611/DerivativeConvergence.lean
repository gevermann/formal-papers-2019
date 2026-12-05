module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.RegularConvergence
public import Papers.arxiv_1907_09611.Concentration

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Regular derivative convergence and quadratic Taylor representations

This module formalizes the multivariate calculus and regular derivative convergence results
supporting generalized Bernstein–von Mises theorems in Jeffrey W. Miller, *Asymptotic normality,
concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2), on canonical
Euclidean spaces `EuclideanSpace ℝ (Fin D)`, matrices `Matrix (Fin D) (Fin D) ℝ`, and coordinate
partial derivatives `TauCeti.coordinateDeriv`.

## Main declarations
* `coordGradient`, `coordHessian`, `matrixFrobeniusNorm`, `frobeniusNormHessian`,
  `frobeniusNormThree`: coordinate gradient, Hessian, and Euclidean–Frobenius norms.
* `tendstoUniformlyOn_of_equicontinuous_totallyBounded`,
  `tendstoUniformly_of_equicontinuous_totallyBounded`: equicontinuous uniform convergence.
* `equiLipschitzOn_iteratedFDeriv_of_contDiffOn`, `equiLipschitzOn_coordinateDeriv_of_contDiffOn`,
  `coordGradient_eq_zero_of_isMinOn_open`, `isBounded_of_basis_inner_bounded`: equi-Lipschitz
  lower derivatives, vanishing gradient at interior minima, and basis-projection boundedness.
* `pointwiseBounded_coordGradient_of_frobeniusNormHessian_bounded`,
  `pointwiseBounded_coordHessian_of_frobeniusNormThree_bounded`,
  `differentiableOn_and_tendstoUniformlyOn_coordGradient`: pointwise bounds and derivative sandwich.
* `equiLipschitzOn_and_uniformlyBounded_coord_of_contDiffOn_three`,
  `regular_convergence_coord_of_contDiffOn_three`: regular `C²` convergence theorem.
* `eventually_posDef_of_tendsto`, `quadratic_expansion_of_contDiffOn_three`: quadratic Taylor
  representation with uniform cubic remainder bounds around asymptotically stationary sequences.

## Source correspondence
* `lemma:equicontinuous-convergence` — `tendstoUniformlyOn_of_equicontinuous_totallyBounded`,
  `tendstoUniformly_of_equicontinuous_totallyBounded` (`arXiv:1907.09611v2`).
* `lemma:UBD` — `equiLipschitzOn_iteratedFDeriv_of_contDiffOn`,
  `equiLipschitzOn_coordinateDeriv_of_contDiffOn`, `equiLipschitzOn_of_coordGradient_bounded`,
  `equiLipschitzOn_coordGradient_of_frobeniusNormHessian_bounded`,
  `equiLipschitzOn_coordHessian_of_frobeniusNormThree_bounded`.
* `lemma:smooth-min` — `coordGradient_eq_zero_of_isMinOn_open`.
* `lemma:basis-bound` — `isBounded_of_basis_inner_bounded`.
* `lemma:derivative-bound` — `pointwiseBounded_coordGradient_of_frobeniusNormHessian_bounded`.
* `lemma:Hessian-bound` — `pointwiseBounded_coordHessian_of_frobeniusNormThree_bounded`.
* `lemma:derivative-sandwich` — `differentiableOn_and_tendstoUniformlyOn_coordGradient`.
* `theorem:regular-convergence` —
  `equiLipschitzOn_and_uniformlyBounded_coord_of_contDiffOn_three`,
  `regular_convergence_coord_of_contDiffOn_three`.
* `theorem:natural-sufficient` — `quadratic_expansion_of_contDiffOn_three`.

## Formalization Notes
None.
-/

public section
noncomputable section

open ContDiff Filter Metric Module Set
open scoped Topology Uniformity ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_1907_09611

/-! ### 1. Coordinate gradient, coordinate Hessian, and Frobenius tensor norms -/

section CoordinateAPI
variable {D : ℕ}

private lemma eq_sum_single (v : EuclideanSpace ℝ (Fin D)) :
    v = ∑ i : Fin D, v i • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin D) ℝ).sum_repr v).symm

private lemma diffAt_fderiv_of_contDiffAt {u : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (hu : ContDiffAt ℝ 2 u θ) :
    DifferentiableAt ℝ (fderiv ℝ u) θ :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma diffAt_fderiv_of_contDiffOn {E : Set (EuclideanSpace ℝ (Fin D))}
    {u : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)} {m : ℕ∞ω}
    (hE : IsOpen E) (hu : ContDiffOn ℝ m u E) (hm : (2 : ℕ∞ω) ≤ m) (hθ : θ ∈ E) :
    DifferentiableAt ℝ (fderiv ℝ u) θ :=
  diffAt_fderiv_of_contDiffAt ((hu.contDiffAt (hE.mem_nhds hθ)).of_le hm)

/-- Coordinate gradient vector `f'(θ) = (∂f/∂θ_i(θ))_{i=1}^D ∈ ℝ^D`. -/
def coordGradient (f : EuclideanSpace ℝ (Fin D) → ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i ↦ TauCeti.coordinateDeriv [i] f θ

theorem coordGradient_def (f : EuclideanSpace ℝ (Fin D) → ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    coordGradient f θ = WithLp.toLp 2 fun i ↦ TauCeti.coordinateDeriv [i] f θ := by rfl

@[simp, grind =] theorem coordGradient_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    coordGradient f θ i = TauCeti.coordinateDeriv [i] f θ := by rfl

/-- The inner product with `coordGradient f θ` agrees with `fderiv ℝ f θ` (in particular whenever
`DifferentiableAt ℝ f θ`). -/
theorem inner_coordGradient_eq_fderiv (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ v : EuclideanSpace ℝ (Fin D)) : ⟪coordGradient f θ, v⟫_ℝ = fderiv ℝ f θ v := by
  conv_rhs => rw [eq_sum_single v]
  rw [map_sum, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordGradient_apply, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil, RCLike.inner_apply, conj_trivial]

/-- Riesz-dual representation of `coordGradient f θ` as `(toDual ℝ _).symm (fderiv ℝ f θ)`. -/
theorem coordGradient_eq_toDual_symm_fderiv (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    coordGradient f θ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm (fderiv ℝ f θ) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).injective; ext v
  rw [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply]
  exact inner_coordGradient_eq_fderiv f θ v

/-- Euclidean norm of `coordGradient f θ` equals the operator norm of `fderiv ℝ f θ`. -/
theorem norm_coordGradient_eq_norm_fderiv (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : ‖coordGradient f θ‖ = ‖fderiv ℝ f θ‖ := by
  rw [coordGradient_eq_toDual_symm_fderiv, LinearIsometryEquiv.norm_map]

private lemma norm_coordGradient_sub_eq_norm_fderiv_sub
    (f g : EuclideanSpace ℝ (Fin D) → ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    ‖coordGradient f x - coordGradient g y‖ = ‖fderiv ℝ f x - fderiv ℝ g y‖ := by
  rw [coordGradient_eq_toDual_symm_fderiv, coordGradient_eq_toDual_symm_fderiv,
    ← map_sub, LinearIsometryEquiv.norm_map]

/-- `coordGradient f θ = 0` holds if and only if `fderiv ℝ f θ = 0`. -/
theorem coordGradient_eq_zero_iff (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : coordGradient f θ = 0 ↔ fderiv ℝ f θ = 0 := by
  rw [coordGradient_eq_toDual_symm_fderiv, LinearIsometryEquiv.map_eq_zero_iff]

/-- Coordinate Hessian matrix `f''(θ) = (∂²f/(∂θ_i ∂θ_j)(θ))_{i,j=1}^D ∈ ℝ^{D×D}`. -/
def coordHessian (f : EuclideanSpace ℝ (Fin D) → ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ

theorem coordHessian_def (f : EuclideanSpace ℝ (Fin D) → ℝ) (θ : EuclideanSpace ℝ (Fin D)) :
    coordHessian f θ = Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ := by rfl

@[simp, grind =] theorem coordHessian_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    coordHessian f θ i j = TauCeti.coordinateDeriv [i, j] f θ := by rfl

private lemma coordHessian_apply_eq_fderiv_two {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ (fderiv ℝ f) θ) (i j : Fin D) :
    coordHessian f θ i j =
      fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [coordHessian_apply, TauCeti.coordinateDeriv_cons]
  have hfun : TauCeti.coordinateDeriv [j] f =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ f := by
    ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
  rw [hfun, ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp θ
    hf.hasFDerivAt).fderiv]; rfl

/-- Symmetry of the coordinate Hessian matrix at a `C²` point. -/
theorem isSymm_coordHessian {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ 2 f θ) : (coordHessian f θ).IsSymm := by
  have hf_diff := (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hf2 := diffAt_fderiv_of_contDiffAt hf
  ext i j; rw [Matrix.transpose_apply, coordHessian_apply_eq_fderiv_two hf2,
    coordHessian_apply_eq_fderiv_two hf2]
  exact second_derivative_symmetric_of_eventually_of_real
    (hf_diff.mono fun _ hy ↦ hy.hasFDerivAt) hf2.hasFDerivAt _ _

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin D) (Fin D) ℝ)
    (v w : EuclideanSpace ℝ (Fin D)) :
    ⟪v, M.toEuclideanLin w⟫_ℝ = star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Bilinear-form bridge between `(coordHessian f θ).toEuclideanLin` and `fderiv ℝ (fderiv ℝ f) θ`
at a `C²` point. -/
theorem inner_toEuclideanLin_coordHessian {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f θ) (v w : EuclideanSpace ℝ (Fin D)) :
    ⟪v, (coordHessian f θ).toEuclideanLin w⟫_ℝ = fderiv ℝ (fderiv ℝ f) θ v w := by
  have hf2 := diffAt_fderiv_of_contDiffAt hf
  set B := fderiv ℝ (fderiv ℝ f) θ
  have hB1 : B v w = ∑ i : Fin D, v i * B (EuclideanSpace.single i 1) w := by
    conv_lhs => arg 1; rw [eq_sum_single v]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
  have hB2 : ∀ i : Fin D,
      B (EuclideanSpace.single i 1) w = ∑ j : Fin D, coordHessian f θ i j * w j := fun i ↦ by
    conv_lhs => rw [eq_sum_single w]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← coordHessian_apply_eq_fderiv_two hf2 i j, mul_comm]
  rw [hB1, inner_toEuclideanLin_eq_dotProduct]
  simp only [dotProduct, star_trivial, Pi.star_apply, Matrix.mulVec, hB2]

/-- Bilinear-form bridge between `(coordHessian f θ).toEuclideanLin` and `iteratedFDeriv`. -/
theorem inner_toEuclideanLin_coordHessian_eq_iteratedFDeriv {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f θ) (v w : EuclideanSpace ℝ (Fin D)) :
    ⟪v, (coordHessian f θ).toEuclideanLin w⟫_ℝ = iteratedFDeriv ℝ 2 f θ ![v, w] := by
  rw [inner_toEuclideanLin_coordHessian hf v w, iteratedFDeriv_two_apply]; rfl

/-- Positive definiteness of `coordHessian f θ` at a `C²` point is equivalent to strict positivity
of the second Fréchet quadratic form on nonzero vectors. -/
theorem posDef_coordHessian_iff {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ 2 f θ) :
    (coordHessian f θ).PosDef ↔
      ∀ v : EuclideanSpace ℝ (Fin D), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) θ v v :=
  posDef_coordinateDeriv_iff_fderiv_pos
    ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    (diffAt_fderiv_of_contDiffAt hf)

/-- Euclidean–Frobenius norm `(∑_{i,j} M_{ij}²)^{1/2}` of a `D × D` real matrix. -/
def matrixFrobeniusNorm (M : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  √(∑ i : Fin D, ∑ j : Fin D, (M i j) ^ 2)

theorem matrixFrobeniusNorm_def (M : Matrix (Fin D) (Fin D) ℝ) :
    matrixFrobeniusNorm M = √(∑ i : Fin D, ∑ j : Fin D, (M i j) ^ 2) := by rfl

@[simp, grind =] theorem matrixFrobeniusNorm_zero :
    matrixFrobeniusNorm (0 : Matrix (Fin D) (Fin D) ℝ) = 0 := by simp [matrixFrobeniusNorm]

/-- Nonnegativity of `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_nonneg (M : Matrix (Fin D) (Fin D) ℝ) :
    0 ≤ matrixFrobeniusNorm M := Real.sqrt_nonneg _

/-- Each matrix entry is bounded in absolute value by `matrixFrobeniusNorm`. -/
theorem abs_apply_le_matrixFrobeniusNorm (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    |M i j| ≤ matrixFrobeniusNorm M := by
  rw [← Real.sqrt_sq_eq_abs, matrixFrobeniusNorm]; refine Real.sqrt_le_sqrt ?_
  exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg (M i l)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Euclidean–Frobenius norm `(∑_{i,j} (∂²f/(∂θ_i ∂θ_j)(θ))²)^{1/2}` of the coordinate Hessian. -/
def frobeniusNormHessian (f : EuclideanSpace ℝ (Fin D) → ℝ) (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  √(∑ i : Fin D, ∑ j : Fin D, (TauCeti.coordinateDeriv [i, j] f θ) ^ 2)

theorem frobeniusNormHessian_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    frobeniusNormHessian f θ =
      √(∑ i : Fin D, ∑ j : Fin D, (TauCeti.coordinateDeriv [i, j] f θ) ^ 2) := by rfl

@[simp, grind =] theorem frobeniusNormHessian_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    frobeniusNormHessian f θ = matrixFrobeniusNorm (coordHessian f θ) := by rfl

private lemma norm_bilin_le_frobenius_single
    (B : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :
    ‖B‖ ≤ √(∑ i : Fin D, ∑ j : Fin D,
      (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) := by
  set S : ℝ := ∑ i : Fin D, ∑ j : Fin D,
    (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2
  refine ContinuousLinearMap.opNorm_le_bound B (Real.sqrt_nonneg S) fun v ↦
    ContinuousLinearMap.opNorm_le_bound (B v)
      (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)) fun w ↦ ?_
  have hB1 : B v w = ∑ i : Fin D, v i * B (EuclideanSpace.single i 1) w := by
    conv_lhs => arg 1; rw [eq_sum_single v]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
  have hB2 : ∀ i : Fin D, B (EuclideanSpace.single i 1) w =
      ∑ j : Fin D, w j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun i ↦ by
    conv_lhs => rw [eq_sum_single w]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  have hval : B v w = ∑ p : Fin D × Fin D,
      (v p.1 * w p.2) * B (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) := by
    rw [hB1, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB2 i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Real.norm_eq_abs, hval]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D × Fin D))
    (fun p ↦ v p.1 * w p.2)
    (fun p ↦ B (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1))
  have hvw_sq : (∑ p : Fin D × Fin D, (v p.1 * w p.2) ^ 2) = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hS_prod : (∑ p : Fin D × Fin D,
      (B (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)) ^ 2) = S :=
    Fintype.sum_prod_type _
  rw [hvw_sq, hS_prod] at hcs
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]; exact hcs.trans_eq (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring)

private lemma frobenius_single_le_norm_bilin
    (B : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :
    √(∑ i : Fin D, ∑ j : Fin D,
      (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) ≤ D * ‖B‖ := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg D) (norm_nonneg B), ?_⟩
  calc ∑ i : Fin D, ∑ j : Fin D,
        (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2
      ≤ ∑ _i : Fin D, ∑ _j : Fin D, ‖B‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs, ← Real.norm_eq_abs]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact ((B _).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (B.le_opNorm _)
            (norm_nonneg _)).trans_eq (by simp [PiLp.norm_single]))
    _ = (D * ‖B‖) ^ 2 := by simp [sq]; ring

private lemma norm_fderiv_two_sub_le_matrixFrobeniusNorm_coordHessian
    {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x y : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (hg : DifferentiableAt ℝ (fderiv ℝ g) y) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
      matrixFrobeniusNorm (coordHessian f x - coordHessian g y) := by
  refine (norm_bilin_le_frobenius_single _).trans_eq ?_
  simp only [matrixFrobeniusNorm_def, Matrix.sub_apply, sub_apply,
    coordHessian_apply_eq_fderiv_two hf, coordHessian_apply_eq_fderiv_two hg]

private lemma matrixFrobeniusNorm_coordHessian_sub_le_norm_fderiv_two
    {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x y : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (hg : DifferentiableAt ℝ (fderiv ℝ g) y) :
    matrixFrobeniusNorm (coordHessian f x - coordHessian g y) ≤
      D * ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y‖ := by
  refine le_trans ?_ (frobenius_single_le_norm_bilin (fderiv ℝ (fderiv ℝ f) x -
    fderiv ℝ (fderiv ℝ g) y))
  simp only [matrixFrobeniusNorm_def, Matrix.sub_apply, sub_apply,
    coordHessian_apply_eq_fderiv_two hf, coordHessian_apply_eq_fderiv_two hg, le_refl]

private lemma norm_fderiv_two_le_frobeniusNormHessian
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f θ) :
    ‖fderiv ℝ (fderiv ℝ f) θ‖ ≤ frobeniusNormHessian f θ := by
  have hle := norm_fderiv_two_sub_le_matrixFrobeniusNorm_coordHessian
    (diffAt_fderiv_of_contDiffAt hf)
    (by simp : DifferentiableAt ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin D) → ℝ)) θ)
  have hzero : coordHessian (0 : EuclideanSpace ℝ (Fin D) → ℝ) θ = 0 := by
    ext i j; simp [coordHessian, TauCeti.coordinateDeriv_cons]
  rw [frobeniusNormHessian_apply]; simpa [hzero] using hle

private lemma frobeniusNormHessian_le_norm_fderiv_two
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f θ) :
    frobeniusNormHessian f θ ≤ D * ‖fderiv ℝ (fderiv ℝ f) θ‖ := by
  have hle := matrixFrobeniusNorm_coordHessian_sub_le_norm_fderiv_two
    (diffAt_fderiv_of_contDiffAt hf)
    (by simp : DifferentiableAt ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin D) → ℝ)) θ)
  have hzero : coordHessian (0 : EuclideanSpace ℝ (Fin D) → ℝ) θ = 0 := by
    ext i j; simp [coordHessian, TauCeti.coordinateDeriv_cons]
  rw [frobeniusNormHessian_apply]; simpa [hzero] using hle

/-- Euclidean–Frobenius norm `‖f'''(θ)‖ = (∑_{i,j,k} (∂³f/(∂θ_i ∂θ_j ∂θ_k)(θ))²)^{1/2}`. -/
def frobeniusNormThree (f : EuclideanSpace ℝ (Fin D) → ℝ) (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, (TauCeti.coordinateDeriv [i, j, k] f θ) ^ 2)

theorem frobeniusNormThree_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    frobeniusNormThree f θ =
      √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, (TauCeti.coordinateDeriv [i, j, k] f θ) ^ 2) := by
  rfl

@[simp, grind =] theorem frobeniusNormThree_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    frobeniusNormThree f θ =
      √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, (TauCeti.coordinateDeriv [i, j, k] f θ) ^ 2) := by
  rfl

/-- Nonnegativity of `frobeniusNormThree`. -/
theorem frobeniusNormThree_nonneg (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : 0 ≤ frobeniusNormThree f θ := Real.sqrt_nonneg _

/-- Operator-to-Frobenius upper bound on the third Fréchet derivative at a `C³` point. -/
theorem norm_iteratedFDeriv_three_le_frobeniusNormThree
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 3 f θ) :
    ‖iteratedFDeriv ℝ 3 f θ‖ ≤ frobeniusNormThree f θ := by
  simpa [frobeniusNormThree_def, Real.norm_eq_abs, sq_abs] using
    ContDiff.norm_iteratedFDeriv_three_le_frobenius_coordinateDeriv hf

/-- Frobenius-to-operator upper bound on `frobeniusNormThree` at a `C³` point. -/
theorem frobeniusNormThree_le_norm_iteratedFDeriv_three
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 3 f θ) :
    frobeniusNormThree f θ ≤ √((D : ℝ) ^ 3) * ‖iteratedFDeriv ℝ 3 f θ‖ := by
  simpa [frobeniusNormThree_def, Real.norm_eq_abs, sq_abs] using
    ContDiff.frobenius_coordinateDeriv_le_norm_iteratedFDeriv_three hf

/-- Equivalence of uniform bounds on `frobeniusNormThree` and `‖iteratedFDeriv ℝ 3 ·‖` for `C³`
sequences on an open set `E ⊆ ℝ^D`. -/
theorem exists_frobeniusNormThree_le_iff_iteratedFDeriv
    {E : Set (EuclideanSpace ℝ (Fin D))} (hE : IsOpen E)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf : ∀ n, ContDiffOn ℝ 3 (f_n n) E) :
    (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C) ↔
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, ‖iteratedFDeriv ℝ 3 (f_n n) θ‖ ≤ C) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun n θ hθ ↦ (norm_iteratedFDeriv_three_le_frobeniusNormThree
      ((hf n).contDiffAt (hE.mem_nhds hθ))).trans (hC n θ hθ)⟩,
    fun ⟨C, hC⟩ ↦ ⟨√((D : ℝ) ^ 3) * max C 0, fun n θ hθ ↦
      (frobeniusNormThree_le_norm_iteratedFDeriv_three
        ((hf n).contDiffAt (hE.mem_nhds hθ))).trans
        (mul_le_mul_of_nonneg_left ((hC n θ hθ).trans (le_max_left C 0)) (Real.sqrt_nonneg _))⟩⟩

end CoordinateAPI

/-! ### 2. Supporting calculus and boundedness lemmas -/

section SupportingLemmas

/-- Equicontinuous pointwise-to-uniform convergence on a totally bounded set `S`. -/
theorem tendstoUniformlyOn_of_equicontinuous_totallyBounded {E F : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup F] {S : Set E} {h_n : ℕ → E → F} {g : E → F}
    (hS : TotallyBounded S)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ‖h_n n x - h_n n y‖ < ε)
    (hpt : ∀ x ∈ S, Tendsto (fun n ↦ h_n n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn h_n g atTop S :=
  Metric.tendstoUniformlyOn_of_equicontinuous_of_totallyBounded hS heq hpt

/-- Global equicontinuous pointwise-to-uniform convergence on a totally bounded metric space `E`. -/
theorem tendstoUniformly_of_equicontinuous_totallyBounded {E F : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup F] {h_n : ℕ → E → F} {g : E → F}
    (hE : TotallyBounded (Set.univ : Set E))
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x y : E, dist x y < δ → ‖h_n n x - h_n n y‖ < ε)
    (hpt : ∀ x : E, Tendsto (fun n ↦ h_n n x) atTop (𝓝 (g x))) :
    TendstoUniformly h_n g atTop :=
  Metric.tendstoUniformly_of_equicontinuous_of_totallyBounded hE heq hpt

/-- Uniform `k`-th Fréchet derivative bounds (`1 ≤ k`) on an open convex set `E ⊆ ℝ^D` imply
equi-Lipschitz `(k - 1)`-th Fréchet derivatives. -/
theorem equiLipschitzOn_iteratedFDeriv_of_contDiffOn {D k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin D))} {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hk : 1 ≤ k) (hf : ∀ n, ContDiffOn ℝ k (f_n n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, ‖iteratedFDeriv ℝ k (f_n n) θ‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      ‖iteratedFDeriv ℝ (k - 1) (f_n n) x - iteratedFDeriv ℝ (k - 1) (f_n n) y‖ ≤ L * ‖x - y‖ :=
  ContDiff.equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded hE_open hE_conv hk hf hbound

private lemma coordinateDeriv_list_eq_iteratedFDeriv {D m : ℕ} (l : List (Fin D))
    (hl : l.length = m) {g : EuclideanSpace ℝ (Fin D) → ℝ} {θ : EuclideanSpace ℝ (Fin D)}
    (hg : ContDiffAt ℝ (m : ℕ∞ω) g θ) :
    TauCeti.coordinateDeriv l g θ =
      iteratedFDeriv ℝ m g θ fun i ↦ EuclideanSpace.single (l.get (i.cast hl.symm)) 1 := by
  subst hl; exact ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt l hg

/-- Coordinate-tensor form of `equiLipschitzOn_iteratedFDeriv_of_contDiffOn` (`1 ≤ k`). -/
theorem equiLipschitzOn_coordinateDeriv_of_contDiffOn {D k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin D))} {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hk : 1 ≤ k) (hf : ∀ n, ContDiffOn ℝ k (f_n n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, ∀ α : Fin k → Fin D,
      |TauCeti.coordinateDeriv (List.ofFn α) (f_n n) θ| ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      √(∑ β : Fin (k - 1) → Fin D,
        (TauCeti.coordinateDeriv (List.ofFn β) (f_n n) x -
          TauCeti.coordinateDeriv (List.ofFn β) (f_n n) y) ^ 2) ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hbound
  have hk_bound : ∃ M : ℝ, ∀ n, ∀ θ ∈ E, ‖iteratedFDeriv ℝ k (f_n n) θ‖ ≤ M := by
    refine ⟨√((D : ℝ) ^ k) * max C 0, fun n θ hθ ↦ ?_⟩
    have hcd : ContDiffAt ℝ (k : ℕ∞ω) (f_n n) θ := (hf n).contDiffAt (hE_open.mem_nhds hθ)
    refine ((iteratedFDeriv ℝ k (f_n n) θ).norm_le_sqrt_sum_single).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    calc ∑ α : Fin k → Fin D,
          ‖iteratedFDeriv ℝ k (f_n n) θ fun m ↦ EuclideanSpace.single (α m) 1‖ ^ 2
        = ∑ α : Fin k → Fin D, (TauCeti.coordinateDeriv (List.ofFn α) (f_n n) θ) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs,
            coordinateDeriv_list_eq_iteratedFDeriv (List.ofFn α) List.length_ofFn hcd]; simp
      _ ≤ ∑ _α : Fin k → Fin D, (max C 0) ^ 2 := Finset.sum_le_sum fun α _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hC n θ hθ α).trans (le_max_left C 0)) 2
      _ = (√((D : ℝ) ^ k) * max C 0) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg D) k)]; simp
  obtain ⟨L, hL0, hLip⟩ :=
    equiLipschitzOn_iteratedFDeriv_of_contDiffOn hE_open hE_conv hk hf hk_bound
  refine ⟨√((D : ℝ) ^ (k - 1)) * L, mul_nonneg (Real.sqrt_nonneg _) hL0, fun n x hx y hy ↦ ?_⟩
  have hlt : ((k - 1 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.sub_le k 1
  have hcd_x := ((hf n).contDiffAt (hE_open.mem_nhds hx)).of_le hlt
  have hcd_y := ((hf n).contDiffAt (hE_open.mem_nhds hy)).of_le hlt
  have hsum_eq : (∑ β : Fin (k - 1) → Fin D,
      (TauCeti.coordinateDeriv (List.ofFn β) (f_n n) x -
        TauCeti.coordinateDeriv (List.ofFn β) (f_n n) y) ^ 2) =
      ∑ β : Fin (k - 1) → Fin D,
        ‖(iteratedFDeriv ℝ (k - 1) (f_n n) x - iteratedFDeriv ℝ (k - 1) (f_n n) y)
          fun m ↦ EuclideanSpace.single (β m) 1‖ ^ 2 := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sub_apply,
      coordinateDeriv_list_eq_iteratedFDeriv (List.ofFn β) List.length_ofFn hcd_x,
      coordinateDeriv_list_eq_iteratedFDeriv (List.ofFn β) List.length_ofFn hcd_y]; simp
  rw [hsum_eq]
  exact ((iteratedFDeriv ℝ (k - 1) (f_n n) x -
    iteratedFDeriv ℝ (k - 1) (f_n n) y).sqrt_sum_single_le_norm).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLip n x hx y hy) (Real.sqrt_nonneg _)

/-- `k = 1` specialization: uniformly bounded `coordGradient` implies equi-Lipschitz `f_n`. -/
theorem equiLipschitzOn_of_coordGradient_bounded {D : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin D))} {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hf : ∀ n, ContDiffOn ℝ 1 (f_n n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, ‖coordGradient (f_n n) θ‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E, |f_n n x - f_n n y| ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨L, hL0, hL⟩ := ContDiff.equiLipschitzOn_of_uniformlyBounded_fderiv hE_open hE_conv hf
    ⟨C, fun n θ hθ ↦ by rw [← norm_coordGradient_eq_norm_fderiv]; exact hC n θ hθ⟩
  exact ⟨L, hL0, fun n x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hL n x hx y hy⟩

/-- `k = 2` specialization: uniformly bounded `frobeniusNormHessian` implies equi-Lipschitz
`coordGradient (f_n n)`. -/
theorem equiLipschitzOn_coordGradient_of_frobeniusNormHessian_bounded {D : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin D))} {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hf : ∀ n, ContDiffOn ℝ 2 (f_n n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormHessian (f_n n) θ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      ‖coordGradient (f_n n) x - coordGradient (f_n n) y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨L, hL0, hL⟩ := ContDiff.equiLipschitzOn_fderiv_of_uniformlyBounded_fderiv_two hE_open
    hE_conv hf ⟨C, fun n θ hθ ↦ (norm_fderiv_two_le_frobeniusNormHessian
      ((hf n).contDiffAt (hE_open.mem_nhds hθ))).trans (hC n θ hθ)⟩
  exact ⟨L, hL0, fun n x hx y hy ↦ (norm_coordGradient_sub_eq_norm_fderiv_sub _ _ _ _).trans_le
    (hL n x hx y hy)⟩

/-- `k = 3` specialization: uniformly bounded `frobeniusNormThree` implies equi-Lipschitz
`coordHessian (f_n n)` in Frobenius norm. -/
theorem equiLipschitzOn_coordHessian_of_frobeniusNormThree_bounded {D : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin D))} {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hf : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      matrixFrobeniusNorm (coordHessian (f_n n) x - coordHessian (f_n n) y) ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := ContDiff.equiLipschitzOn_fderiv_two_of_uniformlyBounded_fderiv_three
    hE_open hE_conv hf ((exists_frobeniusNormThree_le_iff_iteratedFDeriv hE_open hf).mp hbound)
  refine ⟨D * L, mul_nonneg (Nat.cast_nonneg D) hL0, fun n x hx y hy ↦ ?_⟩
  exact (matrixFrobeniusNorm_coordHessian_sub_le_norm_fderiv_two
    (diffAt_fderiv_of_contDiffOn hE_open (hf n) (by norm_num) hx)
    (diffAt_fderiv_of_contDiffOn hE_open (hf n) (by norm_num) hy)).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hL n x hx y hy) (Nat.cast_nonneg D)

/-- First-order optimality on an open set `B ⊆ ℝ^D`: if `f` is differentiable on `B` and `x₀ ∈ B`
minimizes `f` on `B`, then `f` has Fréchet derivative `0` at `x₀` and `coordGradient f x₀ = 0`. -/
theorem coordGradient_eq_zero_of_isMinOn_open {D : ℕ} {B : Set (EuclideanSpace ℝ (Fin D))}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {x₀ : EuclideanSpace ℝ (Fin D)}
    (hB : IsOpen B) (hf : DifferentiableOn ℝ f B) (hx₀ : x₀ ∈ B) (hmin : ∀ x ∈ B, f x₀ ≤ f x) :
    HasFDerivAt f (0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) x₀ ∧
      coordGradient f x₀ = 0 ∧ fderiv ℝ f x₀ = 0 := by
  have hdiff : DifferentiableAt ℝ f x₀ := (hf x₀ hx₀).differentiableAt (hB.mem_nhds hx₀)
  have hloc : IsLocalMin f x₀ := Filter.eventually_of_mem (hB.mem_nhds hx₀) hmin
  have hfderiv : fderiv ℝ f x₀ = 0 := hloc.fderiv_eq_zero
  exact ⟨hfderiv ▸ hdiff.hasFDerivAt, (coordGradient_eq_zero_iff f x₀).mpr hfderiv, hfderiv⟩

/-- Finite-dimensional basis-projection boundedness: if `b : Basis ι ℝ V` is a finite basis of a
real inner product space `V` and `{⟪b i, x⟫_ℝ : x ∈ S}` is bounded for each `i`, then `S` is
bounded. -/
theorem isBounded_of_basis_inner_bounded {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Finite ι] (b : Basis ι ℝ V) {S : Set V}
    (hbdd : ∀ i, Bornology.IsBounded ((fun x ↦ ⟪b i, x⟫_ℝ) '' S)) : Bornology.IsBounded S := by
  refine InnerProductSpace.isBounded_of_forall_inner_bddAbove b fun i ↦ ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbdd i)
  refine ⟨R, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have hmem : ⟪b i, x⟫_ℝ ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using hmem

end SupportingLemmas

/-! ### 3. Pointwise derivative/Hessian boundedness, sandwich theorem, and regular convergence -/

section RegularConvergenceProof
variable {D : ℕ} {E : Set (EuclideanSpace ℝ (Fin D))}

/-- Pointwise boundedness of `coordGradient (f_n n)` on an open set `E ⊆ ℝ^D` under pointwise
bounded `f_n` and uniformly bounded `frobeniusNormHessian (f_n n)`. -/
theorem pointwiseBounded_coordGradient_of_frobeniusNormHessian_bounded
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hE : IsOpen E) (hf : ∀ n, ContDiffOn ℝ 2 (f_n n) E)
    (hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f_n n x|))
    (hf2 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, frobeniusNormHessian (f_n n) x ≤ C) :
    ∀ x ∈ E, BddAbove (Set.range fun n ↦ ‖coordGradient (f_n n) x‖) := by
  obtain ⟨C, hC⟩ := hf2
  have hb := ContDiff.pointwiseBounded_fderiv_of_uniformlyBounded_fderiv_two hE hf hf_bdd
    ⟨C, fun n x hx ↦ (norm_fderiv_two_le_frobeniusNormHessian
      ((hf n).contDiffAt (hE.mem_nhds hx))).trans (hC n x hx)⟩
  intro x hx; obtain ⟨B, hB⟩ := hb x hx; refine ⟨B, ?_⟩; rintro _ ⟨n, rfl⟩
  dsimp only; rw [norm_coordGradient_eq_norm_fderiv]; exact hB ⟨n, rfl⟩

/-- Pointwise boundedness of `frobeniusNormHessian (f_n n)` on an open set `E ⊆ ℝ^D` under
pointwise bounded `f_n` and uniformly bounded `frobeniusNormThree (f_n n)`. -/
theorem pointwiseBounded_coordHessian_of_frobeniusNormThree_bounded
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hE : IsOpen E) (hf : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    (hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f_n n x|))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, frobeniusNormThree (f_n n) x ≤ C) :
    ∀ x ∈ E, BddAbove (Set.range fun n ↦ frobeniusNormHessian (f_n n) x) := by
  have hb := ContDiff.pointwiseBounded_fderiv_two_of_uniformlyBounded_fderiv_three hE hf hf_bdd
    ((exists_frobeniusNormThree_le_iff_iteratedFDeriv hE hf).mp hf3)
  intro x hx; obtain ⟨B, hB⟩ := hb x hx; refine ⟨D * max B 0, ?_⟩; rintro _ ⟨n, rfl⟩
  exact (frobeniusNormHessian_le_norm_fderiv_two
    (((hf n).of_le (by norm_num)).contDiffAt (hE.mem_nhds hx))).trans
    (mul_le_mul_of_nonneg_left ((hB ⟨n, rfl⟩).trans (le_max_left B 0)) (Nat.cast_nonneg D))

/-- Coordinate-gradient sandwich lemma: on an open, convex, bounded set `E ⊆ ℝ^D`, if `f_n` is
`C²` on `E`, `f_n → f` pointwise on `E`, and `frobeniusNormHessian (f_n n)` is uniformly bounded on
`E`, then `f` is differentiable on `E`, `coordGradient f` is continuous on `E`, and
`coordGradient (f_n n) → coordGradient f` uniformly on `E`. -/
theorem differentiableOn_and_tendstoUniformlyOn_coordGradient
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 2 (f_n n) E)
    (hcvg : ∀ x ∈ E, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)))
    (hf2 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, frobeniusNormHessian (f_n n) x ≤ C) :
    DifferentiableOn ℝ f E ∧ ContinuousOn (coordGradient f) E ∧
      TendstoUniformlyOn (fun n ↦ coordGradient (f_n n)) (coordGradient f) atTop E ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (f_n n)) (fderiv ℝ f) atTop E := by
  obtain ⟨C, hC⟩ := hf2
  obtain ⟨hhas, hcont_fd, hunif_fd⟩ :=
    ContDiff.exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv hE_open hE_conv hE_bdd hf hcvg
      ⟨C, fun n x hx ↦ (norm_fderiv_two_le_frobeniusNormHessian
        ((hf n).contDiffAt (hE_open.mem_nhds hx))).trans (hC n x hx)⟩
  have hcont_grad : ContinuousOn (coordGradient f) E :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm.continuous.comp_continuousOn
      hcont_fd).congr fun x _ ↦ coordGradient_eq_toDual_symm_fderiv f x
  have hunif_grad :
      TendstoUniformlyOn (fun n ↦ coordGradient (f_n n)) (coordGradient f) atTop E := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_fd ε hε] with n hn x hx
    rw [dist_eq_norm, norm_coordGradient_sub_eq_norm_fderiv_sub, ← dist_eq_norm]; exact hn x hx
  exact ⟨fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt,
    hcont_grad, hunif_grad, hunif_fd⟩

/-- Regular convergence theorem (equi-Lipschitz and uniform boundedness part): on an open, convex,
bounded set `E ⊆ ℝ^D`, if `f_n` is `C³` and pointwise bounded on `E` and
`frobeniusNormThree (f_n n)` is uniformly bounded on `E`, then `f_n`, `coordGradient ∘ f_n`, and
`coordHessian ∘ f_n` are all equi-Lipschitz and uniformly bounded on `E`. -/
theorem equiLipschitzOn_and_uniformlyBounded_coord_of_contDiffOn_three
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    (hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f_n n x|))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, frobeniusNormThree (f_n n) x ≤ C) :
    (∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E, |f_n n x - f_n n y| ≤ L₀ * ‖x - y‖) ∧
      (∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
        ‖coordGradient (f_n n) x - coordGradient (f_n n) y‖ ≤ L₁ * ‖x - y‖) ∧
      (∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
        matrixFrobeniusNorm (coordHessian (f_n n) x - coordHessian (f_n n) y) ≤ L₂ * ‖x - y‖) ∧
      (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ n, ∀ x ∈ E, |f_n n x| ≤ M₀) ∧
      (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ n, ∀ x ∈ E, ‖coordGradient (f_n n) x‖ ≤ M₁) ∧
      (∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ n, ∀ x ∈ E, frobeniusNormHessian (f_n n) x ≤ M₂) := by
  obtain ⟨hLip₀, ⟨L₁, hL₁0, hLip₁⟩, ⟨L₂, hL₂0, hLip₂⟩, hBdd₀, ⟨M₁, hM₁0, hBdd₁⟩,
      ⟨M₂, hM₂0, hBdd₂⟩⟩ :=
    ContDiff.equiLipschitzOn_and_uniformlyBounded_of_contDiffOn_three hE_open hE_conv hE_bdd hf
      hf_bdd ((exists_frobeniusNormThree_le_iff_iteratedFDeriv hE_open hf).mp hf3)
  refine ⟨hLip₀, ⟨L₁, hL₁0, fun n x hx y hy ↦ ?_⟩,
    ⟨D * L₂, mul_nonneg (Nat.cast_nonneg D) hL₂0, fun n x hx y hy ↦ ?_⟩,
    hBdd₀, ⟨M₁, hM₁0, fun n x hx ↦ ?_⟩,
    ⟨D * M₂, mul_nonneg (Nat.cast_nonneg D) hM₂0, fun n x hx ↦ ?_⟩⟩
  · rw [norm_coordGradient_sub_eq_norm_fderiv_sub]; exact hLip₁ n x hx y hy
  · exact (matrixFrobeniusNorm_coordHessian_sub_le_norm_fderiv_two
      (diffAt_fderiv_of_contDiffOn hE_open (hf n) (by norm_num) hx)
      (diffAt_fderiv_of_contDiffOn hE_open (hf n) (by norm_num) hy)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLip₂ n x hx y hy) (Nat.cast_nonneg D)
  · rw [norm_coordGradient_eq_norm_fderiv]; exact hBdd₁ n x hx
  · exact (frobeniusNormHessian_le_norm_fderiv_two
      (((hf n).of_le (by norm_num)).contDiffAt (hE_open.mem_nhds hx))).trans
      (mul_le_mul_of_nonneg_left (hBdd₂ n x hx) (Nat.cast_nonneg D))

/-- Regular convergence theorem (uniform derivative convergence part): on an open, convex, bounded
set `E ⊆ ℝ^D`, if `f_n` is `C³` on `E`, `f_n → f` pointwise on `E`, and
`frobeniusNormThree (f_n n)` is uniformly bounded on `E`, then `f` is `C²` on `E` and `f_n → f`,
`coordGradient (f_n n) → coordGradient f`, and `coordHessian (f_n n) → coordHessian f` uniformly on
`E` (both in Frobenius/Euclidean norms and as Fréchet derivatives). -/
theorem regular_convergence_coord_of_contDiffOn_three
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    (hcvg : ∀ x ∈ E, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, frobeniusNormThree (f_n n) x ≤ C) :
    ContDiffOn ℝ 2 f E ∧ TendstoUniformlyOn f_n f atTop E ∧
      TendstoUniformlyOn (fun n ↦ coordGradient (f_n n)) (coordGradient f) atTop E ∧
      TendstoUniformlyOn (fun n ↦ coordHessian (f_n n)) (coordHessian f) atTop E ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ E,
        matrixFrobeniusNorm (coordHessian (f_n n) x - coordHessian f x) < ε) ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (f_n n)) (fderiv ℝ f) atTop E ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (fderiv ℝ (f_n n))) (fderiv ℝ (fderiv ℝ f)) atTop E := by
  obtain ⟨hf_c2, hunif₀, hunif₁, hunif₂⟩ := ContDiff.regular_convergence_of_contDiffOn_three
    hE_open hE_conv hE_bdd hf hcvg
    ((exists_frobeniusNormThree_le_iff_iteratedFDeriv hE_open hf).mp hf3)
  have hunif_grad :
      TendstoUniformlyOn (fun n ↦ coordGradient (f_n n)) (coordGradient f) atTop E := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif₁ ε hε] with n hn x hx
    rw [dist_eq_norm, norm_coordGradient_sub_eq_norm_fderiv_sub, ← dist_eq_norm]; exact hn x hx
  have hunif_frob : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ E,
      matrixFrobeniusNorm (coordHessian (f_n n) x - coordHessian f x) < ε := fun ε hε ↦ by
    have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif₂ (ε / ((D : ℝ) + 1))
      (div_pos hε hDpos)] with n hn x hx
    have hd : ‖fderiv ℝ (fderiv ℝ (f_n n)) x - fderiv ℝ (fderiv ℝ f) x‖ < ε / ((D : ℝ) + 1) := by
      simpa [dist_eq_norm, norm_sub_rev] using hn x hx
    calc matrixFrobeniusNorm (coordHessian (f_n n) x - coordHessian f x)
        ≤ D * ‖fderiv ℝ (fderiv ℝ (f_n n)) x - fderiv ℝ (fderiv ℝ f) x‖ :=
          matrixFrobeniusNorm_coordHessian_sub_le_norm_fderiv_two
            (diffAt_fderiv_of_contDiffOn hE_open (hf n) (by norm_num) hx)
            (diffAt_fderiv_of_contDiffOn hE_open hf_c2 le_rfl hx)
      _ ≤ D * (ε / ((D : ℝ) + 1)) := mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg D)
      _ < ((D : ℝ) + 1) * (ε / ((D : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one (D : ℝ)) (div_pos hε hDpos)
      _ = ε := mul_div_cancel₀ ε hDpos.ne'
  let toMat : (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) →
      Matrix (Fin D) (Fin D) ℝ :=
    fun B ↦ Matrix.of fun i j ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have huc : UniformContinuous toMat :=
    uniformContinuous_pi.mpr fun i ↦ uniformContinuous_pi.mpr fun j ↦
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)))).uniformContinuous
  have hunif_hess :
      TendstoUniformlyOn (fun n ↦ coordHessian (f_n n)) (coordHessian f) atTop E :=
    ((huc.comp_tendstoUniformlyOn hunif₂).congr
      (Eventually.of_forall fun n x hx ↦ Matrix.ext fun i j ↦
        (coordHessian_apply_eq_fderiv_two
          (diffAt_fderiv_of_contDiffOn hE_open (hf n) (by norm_num) hx) i j).symm)).congr_right
      fun x hx ↦ Matrix.ext fun i j ↦
        (coordHessian_apply_eq_fderiv_two
          (diffAt_fderiv_of_contDiffOn hE_open hf_c2 le_rfl hx) i j).symm
  exact ⟨hf_c2, hunif₀, hunif_grad, hunif_hess, hunif_frob, hunif₁, hunif₂⟩

end RegularConvergenceProof

/-! ### 4. Quadratic Taylor representation around asymptotically stationary sequences -/

section NaturalSufficient
variable {D : ℕ}

/-- Stability of positive definiteness along convergent sequences of eventually symmetric matrices:
if `A_n → A₀` in `Matrix (Fin D) (Fin D) ℝ`, `A₀.PosDef`, and `A_n n` is eventually symmetric, then
`A_n n` is eventually positive definite. -/
theorem eventually_posDef_of_tendsto {A_n : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {A₀ : Matrix (Fin D) (Fin D) ℝ} (hlim : Tendsto A_n atTop (𝓝 A₀)) (hA₀ : A₀.PosDef)
    (hsymm : ∀ᶠ n in atTop, (A_n n).IsSymm) : ∀ᶠ n in atTop, (A_n n).PosDef := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine hsymm.mono fun n hn ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr hn, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  set S : Set (EuclideanSpace ℝ (Fin D)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ), by simp [S, PiLp.norm_single]⟩
  have hq_cont : Continuous fun u : EuclideanSpace ℝ (Fin D) ↦ ⟪u, A₀.toEuclideanLin u⟫_ℝ :=
    continuous_id.inner A₀.toEuclideanLin.toContinuousLinearMap.continuous
  obtain ⟨u_min, hu_S, hu_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hq_cont.continuousOn
  have hu_ne : u_min.ofLp ≠ 0 := fun h0 ↦ by
    have h1 : ‖u_min‖ = 1 := by simpa [S] using hu_S
    simp [WithLp.ofLp_injective 2 h0] at h1
  set m : ℝ := ⟪u_min, A₀.toEuclideanLin u_min⟫_ℝ
  have hm_pos : 0 < m := by
    rw [show m = ⟪u_min, A₀.toEuclideanLin u_min⟫_ℝ from rfl, inner_toEuclideanLin_eq_dotProduct]
    exact hA₀.dotProduct_mulVec_pos hu_ne
  let toCLM : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hlim_clm : Tendsto (fun n ↦ toCLM (A_n n - A₀)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ A_n n - A₀) atTop (𝓝 0) := by simpa using hlim.sub_const A₀
    simpa only [Function.comp_def, map_zero] using
      (toCLM.continuous_of_finiteDimensional.tendsto 0).comp hsub
  filter_upwards [hsymm, Metric.tendsto_nhds.mp hlim_clm (m / 2) (half_pos hm_pos)]
    with n hn_symm hn_op
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hn_symm, fun x hx ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  set u : EuclideanSpace ℝ (Fin D) := ‖v‖⁻¹ • v
  have hu1 : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hu_ge : m ≤ ⟪u, A₀.toEuclideanLin u⟫_ℝ := hu_min (by simpa [S] using hu1)
  have herr : |⟪u, (A_n n - A₀).toEuclideanLin u⟫_ℝ| ≤ m / 2 := by
    have hop : ‖toCLM (A_n n - A₀)‖ < m / 2 := by simpa [dist_zero_right] using hn_op
    calc |⟪u, (A_n n - A₀).toEuclideanLin u⟫_ℝ|
        = |⟪u, toCLM (A_n n - A₀) u⟫_ℝ| := rfl
      _ ≤ ‖u‖ * ‖toCLM (A_n n - A₀) u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖toCLM (A_n n - A₀)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((toCLM (A_n n - A₀)).le_opNorm u) (norm_nonneg u)
      _ = ‖toCLM (A_n n - A₀)‖ := by rw [hu1]; ring
      _ ≤ m / 2 := hop.le
  have hsplit : ⟪u, (A_n n).toEuclideanLin u⟫_ℝ =
      ⟪u, A₀.toEuclideanLin u⟫_ℝ + ⟪u, (A_n n - A₀).toEuclideanLin u⟫_ℝ := by
    rw [← inner_add_right, ← LinearMap.add_apply, ← map_add, add_sub_cancel]
  have hu_An : m / 2 ≤ ⟪u, (A_n n).toEuclideanLin u⟫_ℝ := by linarith [(abs_le.mp herr).1]
  have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  have hquad : star x ⬝ᵥ (A_n n *ᵥ x) = ‖v‖ ^ 2 * ⟪u, (A_n n).toEuclideanLin u⟫_ℝ := by
    conv_lhs => rw [← inner_toEuclideanLin_eq_dotProduct (A_n n) v v, hv_eq, LinearMap.map_smul,
      inner_smul_left, inner_smul_right, conj_trivial]
    ring
  rw [hquad]; nlinarith [sq_pos_of_pos hv_pos]

/-- Sufficient `C³` conditions for the quadratic Taylor representation around asymptotically
stationary points (`theorem:natural-sufficient`). -/
theorem quadratic_expansion_of_contDiffOn_three {E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf : ∀ n, ContDiffOn ℝ 3 (f_n n) E)
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n_lim : Tendsto θ_n atTop (𝓝 θ₀))
    (hθ_n_grad : ∀ᶠ n in atTop, θ_n n ∈ E ∧ coordGradient (f_n n) (θ_n n) = 0)
    {H₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH₀_lim : Tendsto (fun n ↦ coordHessian (f_n n) θ₀) atTop (𝓝 H₀)) (hH₀_pos : H₀.PosDef)
    (hf3 : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (f_n n) θ ≤ C) :
    let H_n : ℕ → Matrix (Fin D) (Fin D) ℝ := fun n ↦ coordHessian (f_n n) (θ_n n)
    let r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun n x ↦ f_n n (θ_n n + x) - f_n n (θ_n n) - (1 / 2 : ℝ) * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ
    (∀ᶠ n in atTop, (H_n n).IsSymm) ∧ (∀ᶠ n in atTop, (H_n n).PosDef) ∧
      Tendsto H_n atTop (𝓝 H₀) ∧
      (∀ n θ, f_n n θ = f_n n (θ_n n) +
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n)) ∧
      (∃ ε₀ > 0, ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀,
        |r_n n x| ≤ c₀ * ‖x‖ ^ 3) := by
  intro H_n r_n
  have hsymm : ∀ᶠ n in atTop, (H_n n).IsSymm := hθ_n_grad.mono fun n hn ↦
    isSymm_coordHessian (((hf n).contDiffAt (hE_open.mem_nhds hn.1)).of_le (by norm_num))
  obtain ⟨L, hL0, hLip⟩ :=
    equiLipschitzOn_coordHessian_of_frobeniusNormThree_bounded hE_open hE_conv hf hf3
  have hHn_lim : Tendsto H_n atTop (𝓝 H₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ Metric.tendsto_nhds.mpr
      fun ε hε ↦ ?_
    have h0_ij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hH₀_lim i) j
    have hθ_close : ∀ᶠ n in atTop, ‖θ_n n - θ₀‖ < ε / (2 * (L + 1)) := by
      filter_upwards [Metric.tendsto_nhds.mp hθ_n_lim (ε / (2 * (L + 1))) (by positivity)]
        with n hn; simpa [dist_eq_norm] using hn
    filter_upwards [hθ_n_grad, hθ_close, Metric.tendsto_nhds.mp h0_ij (ε / 2) (half_pos hε)]
      with n hn_E hn_dist hn_0
    rw [Real.dist_eq] at hn_0 ⊢
    have hstep : |H_n n i j - coordHessian (f_n n) θ₀ i j| < ε / 2 :=
      calc |H_n n i j - coordHessian (f_n n) θ₀ i j|
          = |(coordHessian (f_n n) (θ_n n) - coordHessian (f_n n) θ₀) i j| := rfl
        _ ≤ matrixFrobeniusNorm (coordHessian (f_n n) (θ_n n) - coordHessian (f_n n) θ₀) :=
            abs_apply_le_matrixFrobeniusNorm _ i j
        _ ≤ L * ‖θ_n n - θ₀‖ := hLip n (θ_n n) hn_E.1 θ₀ hθ₀
        _ ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hn_dist.le hL0
        _ < (L + 1) * (ε / (2 * (L + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one L) (by positivity)
        _ = ε / 2 := by field_simp [show L + 1 ≠ 0 by linarith]
    linarith [abs_sub_le (H_n n i j) (coordHessian (f_n n) θ₀ i j) (H₀ i j)]
  have hHn_pos := eventually_posDef_of_tendsto hHn_lim hH₀_pos hsymm
  have hrep : ∀ n θ, f_n n θ = f_n n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n) :=
    fun n θ ↦ by dsimp [r_n]; rw [add_sub_cancel]; ring
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hE_open θ₀ hθ₀
  obtain ⟨L₂, hL₂0, hLip₂⟩ := ContDiff.equiLipschitzOn_fderiv_two_of_uniformlyBounded_fderiv_three
    hE_open hE_conv hf ((exists_frobeniusNormThree_le_iff_iteratedFDeriv hE_open hf).mp hf3)
  refine ⟨hsymm, hHn_pos, hHn_lim, hrep, R / 2, half_pos hR_pos, (L₂ + 1) / 2, by linarith, ?_⟩
  filter_upwards [hθ_n_grad, hθ_n_lim.eventually (Metric.ball_mem_nhds θ₀ (half_pos hR_pos))]
    with n ⟨hn_memE, hn_grad⟩ hn_ball x hx_ball
  have hx_norm : ‖x‖ < R / 2 := by simpa [Metric.mem_ball] using hx_ball
  have hθ_norm : ‖θ_n n - θ₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hn_ball
  have hθ_in_R : θ_n n ∈ Metric.ball θ₀ R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hθx_in_R : θ_n n + x ∈ Metric.ball θ₀ R := by
    rw [Metric.mem_ball, dist_eq_norm, show θ_n n + x - θ₀ = (θ_n n - θ₀) + x by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hseg : segment ℝ (θ_n n) (θ_n n + x) ⊆ E :=
    ((convex_ball θ₀ R).segment_subset hθ_in_R hθx_in_R).trans hR_sub
  have hcd2 : ContDiffAt ℝ 2 (f_n n) (θ_n n) :=
    ((hf n).contDiffAt (hE_open.mem_nhds hn_memE)).of_le (by norm_num)
  have hr_eq_taylor : r_n n x = taylorRemainder2 (f_n n) (θ_n n) x := by
    dsimp [r_n]
    rw [taylorRemainder2_apply, (coordGradient_eq_zero_iff (f_n n) (θ_n n)).mp hn_grad, zero_apply,
      sub_zero, smul_eq_mul, inner_toEuclideanLin_coordHessian hcd2 x x]
  rw [hr_eq_taylor, ← Real.norm_eq_abs]
  refine (ContDiff.norm_taylorRemainder2_le_of_contDiffOn hE_open ((hf n).of_le (by norm_num))
    hseg (M := (L₂ + 1) * ‖x‖) fun t ht ↦ ?_).trans_eq (by ring)
  have hxt_R : θ_n n + t • x ∈ Metric.ball θ₀ R :=
    (convex_ball θ₀ R).segment_subset hθ_in_R hθx_in_R
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
  calc ‖fderiv ℝ (fderiv ℝ (f_n n)) (θ_n n + t • x) - fderiv ℝ (fderiv ℝ (f_n n)) (θ_n n)‖
      ≤ L₂ * ‖(θ_n n + t • x) - θ_n n‖ := hLip₂ n _ (hR_sub hxt_R) _ hn_memE
    _ = L₂ * (t * ‖x‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ L₂ * ‖x‖ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg x) ht.2) hL₂0
    _ ≤ (L₂ + 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)

end NaturalSufficient

end Papers.arxiv_1907_09611
