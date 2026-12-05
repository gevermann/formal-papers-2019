module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Cheng Chen, Yujun Li, Guangzeng
   Xie, Zhihua Zhang, "A Stochastic Proximal Point Algorithm for Saddle-Point Problems",
   arXiv:1909.06946 (v1), https://arxiv.org/abs/1909.06946v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1909_06946.Convergence

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Point-SAGA for Saddle-Point Problems: Variable Scaling and Non-Smooth Convergence

Formalizes Section 5 of Luo, Chen, Li, Xie, and Zhang (`arXiv:1909.06946v1`) and Appendix F:

1. **Section 5.1 — Scaling Variables**: When component functions
   `f_i(x, y)` are `μ_x`-strongly convex in `x` and `μ_y`-strongly concave in `y` (`μ_x, μ_y > 0`),
   rescaling variables `\tilde{x} = μ_x^{1/2} x`, `\tilde{y} = μ_y^{1/2} y` produces
   `\tilde{f}_i(\tilde{x}, \tilde{y}) = f_i(μ_x^{-1/2} \tilde{x}, μ_y^{-1/2} \tilde{y})`,
   which is `1`-strongly convex and `1`-strongly concave (`scaledComp_strongConvexOn`,
   `scaledComp_strongConcaveOn`) with `1`-strongly monotone gradient operator
   (`scaledComp_gradOp_stronglyMonotone`), preserves global saddle points
   (`isSaddlePointOn_scaledComp_iff`), and yields weighted squared-distance contraction
   `E[μ_x ‖x^k - x^*‖^2 + μ_y ‖y^k - y^*‖^2] ≤ \tilde{α}^k (\tilde{c} \tilde{L}^2 + 1)
   (μ_x ‖x^0 - x^*‖^2 + μ_y ‖y^0 - y^*‖^2)` (`thm_scaled_variables_convergence`) and iteration
   complexity `O((n + \tilde{L}\sqrt{n}) \log(1/\varepsilon))`
   (`psaga_scaled_iteration_complexity`).
2. **Section 5.2 and Appendix F — Non-Smooth Case**: Replacing gradients
   with subgradients (`psagaSubgradStep`, `psagaSubgradState`), establishing the finite-sum
   Moreau–Rockafellar subdifferential decomposition `∑_{i=1}^n g_i^* = 0` at a global saddle point
   (`exists_saddleSubdiff_sum_eq_zero_of_isSaddlePointOn`), proving the `O(1/K)` sublinear ergodic
   convergence rate `E[‖\bar{z}^K - z^*‖^2] ≤ (1/K)(2\sqrt{n} B R / μ + R^2)` with step size
   `γ = R / (B\sqrt{n})` (`thm_nonsmooth`), and exhibiting a concrete 1D non-smooth witness
   (`exists_nontrivial_nonsmooth_psaga_witness`).

## Main declarations

- `Papers.arxiv_1909_06946.scaledComp`, `Papers.arxiv_1909_06946.scaledGradFst`,
  `Papers.arxiv_1909_06946.scaledGradSnd`,
  `Papers.arxiv_1909_06946.scaledComp_strongConvexOn`,
  `Papers.arxiv_1909_06946.scaledComp_strongConcaveOn`,
  `Papers.arxiv_1909_06946.scaledComp_hasGradientAt_fst`,
  `Papers.arxiv_1909_06946.scaledComp_hasGradientAt_snd`,
  `Papers.arxiv_1909_06946.scaledComp_gradOp_stronglyMonotone`,
  `Papers.arxiv_1909_06946.isSaddlePointOn_scaledComp_iff`,
  `Papers.arxiv_1909_06946.weighted_norm_sq_eq`,
  `Papers.arxiv_1909_06946.thm_scaled_variables_convergence`,
  `Papers.arxiv_1909_06946.psaga_scaled_iteration_complexity`.
- `Papers.arxiv_1909_06946.psagaSubgradStep`,
  `Papers.arxiv_1909_06946.psagaSubgradStep_mem_saddleSubdiff`,
  `Papers.arxiv_1909_06946.psagaSubgradState`,
  `Papers.arxiv_1909_06946.psagaSubgradState_table_mem_saddleSubdiff`,
  `Papers.arxiv_1909_06946.psagaSubgradAvg`,
  `Papers.arxiv_1909_06946.exists_saddleSubdiff_sum_eq_zero_of_isSaddlePointOn`,
  `Papers.arxiv_1909_06946.thm_nonsmooth`,
  `Papers.arxiv_1909_06946.exists_nontrivial_nonsmooth_psaga_witness`.

## Source correspondence

Corresponds to `psaga.tex` (Section ,
lines 433–489, Assumption , Theorem ) and
`appendix.tex` (Appendix F, lines 364–419,
`\eqref{ieq:nonsmoothT}`, `\eqref{ieq:nonsmoothx}`).

## Formalization Notes

None in Section 5; see `Convergence.lean` and `README.md#formalization-notes` for the Section 3
gradient-table update
erratum (`psaga.tex:267-268`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_1909_06946

/-! ### Section 5.1: Scaling Variables -/

section ScalingVariables

/-- Rescaled component function `\tilde{f}_i(\tilde{x}, \tilde{y}) =
f_i(\mu_x^{-1/2} \tilde{x}, \mu_y^{-1/2} \tilde{y})` from Section 5.1. -/
@[expose] def scaledComp {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (f : Fin n → H₁ → H₂ → ℝ) (i : Fin n) (xTilde : H₁) (yTilde : H₂) : ℝ :=
  f i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde)

/-- Definitional unfolding of `scaledComp`. -/
theorem scaledComp_def {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (f : Fin n → H₁ → H₂ → ℝ) (i : Fin n) (xTilde : H₁) (yTilde : H₂) :
    scaledComp μx μy f i xTilde yTilde =
      f i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := rfl

/-- Evaluation rule for `scaledComp`. -/
@[simp, grind =]
theorem scaledComp_apply {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (f : Fin n → H₁ → H₂ → ℝ) (i : Fin n) (xTilde : H₁) (yTilde : H₂) :
    scaledComp μx μy f i xTilde yTilde =
      f i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := rfl

/-- Rescaled primal partial gradient `\partial_{\tilde{x}} \tilde{f}_i(\tilde{x}, \tilde{y}) =
\mu_x^{-1/2} \partial_x f_i(\mu_x^{-1/2} \tilde{x}, \mu_y^{-1/2} \tilde{y})`. -/
@[expose] def scaledGradFst {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (gx : Fin n → H₁ → H₂ → H₁) (i : Fin n) (xTilde : H₁) (yTilde : H₂) : H₁ :=
  (Real.sqrt μx)⁻¹ • gx i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde)

/-- Definitional unfolding of `scaledGradFst`. -/
theorem scaledGradFst_def {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (gx : Fin n → H₁ → H₂ → H₁) (i : Fin n) (xTilde : H₁) (yTilde : H₂) :
    scaledGradFst μx μy gx i xTilde yTilde =
      (Real.sqrt μx)⁻¹ • gx i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := rfl

/-- Evaluation rule for `scaledGradFst`. -/
@[simp, grind =]
theorem scaledGradFst_apply {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (gx : Fin n → H₁ → H₂ → H₁) (i : Fin n) (xTilde : H₁) (yTilde : H₂) :
    scaledGradFst μx μy gx i xTilde yTilde =
      (Real.sqrt μx)⁻¹ • gx i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := rfl

/-- Rescaled dual partial gradient `\partial_{\tilde{y}} \tilde{f}_i(\tilde{x}, \tilde{y}) =
\mu_y^{-1/2} \partial_y f_i(\mu_x^{-1/2} \tilde{x}, \mu_y^{-1/2} \tilde{y})`. -/
@[expose] def scaledGradSnd {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (gy : Fin n → H₁ → H₂ → H₂) (i : Fin n) (xTilde : H₁) (yTilde : H₂) : H₂ :=
  (Real.sqrt μy)⁻¹ • gy i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde)

/-- Definitional unfolding of `scaledGradSnd`. -/
theorem scaledGradSnd_def {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (gy : Fin n → H₁ → H₂ → H₂) (i : Fin n) (xTilde : H₁) (yTilde : H₂) :
    scaledGradSnd μx μy gy i xTilde yTilde =
      (Real.sqrt μy)⁻¹ • gy i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := rfl

/-- Evaluation rule for `scaledGradSnd`. -/
@[simp, grind =]
theorem scaledGradSnd_apply {H₁ H₂ : Type*} [MulAction ℝ H₁] [MulAction ℝ H₂] {n : ℕ}
    (μx μy : ℝ) (gy : Fin n → H₁ → H₂ → H₂) (i : Fin n) (xTilde : H₁) (yTilde : H₂) :
    scaledGradSnd μx μy gy i xTilde yTilde =
      (Real.sqrt μy)⁻¹ • gy i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := rfl

/-- If `f_i(·, y)` is `μ_x`-strongly convex with `0 < μ_x` and `0 < μ_y`, then
`\tilde{f}_i(·, \tilde{y})` is `1`-strongly convex. -/
theorem scaledComp_strongConvexOn {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MulAction ℝ H₂]
    {n : ℕ} {μx μy : ℝ} (hμx : 0 < μx) (_hμy : 0 < μy)
    {f : Fin n → H₁ → H₂ → ℝ} (i : Fin n) (yTilde : H₂)
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μx (fun x ↦ f i x y)) :
    StrongConvexOn Set.univ 1 (fun xTilde ↦ scaledComp μx μy f i xTilde yTilde) := by
  set sx : ℝ := Real.sqrt μx
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr hμx
  have hsx_sq : sx ^ 2 = μx := Real.sq_sqrt hμx.le
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [scaledComp_apply, smul_eq_mul]
  let y : H₂ := (Real.sqrt μy)⁻¹ • yTilde
  change f i (sx⁻¹ • (a • x₁ + b • x₂)) y ≤
    a * f i (sx⁻¹ • x₁) y + b * f i (sx⁻¹ • x₂) y - a * b * (1 / 2 * ‖x₁ - x₂‖ ^ 2)
  have hcomb : sx⁻¹ • (a • x₁ + b • x₂) = a • (sx⁻¹ • x₁) + b • (sx⁻¹ • x₂) := by
    rw [smul_add, smul_comm sx⁻¹ a x₁, smul_comm sx⁻¹ b x₂]
  have hcv := (hconv y).2 (mem_univ (sx⁻¹ • x₁)) (mem_univ (sx⁻¹ • x₂)) ha hb hab
  simp only [smul_eq_mul] at hcv
  have hnorm : ‖sx⁻¹ • x₁ - sx⁻¹ • x₂‖ = sx⁻¹ * ‖x₁ - x₂‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsx_pos.le)]
  have hcoeff : μx / 2 * ‖sx⁻¹ • x₁ - sx⁻¹ • x₂‖ ^ 2 = 1 / 2 * ‖x₁ - x₂‖ ^ 2 := by
    rw [hnorm, mul_pow, ← hsx_sq]
    field_simp [hsx_pos.ne']
  rw [hcomb]
  rw [hcoeff] at hcv
  exact hcv

/-- If `f_i(x, ·)` is `μ_y`-strongly concave with `0 < μ_x` and `0 < μ_y`, then
`\tilde{f}_i(\tilde{x}, ·)` is `1`-strongly concave. -/
theorem scaledComp_strongConcaveOn {H₁ H₂ : Type*}
    [MulAction ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {n : ℕ} {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {f : Fin n → H₁ → H₂ → ℝ} (i : Fin n) (xTilde : H₁)
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μy (fun y ↦ f i x y)) :
    StrongConcaveOn Set.univ 1 (fun yTilde ↦ scaledComp μx μy f i xTilde yTilde) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
  have hneg : ∀ x : H₁, StrongConvexOn Set.univ μy (fun y ↦ -f i x y) :=
    fun x ↦ (hconc x).neg
  have h := scaledComp_strongConvexOn (f := fun j y x ↦ -f j x y) hμy hμx i xTilde hneg
  convert h using 1
  ext yTilde
  simp [scaledComp_apply]

/-- Chain rule for the primal partial gradient of `scaledComp`. -/
theorem scaledComp_hasGradientAt_fst {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [MulAction ℝ H₂]
    {n : ℕ} {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁}
    (μx μy : ℝ) (i : Fin n) (xTilde : H₁) (yTilde : H₂)
    (hgx : HasGradientAt (fun x' ↦ f i x' ((Real.sqrt μy)⁻¹ • yTilde))
      (gx i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde))
      ((Real.sqrt μx)⁻¹ • xTilde)) :
    HasGradientAt (fun x' ↦ scaledComp μx μy f i x' yTilde)
      (scaledGradFst μx μy gx i xTilde yTilde) xTilde := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL] at hgx ⊢
  have hlin : HasFDerivAt (fun x' : H₁ ↦ (Real.sqrt μx)⁻¹ • x')
      ((Real.sqrt μx)⁻¹ • ContinuousLinearMap.id ℝ H₁) xTilde :=
    (hasFDerivAt_id xTilde).const_smul (Real.sqrt μx)⁻¹
  have hcomp := hgx.comp xTilde hlin
  refine hcomp.congr_fderiv ?_
  ext v
  simp [scaledGradFst_apply]

/-- Chain rule for the dual partial gradient of `scaledComp`. -/
theorem scaledComp_hasGradientAt_snd {H₁ H₂ : Type*}
    [MulAction ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n : ℕ} {f : Fin n → H₁ → H₂ → ℝ} {gy : Fin n → H₁ → H₂ → H₂}
    (μx μy : ℝ) (i : Fin n) (xTilde : H₁) (yTilde : H₂)
    (hgy : HasGradientAt (fun y' ↦ f i ((Real.sqrt μx)⁻¹ • xTilde) y')
      (gy i ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde))
      ((Real.sqrt μy)⁻¹ • yTilde)) :
    HasGradientAt (fun y' ↦ scaledComp μx μy f i xTilde y')
      (scaledGradSnd μx μy gy i xTilde yTilde) yTilde := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL] at hgy ⊢
  have hlin : HasFDerivAt (fun y' : H₂ ↦ (Real.sqrt μy)⁻¹ • y')
      ((Real.sqrt μy)⁻¹ • ContinuousLinearMap.id ℝ H₂) yTilde :=
    (hasFDerivAt_id yTilde).const_smul (Real.sqrt μy)⁻¹
  have hcomp := hgy.comp yTilde hlin
  refine hcomp.congr_fderiv ?_
  ext v
  simp [scaledGradSnd_apply]

/-- The rescaled saddle gradient operator `\tilde{g}_i` is `1`-strongly monotone under
Assumption `\ref{ams:strongly2}` (`0 < μ_x`, `0 < μ_y`). -/
theorem scaledComp_gradOp_stronglyMonotone {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n : ℕ} {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    (i : Fin n)
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μx (fun x ↦ f i x y))
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μy (fun y ↦ f i x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f i x' y) (gx i x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f i x y') (gy i x y) y) :
    IsStronglyMonotoneOperator 1
      (Optimization.saddleGradOp (scaledGradFst μx μy gx i) (scaledGradSnd μx μy gy i)) :=
  saddleGradOp_isStronglyMonotoneOperator
    (fun yTilde ↦ scaledComp_strongConvexOn hμx hμy i yTilde hconv)
    (fun xTilde ↦ scaledComp_strongConcaveOn hμx hμy i xTilde hconc)
    (fun xTilde yTilde ↦ scaledComp_hasGradientAt_fst μx μy i xTilde yTilde (hgx _ _))
    (fun xTilde yTilde ↦ scaledComp_hasGradientAt_snd μx μy i xTilde yTilde (hgy _ _))

/-- Equivalence of global saddle points under variable rescaling (`0 < μ_x`, `0 < μ_y`):
`(x^*, y^*)` is a global saddle point of `saddleAvgObj f` if and only if
`(\mu_x^{1/2} x^*, \mu_y^{1/2} y^*)` is a global saddle point of
`saddleAvgObj (scaledComp μx μy f)`. -/
theorem isSaddlePointOn_scaledComp_iff {H₁ H₂ : Type*}
    [MulAction ℝ H₁] [MulAction ℝ H₂]
    {n : ℕ} {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    (f : Fin n → H₁ → H₂ → ℝ) (xStar : H₁) (yStar : H₂) :
    IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar ↔
      IsSaddlePointOn Set.univ Set.univ (saddleAvgObj (scaledComp μx μy f))
        ((Real.sqrt μx) • xStar) ((Real.sqrt μy) • yStar) := by
  have hsx : (Real.sqrt μx) ≠ 0 := (Real.sqrt_pos.mpr hμx).ne'
  have hsy : (Real.sqrt μy) ≠ 0 := (Real.sqrt_pos.mpr hμy).ne'
  have heval : ∀ (xTilde : H₁) (yTilde : H₂),
      saddleAvgObj (scaledComp μx μy f) xTilde yTilde =
        saddleAvgObj f ((Real.sqrt μx)⁻¹ • xTilde) ((Real.sqrt μy)⁻¹ • yTilde) := by
    intro xTilde yTilde
    simp only [saddleAvgObj_apply, scaledComp_apply]
  have hstar_x : (Real.sqrt μx)⁻¹ • ((Real.sqrt μx) • xStar) = xStar := inv_smul_smul₀ hsx xStar
  have hstar_y : (Real.sqrt μy)⁻¹ • ((Real.sqrt μy) • yStar) = yStar := inv_smul_smul₀ hsy yStar
  simp only [isSaddlePointOn_univ_iff, isMinOn_univ_iff, isMaxOn_univ_iff, heval, hstar_x, hstar_y]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨fun xTilde ↦ hx ((Real.sqrt μx)⁻¹ • xTilde), fun yTilde ↦ hy ((Real.sqrt μy)⁻¹ • yTilde)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have h := hx ((Real.sqrt μx) • x)
      rwa [inv_smul_smul₀ hsx] at h
    · have h := hy ((Real.sqrt μy) • y)
      rwa [inv_smul_smul₀ hsy] at h

/-- Exact squared-norm identity linking the scaled `WithLp 2 (H₁ × H₂)` distance to the
`(μ_x, μ_y)`-weighted squared distance in original coordinates (`0 ≤ μ_x`, `0 ≤ μ_y`). -/
theorem weighted_norm_sq_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {μx μy : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (x xStar : H₁) (y yStar : H₂) :
    ‖WithLp.toLp 2 (Real.sqrt μx • x, Real.sqrt μy • y) -
        WithLp.toLp 2 (Real.sqrt μx • xStar, Real.sqrt μy • yStar)‖ ^ 2 =
      μx * ‖x - xStar‖ ^ 2 + μy * ‖y - yStar‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt μx • x - Real.sqrt μx • xStar‖ ^ 2 +
    ‖Real.sqrt μy • y - Real.sqrt μy • yStar‖ ^ 2 = _
  rw [← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg μx), Real.norm_of_nonneg (Real.sqrt_nonneg μy),
    mul_pow, mul_pow, Real.sq_sqrt hμx, Real.sq_sqrt hμy]

/-- **Section 5.1 Weighted Linear Convergence**: Applying Point-SAGA with `μ = 1` and
Lipschitz constant `\tilde{L}` to the rescaled problem `\tilde{f}` from
`\tilde{z}_0 = (\mu_x^{1/2} x_0, \mu_y^{1/2} y_0)` gives linear decay of the weighted expected
squared distance `E[μ_x ‖x^k - x^*‖^2 + μ_y ‖y^k - y^*‖^2]`. -/
theorem thm_scaled_variables_convergence {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n : ℕ} (hn : 0 < n) {μx μy LTilde : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) (hLTilde : 0 < LTilde)
    {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    (hconv : ∀ j y, StrongConvexOn Set.univ μx (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μy (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    (hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖Optimization.saddleGradOp (scaledGradFst μx μy gx j) (scaledGradSnd μx μy gy j) z₁ -
        Optimization.saddleGradOp (scaledGradFst μx μy gx j) (scaledGradSnd μx μy gy j) z₂‖ ≤
          LTilde * ‖z₁ - z₂‖)
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar)
    (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    let fTilde := scaledComp μx μy f
    let gxTilde := scaledGradFst μx μy gx
    let gyTilde := scaledGradSnd μx μy gy
    let γTilde := gamOpt n 1 LTilde
    let cTilde := cOpt n 1 γTilde
    let αTilde := alphaOpt 1 γTilde
    let zTilde₀ := WithLp.toLp 2 (Real.sqrt μx • x₀, Real.sqrt μy • y₀)
    ∫ ω, (μx * ‖(Real.sqrt μx)⁻¹ • (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1.fst -
            xStar‖ ^ 2 +
          μy * ‖(Real.sqrt μy)⁻¹ • (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1.snd -
            yStar‖ ^ 2) ∂psagaMeasure k n ≤
      αTilde ^ k * (cTilde * LTilde ^ 2 + 1) * (μx * ‖x₀ - xStar‖ ^ 2 + μy * ‖y₀ - yStar‖ ^ 2) := by
  intro fTilde gxTilde gyTilde γTilde cTilde αTilde zTilde₀
  have hsx : (Real.sqrt μx) ≠ 0 := (Real.sqrt_pos.mpr hμx).ne'
  have hsy : (Real.sqrt μy) ≠ 0 := (Real.sqrt_pos.mpr hμy).ne'
  have hsaddleTilde := (isSaddlePointOn_scaledComp_iff hμx hμy f xStar yStar).mp hsaddle
  have hcor := cor_main hn zero_lt_one hLTilde
    (fun j yTilde ↦ scaledComp_strongConvexOn hμx hμy j yTilde (hconv j))
    (fun j xTilde ↦ scaledComp_strongConcaveOn hμx hμy j xTilde (hconc j))
    (fun j xTilde yTilde ↦ scaledComp_hasGradientAt_fst μx μy j xTilde yTilde (hgx j _ _))
    (fun j xTilde yTilde ↦ scaledComp_hasGradientAt_snd μx μy j xTilde yTilde (hgy j _ _))
    hlip hsaddleTilde zTilde₀ k
  dsimp only at hcor
  let zTildeStar := WithLp.toLp 2 (Real.sqrt μx • xStar, Real.sqrt μy • yStar)
  have h_integrand : ∀ ω : Fin k → Fin n,
      μx * ‖(Real.sqrt μx)⁻¹ • (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1.fst -
          xStar‖ ^ 2 +
        μy * ‖(Real.sqrt μy)⁻¹ • (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1.snd -
          yStar‖ ^ 2 =
      ‖(psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1 - zTildeStar‖ ^ 2 := by
    intro ω
    set zω := (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1
    have hzω : WithLp.toLp 2 (Real.sqrt μx • ((Real.sqrt μx)⁻¹ • zω.fst),
        Real.sqrt μy • ((Real.sqrt μy)⁻¹ • zω.snd)) = zω :=
      WithLp.ofLp_injective 2
        (Prod.ext (smul_inv_smul₀ hsx zω.fst) (smul_inv_smul₀ hsy zω.snd))
    rw [← weighted_norm_sq_eq hμx.le hμy.le, hzω]
  simp_rw [h_integrand]
  have hrhs : ‖zTilde₀ - zTildeStar‖ ^ 2 = μx * ‖x₀ - xStar‖ ^ 2 + μy * ‖y₀ - yStar‖ ^ 2 :=
    weighted_norm_sq_eq hμx.le hμy.le x₀ xStar y₀ yStar
  rwa [hrhs] at hcor

/-- **Section 5.1 Iteration Complexity**: Under variable rescaling (`μ_x, μ_y > 0`), after
`k ≥ (1 + (n - 1)/2 + √((n - 1)^2 + 4 n \tilde{L}^2)/2) \log(((\tilde{c}\tilde{L}^2 + 1)
(μ_x ‖x_0 - x^*‖^2 + μ_y ‖y_0 - y^*‖^2)) / \varepsilon)` iterations,
`E[μ_x ‖x^k - x^*‖^2 + μ_y ‖y^k - y^*‖^2] ≤ \varepsilon`. -/
theorem psaga_scaled_iteration_complexity {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n : ℕ} (hn : 0 < n) {μx μy LTilde ε : ℝ}
    (hμx : 0 < μx) (hμy : 0 < μy) (hLTilde : 0 < LTilde) (hε : 0 < ε)
    {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    (hconv : ∀ j y, StrongConvexOn Set.univ μx (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μy (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    (hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖Optimization.saddleGradOp (scaledGradFst μx μy gx j) (scaledGradSnd μx μy gy j) z₁ -
        Optimization.saddleGradOp (scaledGradFst μx μy gx j) (scaledGradSnd μx μy gy j) z₂‖ ≤
          LTilde * ‖z₁ - z₂‖)
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar)
    (x₀ : H₁) (y₀ : H₂) {k : ℕ}
    (hk : (1 + (((n : ℝ) - 1) / 2 +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * LTilde ^ 2) / 2)) *
        Real.log (((cOpt n 1 (gamOpt n 1 LTilde) * LTilde ^ 2 + 1) *
          (μx * ‖x₀ - xStar‖ ^ 2 + μy * ‖y₀ - yStar‖ ^ 2)) / ε) ≤ k) :
    let fTilde := scaledComp μx μy f
    let gxTilde := scaledGradFst μx μy gx
    let gyTilde := scaledGradSnd μx μy gy
    let γTilde := gamOpt n 1 LTilde
    let zTilde₀ := WithLp.toLp 2 (Real.sqrt μx • x₀, Real.sqrt μy • y₀)
    ∫ ω, (μx * ‖(Real.sqrt μx)⁻¹ • (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1.fst -
            xStar‖ ^ 2 +
          μy * ‖(Real.sqrt μy)⁻¹ • (psagaState fTilde gxTilde gyTilde γTilde zTilde₀ k ω).1.snd -
            yStar‖ ^ 2) ∂psagaMeasure k n ≤ ε := by
  intro fTilde gxTilde gyTilde γTilde zTilde₀
  have hconv_rate := thm_scaled_variables_convergence hn hμx hμy hLTilde hconv hconc hgx hgy hlip
    hsaddle x₀ y₀ k
  dsimp only at hconv_rate
  set W₀ : ℝ := μx * ‖x₀ - xStar‖ ^ 2 + μy * ‖y₀ - yStar‖ ^ 2
  have hW₀_nn : 0 ≤ W₀ := by positivity
  set R : ℝ := Real.sqrt W₀
  have hR_sq : R ^ 2 = W₀ := Real.sq_sqrt hW₀_nn
  have hk' : (1 + (((n : ℝ) - 1) / 2 +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (LTilde / 1) ^ 2) / 2)) *
      Real.log (((cOpt n 1 (gamOpt n 1 LTilde) * LTilde ^ 2 + 1) * R ^ 2) / ε) ≤ k := by
    simpa only [div_one, hR_sq] using hk
  have hcomp := psaga_iteration_complexity hn zero_lt_one hLTilde hε (Real.sqrt_nonneg W₀) hk'
  rw [hR_sq] at hcomp
  exact hconv_rate.trans hcomp

end ScalingVariables

/-! ### Section 5.2: Non-Smooth Point-SAGA and Ergodic Convergence -/

section NonSmoothPSAGA

section SubgradAlgorithm

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- One step of non-smooth Point-SAGA (`psaga.tex:472`): upon sampling `j : Fin n`, form the
variance-reduced extrapolation center `ζ = zCurr + γ • (gTable j - n⁻¹ • ∑ i, gTable i)`,
compute `zNext = saddleProx (f j) γ ζ`, and update entry `j` of the subgradient table to
`gNext = γ⁻¹ • (ζ - zNext)`. -/
@[expose] def psagaSubgradStep {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ) (γ : ℝ)
    (zCurr : WithLp 2 (H₁ × H₂)) (gTable : Fin n → WithLp 2 (H₁ × H₂))
    (j : Fin n) : (WithLp 2 (H₁ × H₂)) × (Fin n → WithLp 2 (H₁ × H₂)) :=
  let ζ := zCurr + γ • (gTable j - (n : ℝ)⁻¹ • ∑ i : Fin n, gTable i)
  let zNext := saddleProx (f j) γ ζ
  let gNext := γ⁻¹ • (ζ - zNext)
  (zNext, Function.update gTable j gNext)

/-- Definitional unfolding of `psagaSubgradStep`. -/
theorem psagaSubgradStep_def {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ) (γ : ℝ)
    (zCurr : WithLp 2 (H₁ × H₂)) (gTable : Fin n → WithLp 2 (H₁ × H₂)) (j : Fin n) :
    psagaSubgradStep f γ zCurr gTable j =
      let ζ := zCurr + γ • (gTable j - (n : ℝ)⁻¹ • ∑ i : Fin n, gTable i)
      let zNext := saddleProx (f j) γ ζ
      let gNext := γ⁻¹ • (ζ - zNext)
      (zNext, Function.update gTable j gNext) := rfl

/-- The updated subgradient table entry at index `j` belongs to
`MonotoneOperator.saddleSubdiff (fun x y ↦ (f j x y : EReal)) zNext`. -/
theorem psagaSubgradStep_mem_saddleSubdiff [CompleteSpace H₁] [CompleteSpace H₂]
    {n : ℕ} {f : Fin n → H₁ → H₂ → ℝ}
    (hconv : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y))
    (hconc : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y))
    (hlsc : ∀ j y, LowerSemicontinuous (fun x ↦ f j x y))
    (husc : ∀ j x, UpperSemicontinuous (fun y ↦ f j x y))
    {γ : ℝ} (hγ : 0 < γ) (zCurr : WithLp 2 (H₁ × H₂))
    (gTable : Fin n → WithLp 2 (H₁ × H₂)) (j : Fin n) :
    (psagaSubgradStep f γ zCurr gTable j).2 j ∈
      MonotoneOperator.saddleSubdiff (fun x y ↦ (f j x y : EReal))
        (psagaSubgradStep f γ zCurr gTable j).1 := by
  simp only [psagaSubgradStep_def, Function.update_self]
  exact sub_saddleProx_mem_saddleSubdiff (hconv j) (hconc j) (hlsc j) (husc j) hγ _

/-- Finite-horizon state `(z^k, gTable^k)` of non-smooth Point-SAGA initialized at `z₀` with
initial subgradient selection `i ↦ saddleGradOp (gx i) (gy i) z₀`. -/
@[expose] def psagaSubgradState {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) :
    (k : ℕ) → (Fin k → Fin n) → (WithLp 2 (H₁ × H₂)) × (Fin n → WithLp 2 (H₁ × H₂))
  | 0, _ => (z₀, fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀)
  | k + 1, ω =>
    let prev := psagaSubgradState f gx gy γ z₀ k (fun s ↦ ω s.castSucc)
    psagaSubgradStep f γ prev.1 prev.2 (ω (Fin.last k))

/-- Base-case unfolding of `psagaSubgradState`. -/
@[simp, grind =]
theorem psagaSubgradState_zero {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (ω : Fin 0 → Fin n) :
    psagaSubgradState f gx gy γ z₀ 0 ω =
      (z₀, fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀) := rfl

/-- Recursive step unfolding of `psagaSubgradState`. -/
@[simp, grind =]
theorem psagaSubgradState_succ {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) (ω : Fin (k + 1) → Fin n) :
    psagaSubgradState f gx gy γ z₀ (k + 1) ω =
      let prev := psagaSubgradState f gx gy γ z₀ k (fun s ↦ ω s.castSucc)
      psagaSubgradStep f γ prev.1 prev.2 (ω (Fin.last k)) := rfl

/-- Table invariant for non-smooth Point-SAGA: at every step `k`, every entry `gTable^k i` of the
subgradient table is a valid saddle subgradient of `f i` at some point `w`. -/
theorem psagaSubgradState_table_mem_saddleSubdiff [CompleteSpace H₁] [CompleteSpace H₂]
    {n : ℕ} {f : Fin n → H₁ → H₂ → ℝ}
    {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    (hconv : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y))
    (hconc : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y))
    (hlsc : ∀ j y, LowerSemicontinuous (fun x ↦ f j x y))
    (husc : ∀ j x, UpperSemicontinuous (fun y ↦ f j x y))
    (hsub_sel : ∀ j x y,
      Optimization.saddleGradOp (gx j) (gy j) (WithLp.toLp 2 (x, y)) ∈
        MonotoneOperator.saddleSubdiff (fun x' y' ↦ (f j x' y' : EReal)) (WithLp.toLp 2 (x, y)))
    {γ : ℝ} (hγ : 0 < γ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) (ω : Fin k → Fin n) (i : Fin n) :
    ∃ w : WithLp 2 (H₁ × H₂),
      (psagaSubgradState f gx gy γ z₀ k ω).2 i ∈
        MonotoneOperator.saddleSubdiff (fun x y ↦ (f i x y : EReal)) w := by
  induction k with
  | zero =>
    refine ⟨z₀, ?_⟩
    rw [psagaSubgradState_zero]
    have hz₀ : z₀ = WithLp.toLp 2 (z₀.fst, z₀.snd) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
    rw [hz₀]
    exact hsub_sel i z₀.fst z₀.snd
  | succ k ih =>
    rw [psagaSubgradState_succ]
    dsimp only
    by_cases hi : i = ω (Fin.last k)
    · subst hi
      refine ⟨(psagaSubgradStep f γ
          (psagaSubgradState f gx gy γ z₀ k (fun s ↦ ω s.castSucc)).1
          (psagaSubgradState f gx gy γ z₀ k (fun s ↦ ω s.castSucc)).2 (ω (Fin.last k))).1, ?_⟩
      exact psagaSubgradStep_mem_saddleSubdiff hconv hconc hlsc husc hγ _ _ (ω (Fin.last k))
    · rw [psagaSubgradStep_def]
      dsimp only
      rw [Function.update_of_ne hi]
      exact ih (fun s ↦ ω s.castSucc)

/-- Ergodic average `\bar{z}^K = K^{-1} \sum_{m=1}^K z^m` of the first `K` iterates of
non-smooth Point-SAGA (`psaga.tex:482`). -/
@[expose] def psagaSubgradAvg {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) (ω : Fin k → Fin n) :
    WithLp 2 (H₁ × H₂) :=
  (k : ℝ)⁻¹ • ∑ m : Fin k,
    (psagaSubgradState f gx gy γ z₀ (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩)).1

/-- Definitional unfolding of `psagaSubgradAvg`. -/
theorem psagaSubgradAvg_def {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) (ω : Fin k → Fin n) :
    psagaSubgradAvg f gx gy γ z₀ k ω =
      (k : ℝ)⁻¹ • ∑ m : Fin k,
        (psagaSubgradState f gx gy γ z₀ (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩)).1 := rfl

end SubgradAlgorithm

/-! #### Moreau–Rockafellar Subdifferential Sum Rule at a Global Saddle Point -/

section SubdifferentialSumRule

private lemma convex_real_epigraph_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : E × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  have hcv := hφ.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hcv
  nlinarith

private lemma mem_subdifferential_sum_finset {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (φ : ι → E → ℝ)
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i))
    (hcont : ∀ i ∈ s, Continuous (φ i))
    (x u : E)
    (hu : u ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ ((∑ i ∈ s, φ i z : ℝ) : EReal)) x) :
    ∃ g : ι → E, (∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (φ i z : EReal)) x) ∧
      ∑ i ∈ s, g i = u := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    refine ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, ?_⟩
    rw [Finset.sum_empty]
    rw [TauCeti.mem_subdifferential_coe_iff] at hu
    simp only [Finset.sum_empty, innerₗ_apply_apply, zero_add] at hu
    have h1 := hu (x + u)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    have hnorm : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    exact (norm_eq_zero.mp hnorm).symm
  | @insert a s ha ih =>
    have hconv_a : ConvexOn ℝ Set.univ (φ a) := hconv a (Finset.mem_insert_self a s)
    have hcont_a : Continuous (φ a) := hcont a (Finset.mem_insert_self a s)
    have hconv_s : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, φ i z) := by
      refine ⟨convex_univ, fun x₁ _ x₂ _ c d hc hd hcd ↦ ?_⟩
      simp only [smul_eq_mul]
      calc ∑ i ∈ s, φ i (c • x₁ + d • x₂)
          ≤ ∑ i ∈ s, (c * φ i x₁ + d * φ i x₂) := Finset.sum_le_sum fun i hi ↦ by
            simpa only [smul_eq_mul] using
              (hconv i (Finset.mem_insert_of_mem hi)).2 (mem_univ x₁) (mem_univ x₂) hc hd hcd
        _ = c * ∑ i ∈ s, φ i x₁ + d * ∑ i ∈ s, φ i x₂ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcont_s : Continuous (fun z ↦ ∑ i ∈ s, φ i z) := by
      have h0 : ∀ t : Finset ι, (∀ i ∈ t, Continuous (φ i)) →
          Continuous (fun z ↦ ∑ i ∈ t, φ i z) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using continuous_const
        | @insert b t' hb iht =>
          intro ht
          simp only [Finset.sum_insert hb]
          exact (ht b (Finset.mem_insert_self b t')).add
            (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      exact h0 s fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)
    have hfun_eq : (fun z ↦ ((∑ i ∈ insert a s, φ i z : ℝ) : EReal)) =
        (fun z ↦ (φ a z : EReal)) + (fun z ↦ ((∑ i ∈ s, φ i z : ℝ) : EReal)) := by
      ext z
      simp only [Finset.sum_insert ha, EReal.coe_add, Pi.add_apply]
    rw [hfun_eq] at hu
    have hqual : ∃ x₀ : E, (φ a x₀ : EReal) ≠ ⊤ ∧ ((∑ i ∈ s, φ i x₀ : ℝ) : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ((∑ i ∈ s, φ i w : ℝ) : EReal) ≤ M := by
      refine ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i ∈ s, φ i x) + 1, ?_⟩
      have hopen : IsOpen {w : E | ∑ i ∈ s, φ i w < (∑ i ∈ s, φ i x) + 1} :=
        isOpen_lt hcont_s continuous_const
      filter_upwards [hopen.mem_nhds (lt_add_one (∑ i ∈ s, φ i x))] with w hw
      have hw' : ∑ i ∈ s, φ i w ≤ (∑ i ∈ s, φ i x) + 1 := hw.le
      exact EReal.coe_le_coe_iff.mpr hw'
    rw [TauCeti.subdifferential_innerₗ_add_eq (convex_real_epigraph_coe hconv_a)
      (convex_real_epigraph_coe hconv_s) (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) hqual x, Set.mem_add] at hu
    obtain ⟨ua, hua, us, hus, hsum_u⟩ := hu
    obtain ⟨gs, hgs_mem, hgs_sum⟩ := ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)) us hus
    refine ⟨Function.update gs a ua, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha) ua gs]
        exact hgs_mem i his
    · rw [Finset.sum_insert ha, Function.update_self]
      have herase : ∑ i ∈ s, Function.update gs a ua i = ∑ i ∈ s, gs i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ua gs
      rw [herase, hgs_sum, hsum_u]

/-- **Moreau–Rockafellar saddle subdifferential decomposition at a global saddle point**:
if `0 < n`, each `f i` is separately convex-concave and continuous, and `(x^*, y^*)` is a global
saddle point of `saddleAvgObj f`, then there exist saddle subgradients
`g_i^* \in \partial f_i(x^*, y^*)` summing to zero: `\sum_{i=1}^n g_i^* = 0`. -/
theorem exists_saddleSubdiff_sum_eq_zero_of_isSaddlePointOn {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n : ℕ} (hn : 0 < n) {f : Fin n → H₁ → H₂ → ℝ}
    (hconv : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y))
    (hconc : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y))
    (hcontx : ∀ j y, Continuous (fun x ↦ f j x y))
    (hconty : ∀ j x, Continuous (fun y ↦ f j x y))
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar) :
    ∃ gStar : Fin n → WithLp 2 (H₁ × H₂),
      (∀ i : Fin n, gStar i ∈
        MonotoneOperator.saddleSubdiff (fun x y ↦ (f i x y : EReal))
          (WithLp.toLp 2 (xStar, yStar))) ∧
      ∑ i : Fin n, gStar i = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [isSaddlePointOn_univ_iff, isMinOn_univ_iff, isMaxOn_univ_iff] at hsaddle
  have hzero_x : (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁)
      (fun x ↦ ((∑ i : Fin n, f i x yStar : ℝ) : EReal)) xStar := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have hmin := hsaddle.1 x'
    simp only [saddleAvgObj_apply] at hmin
    have hle : ∑ i : Fin n, f i xStar yStar ≤ ∑ i : Fin n, f i x' yStar :=
      le_of_mul_le_mul_left hmin (inv_pos.mpr hn_pos)
    simpa [innerₗ_apply_apply] using hle
  have hzero_y : (0 : H₂) ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y ↦ ((∑ i : Fin n, (-f i xStar y) : ℝ) : EReal)) yStar := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y'
    have hmax := hsaddle.2 y'
    simp only [saddleAvgObj_apply] at hmax
    have hle : ∑ i : Fin n, f i xStar y' ≤ ∑ i : Fin n, f i xStar yStar :=
      le_of_mul_le_mul_left hmax (inv_pos.mpr hn_pos)
    simp only [Finset.sum_neg_distrib, innerₗ_apply_apply, inner_zero_right, add_zero]
    linarith
  obtain ⟨gxStar, hgxStar_mem, hgxStar_sum⟩ :=
    mem_subdifferential_sum_finset Finset.univ (fun i x ↦ f i x yStar)
      (fun i _ ↦ hconv i yStar) (fun i _ ↦ hcontx i yStar) xStar 0 hzero_x
  obtain ⟨gyStar, hgyStar_mem, hgyStar_sum⟩ :=
    mem_subdifferential_sum_finset Finset.univ (fun i y ↦ -f i xStar y)
      (fun i _ ↦ (hconc i xStar).neg) (fun i _ ↦ (hconty i xStar).neg) yStar 0 hzero_y
  refine ⟨fun i ↦ WithLp.toLp 2 (gxStar i, gyStar i), ?_, ?_⟩
  · intro i
    rw [MonotoneOperator.mem_saddleSubdiff_iff]
    refine ⟨hgxStar_mem i (Finset.mem_univ i), ?_⟩
    have heq : (fun y : H₂ ↦ -(f i xStar y : EReal)) = fun y ↦ ((-f i xStar y : ℝ) : EReal) := by
      ext y; simp
    rw [heq]
    exact hgyStar_mem i (Finset.mem_univ i)
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · have hfst : ∀ s : Finset (Fin n),
          (∑ i ∈ s, WithLp.toLp 2 (gxStar i, gyStar i)).fst = ∑ i ∈ s, gxStar i := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, WithLp.add_fst, ih, Finset.sum_insert ha]
          rfl
      change (∑ i : Fin n, WithLp.toLp 2 (gxStar i, gyStar i)).fst = 0
      rw [hfst, hgxStar_sum]
    · have hsnd : ∀ s : Finset (Fin n),
          (∑ i ∈ s, WithLp.toLp 2 (gxStar i, gyStar i)).snd = ∑ i ∈ s, gyStar i := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, WithLp.add_snd, ih, Finset.sum_insert ha]
          rfl
      change (∑ i : Fin n, WithLp.toLp 2 (gxStar i, gyStar i)).snd = 0
      rw [hsnd, hgyStar_sum]

end SubdifferentialSumRule

/-! #### Theorem 3: Sublinear Ergodic Convergence -/

section NonSmoothConvergence

private def nonsmoothLyapunov {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {n : ℕ} (c : ℝ)
    (gStar : Fin n → WithLp 2 (H₁ × H₂)) (zStar z : WithLp 2 (H₁ × H₂))
    (gTable : Fin n → WithLp 2 (H₁ × H₂)) : ℝ :=
  (c / (n : ℝ)) * ∑ i : Fin n, ‖gTable i - gStar i‖ ^ 2 + ‖z - zStar‖ ^ 2

private lemma nonsmoothLyapunov_nonneg {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (gStar : Fin n → WithLp 2 (H₁ × H₂)) (zStar z : WithLp 2 (H₁ × H₂))
    (gTable : Fin n → WithLp 2 (H₁ × H₂)) :
    0 ≤ nonsmoothLyapunov c gStar zStar z gTable :=
  add_nonneg (mul_nonneg (div_nonneg hc (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

private lemma table_sum_update_nonsmooth {H : Type*} {n : ℕ} (v : Fin n → H → ℝ)
    (table : Fin n → H) (gNext : H) (j : Fin n) :
    ∑ i : Fin n, v i (Function.update table j gNext i) =
      (∑ i : Fin n, v i (table i)) - v j (table j) + v j gNext := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ v i (Function.update table j gNext i))
    (Finset.mem_univ j)
  have hsplit0 := Finset.add_sum_erase Finset.univ (fun i ↦ v i (table i)) (Finset.mem_univ j)
  have herase : ∑ i ∈ Finset.univ.erase j, v i (Function.update table j gNext i) =
      ∑ i ∈ Finset.univ.erase j, v i (table i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← hsplit, Function.update_self, herase]
  linarith

private lemma integral_psagaMeasure_prefix {n r K : ℕ} (hn : 0 < n) (hr : r ≤ K)
    (φ : (Fin r → Fin n) → ℝ) :
    ∫ ω, φ (fun s ↦ ω ⟨s.1, by omega⟩) ∂psagaMeasure K n =
      ∫ ω', φ ω' ∂psagaMeasure r n := by
  let d : ℕ := K - r
  let e : (Fin r → Fin n) × (Fin d → Fin n) ≃ (Fin K → Fin n) :=
    { toFun := fun p t ↦ if h : t.1 < r then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - r, by omega⟩
      invFun := fun ω ↦ (fun s ↦ ω ⟨s.1, by omega⟩, fun u ↦ ω ⟨r + u.1, by omega⟩)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by
        refine Prod.ext (funext fun s ↦ ?_) (funext fun u ↦ ?_)
        · simp [s.2]
        · have hnot : ¬ (r + u.1 < r) := by omega
          simp [hnot]
      right_inv := fun ω ↦ by
        funext t
        by_cases h : t.1 < r
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega }
  rw [integral_psagaMeasure_eq_avg, integral_psagaMeasure_eq_avg]
  have hsum : ∑ ω : Fin K → Fin n, φ (fun s ↦ ω ⟨s.1, by omega⟩) =
      ∑ p : (Fin r → Fin n) × (Fin d → Fin n), φ p.1 := by
    rw [← Fintype.sum_equiv e (fun p ↦ φ (fun s ↦ e p ⟨s.1, by omega⟩))
      (fun ω ↦ φ (fun s ↦ ω ⟨s.1, by omega⟩)) (fun _ ↦ rfl)]
    refine Fintype.sum_congr _ _ fun ⟨p₁, p₂⟩ ↦ ?_
    congr 1
    funext s
    simp [e, s.2]
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hpow : ((n ^ K : ℕ) : ℝ) = ((n ^ d : ℕ) : ℝ) * ((n ^ r : ℕ) : ℝ) := by
    exact_mod_cast (show n ^ K = n ^ d * n ^ r by rw [← pow_add, show d + r = K by omega])
  have hnd : ((n ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hnd]

private lemma jensen_fin_avg_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ℕ} (hK : 0 < K) (u : Fin K → H) :
    ‖(K : ℝ)⁻¹ • ∑ m : Fin K, u m‖ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ m : Fin K, ‖u m‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set uBar : H := (K : ℝ)⁻¹ • ∑ m : Fin K, u m
  have hnn : 0 ≤ ∑ m : Fin K, ‖u m - uBar‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ m : Fin K, ‖u m - uBar‖ ^ 2 =
      ∑ m : Fin K, ‖u m‖ ^ 2 - (K : ℝ) * ‖uBar‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum, ← sum_inner]
    have hsum_u : ∑ m : Fin K, u m = (K : ℝ) • uBar := by
      simp only [uBar, smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]
    rw [hsum_u, real_inner_smul_left, real_inner_self_eq_norm_sq, nsmul_eq_mul]
    ring
  have hK_mul : (K : ℝ) * ‖uBar‖ ^ 2 ≤ ∑ m : Fin K, ‖u m‖ ^ 2 := by linarith
  calc ‖uBar‖ ^ 2
      = (K : ℝ)⁻¹ * ((K : ℝ) * ‖uBar‖ ^ 2) := by field_simp [hK_pos.ne']
    _ ≤ (K : ℝ)⁻¹ * ∑ m : Fin K, ‖u m‖ ^ 2 := mul_le_mul_of_nonneg_left hK_mul (by positivity)

private lemma nonsmooth_cond_step {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n : ℕ} (hn : 0 < n) {f : Fin n → H₁ → H₂ → ℝ} {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hcontx : ∀ j y, Continuous (fun x ↦ f j x y))
    (hconty : ∀ j x, Continuous (fun y ↦ f j x y))
    {zStar : WithLp 2 (H₁ × H₂)} {gStar : Fin n → WithLp 2 (H₁ × H₂)}
    (hgStar_mem : ∀ i, gStar i ∈
      MonotoneOperator.saddleSubdiff (fun x' y' ↦ (f i x' y' : EReal)) zStar)
    (hgStar_sum : ∑ i : Fin n, gStar i = 0)
    (zCurr : WithLp 2 (H₁ × H₂)) (gTable : Fin n → WithLp 2 (H₁ × H₂)) :
    let α := alphaOpt μ γ
    let c := α * γ ^ 2 * (n : ℝ)
    (1 - α) * ‖zCurr - zStar‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          nonsmoothLyapunov c gStar zStar
            (psagaSubgradStep f γ zCurr gTable j).1
            (psagaSubgradStep f γ zCurr gTable j).2 ≤
      nonsmoothLyapunov c gStar zStar zCurr gTable := by
  intro α c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := alphaOpt_pos hμ hγ
  have hconv0 : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y) :=
    fun j y ↦ strongConvexOn_zero.mp ((hconv j y).mono hμ.le)
  have hconc0 : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y) :=
    fun j x ↦ strongConcaveOn_zero.mp ((hconc j x).mono hμ.le)
  have hlsc : ∀ j y, LowerSemicontinuous (fun x ↦ f j x y) :=
    fun j y ↦ (hcontx j y).lowerSemicontinuous
  have husc : ∀ j x, UpperSemicontinuous (fun y ↦ f j x y) :=
    fun j x ↦ (hconty j x).upperSemicontinuous
  let ζ : Fin n → WithLp 2 (H₁ × H₂) :=
    fun j ↦ zCurr + γ • (gTable j - (n : ℝ)⁻¹ • ∑ i : Fin n, gTable i)
  let zNext : Fin n → WithLp 2 (H₁ × H₂) := fun j ↦ saddleProx (f j) γ (ζ j)
  let gNext : Fin n → WithLp 2 (H₁ × H₂) := fun j ↦ γ⁻¹ • (ζ j - zNext j)
  have hprox : ∀ j : Fin n, zNext j + γ • gNext j = ζ j := by
    intro j
    dsimp only [gNext]
    rw [smul_inv_smul₀ hγ.ne', add_sub_cancel]
  have hstar_prox : ∀ j : Fin n, zStar = saddleProx (f j) γ (zStar + γ • gStar j) := by
    intro j
    rw [eq_saddleProx_iff_mem (hconv0 j) (hconc0 j) (hlsc j) (husc j) hγ]
    have hsub : γ⁻¹ • ((zStar + γ • gStar j) - zStar) = gStar j := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
    rw [hsub]
    exact hgStar_mem j
  have hnonexp : ∀ j : Fin n,
      (1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 ≤ ⟪ζ j - (zStar + γ • gStar j), zNext j - zStar⟫_ℝ := by
    intro j
    have h := saddleProx_nonexp hμ.le hγ (hconv j) (hconc j) (hlsc j) (husc j)
      (ζ j) (zStar + γ • gStar j)
    rw [← hstar_prox j] at h
    exact h
  have hcoco : ∀ j : Fin n,
      γ * (1 + 0) * ‖gNext j - gStar j‖ ^ 2 ≤
        ⟪gNext j - gStar j, ζ j - (zStar + γ • gStar j)⟫_ℝ := by
    intro j
    have h := saddleGrad_saddleProx_cocoercive_of_nonexp hμ.le hγ (hnonexp j)
    have hstar_g : γ⁻¹ • ((zStar + γ • gStar j) - zStar) = gStar j := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
    rw [hstar_g] at h
    simpa only [add_zero, mul_one, gNext] using h
  have hone := psaga_one_step_abstract hn hγ zCurr zStar gTable gStar gNext zNext hgStar_sum
    hprox hnonexp hcoco
  have hα_eq : α = (1 + μ * γ)⁻¹ := by simp only [α, alphaOpt_def, one_div]
  have hone_scaled :
      (n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2 +
          α * γ ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) ≤
        α * ‖zCurr - zStar‖ ^ 2 +
          α * (γ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖gTable i - gStar i‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hone hα_pos.le
    have h1 : α * ((1 + μ * γ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2)) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2 := by
      rw [hα_eq]
      have hne : (1 + μ * γ) ≠ 0 := by positivity
      field_simp [hne]
    simp only [add_zero] at hmul
    linarith
  have hc_div : c / (n : ℝ) = α * γ ^ 2 := by
    dsimp only [c]
    field_simp [hn_pos.ne']
  have hT_update : (n : ℝ)⁻¹ * ∑ j : Fin n,
      nonsmoothLyapunov c gStar zStar
        (psagaSubgradStep f γ zCurr gTable j).1
        (psagaSubgradStep f γ zCurr gTable j).2 =
      (1 - (n : ℝ)⁻¹) * (c / (n : ℝ)) * ∑ i : Fin n, ‖gTable i - gStar i‖ ^ 2 +
        (c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) +
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2 := by
    have hsum_lyap : ∀ j : Fin n,
        nonsmoothLyapunov c gStar zStar
          (psagaSubgradStep f γ zCurr gTable j).1
          (psagaSubgradStep f γ zCurr gTable j).2 =
        (c / (n : ℝ)) * ((∑ i : Fin n, ‖gTable i - gStar i‖ ^ 2) - ‖gTable j - gStar j‖ ^ 2 +
          ‖gNext j - gStar j‖ ^ 2) + ‖zNext j - zStar‖ ^ 2 := by
      intro j
      simp only [nonsmoothLyapunov, psagaSubgradStep_def]
      congr 1
      congr 1
      exact table_sum_update_nonsmooth (fun i w ↦ ‖w - gStar i‖ ^ 2) gTable (gNext j) j
    simp_rw [hsum_lyap]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hcoeff_g : (1 - (n : ℝ)⁻¹) * (c / (n : ℝ)) + α * (γ ^ 2 / (n : ℝ)) = c / (n : ℝ) := by
    rw [hc_div]
    field_simp [hn_pos.ne']
    ring
  rw [hT_update, nonsmoothLyapunov, hc_div]
  rw [hc_div] at hcoeff_g
  set S : ℝ := ∑ i : Fin n, ‖gTable i - gStar i‖ ^ 2
  have hcoeff_S : ((1 - (n : ℝ)⁻¹) * (α * γ ^ 2) + α * (γ ^ 2 / (n : ℝ))) * S =
      (α * γ ^ 2) * S := by
    rw [hcoeff_g]
  linarith [hone_scaled, hcoeff_S]

private lemma nonsmooth_telescope_bound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n K : ℕ} (hn : 0 < n)
    {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hcontx : ∀ j y, Continuous (fun x ↦ f j x y))
    (hconty : ∀ j x, Continuous (fun y ↦ f j x y))
    {zStar : WithLp 2 (H₁ × H₂)} {gStar : Fin n → WithLp 2 (H₁ × H₂)}
    (hgStar_mem : ∀ i, gStar i ∈
      MonotoneOperator.saddleSubdiff (fun x' y' ↦ (f i x' y' : EReal)) zStar)
    (hgStar_sum : ∑ i : Fin n, gStar i = 0)
    (z₀ : WithLp 2 (H₁ × H₂)) :
    let α := alphaOpt μ γ
    let c := α * γ ^ 2 * (n : ℝ)
    ∑ m : Fin K,
        (∫ ω, ‖(psagaSubgradState f gx gy γ z₀ (m.1 + 1) ω).1 - zStar‖ ^ 2
          ∂psagaMeasure (m.1 + 1) n) ≤
      (1 - α)⁻¹ * nonsmoothLyapunov c gStar zStar z₀
        (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀) := by
  intro α c
  have hα_pos : 0 < α := alphaOpt_pos hμ hγ
  have hα_lt : α < 1 := alphaOpt_lt_one hμ hγ
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hc_pos : 0 < c := by positivity
  let T : (m : ℕ) → (Fin m → Fin n) → ℝ := fun m ω ↦
    nonsmoothLyapunov c gStar zStar
      (psagaSubgradState f gx gy γ z₀ m ω).1
      (psagaSubgradState f gx gy γ z₀ m ω).2
  let D : (m : ℕ) → (Fin m → Fin n) → ℝ := fun m ω ↦
    ‖(psagaSubgradState f gx gy γ z₀ m ω).1 - zStar‖ ^ 2
  have hexp_step : ∀ m : ℕ,
      (1 - α) * (∫ ω, D m ω ∂psagaMeasure m n) +
        (∫ ω, T (m + 1) ω ∂psagaMeasure (m + 1) n) ≤
      ∫ ω, T m ω ∂psagaMeasure m n := by
    intro m
    have hprob := isProbabilityMeasure_psagaMeasure m hn
    have hsucc : ∫ ω, T (m + 1) ω ∂psagaMeasure (m + 1) n =
        ∫ ω₀, ((n : ℝ)⁻¹ * ∑ j : Fin n,
          nonsmoothLyapunov c gStar zStar
            (psagaSubgradStep f γ (psagaSubgradState f gx gy γ z₀ m ω₀).1
              (psagaSubgradState f gx gy γ z₀ m ω₀).2 j).1
            (psagaSubgradStep f γ (psagaSubgradState f gx gy γ z₀ m ω₀).1
              (psagaSubgradState f gx gy γ z₀ m ω₀).2 j).2) ∂psagaMeasure m n := by
      rw [integral_psagaMeasure_succ m hn]
      refine integral_congr_ae (ae_of_all _ fun ω₀ ↦ ?_)
      have hsnoc : ∀ j : Fin n,
          psagaSubgradState f gx gy γ z₀ (m + 1) (Fin.snoc ω₀ j) =
            psagaSubgradStep f γ (psagaSubgradState f gx gy γ z₀ m ω₀).1
              (psagaSubgradState f gx gy γ z₀ m ω₀).2 j := by
        intro j
        rw [psagaSubgradState_succ]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      dsimp only [T]
      simp_rw [hsnoc]
    rw [hsucc, ← integral_const_mul, ← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω₀ ↦ ?_)
      Integrable.of_finite (ae_of_all _ fun ω₀ ↦ ?_)
    · refine add_nonneg (mul_nonneg h1mα_pos.le (sq_nonneg _)) ?_
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        nonsmoothLyapunov_nonneg hc_pos.le _ _ _ _)
    · exact nonsmooth_cond_step hn hμ hγ hconv hconc hcontx hconty hgStar_mem hgStar_sum
        (psagaSubgradState f gx gy γ z₀ m ω₀).1 (psagaSubgradState f gx gy γ z₀ m ω₀).2
  have htele : ∀ N : ℕ,
      (1 - α) * ∑ m ∈ Finset.range (N + 1), (∫ ω, D m ω ∂psagaMeasure m n) +
        (∫ ω, T (N + 1) ω ∂psagaMeasure (N + 1) n) ≤
      ∫ ω, T 0 ω ∂psagaMeasure 0 n := by
    intro N
    induction N with
    | zero =>
      simpa [Finset.sum_range_one] using hexp_step 0
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hs := hexp_step (N + 1)
      linarith
  have hT_Kp1_nn : 0 ≤ ∫ ω, T (K + 1) ω ∂psagaMeasure (K + 1) n :=
    integral_nonneg fun ω ↦ nonsmoothLyapunov_nonneg hc_pos.le _ _ _ _
  have hD0_nn : 0 ≤ ∫ ω, D 0 ω ∂psagaMeasure 0 n :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hsum_range : ∑ m ∈ Finset.range (K + 1), (∫ ω, D m ω ∂psagaMeasure m n) =
      (∫ ω, D 0 ω ∂psagaMeasure 0 n) +
        ∑ m : Fin K, (∫ ω, D (m.1 + 1) ω ∂psagaMeasure (m.1 + 1) n) := by
    rw [Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range]
  have hT0 : ∫ ω, T 0 ω ∂psagaMeasure 0 n =
      nonsmoothLyapunov c gStar zStar z₀ (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀) := by
    rw [integral_psagaMeasure_eq_avg]
    simp [T, psagaSubgradState_zero]
  have h1 := htele K
  rw [hsum_range, mul_add, hT0] at h1
  have h2 : (1 - α) * ∑ m : Fin K, (∫ ω, D (m.1 + 1) ω ∂psagaMeasure (m.1 + 1) n) ≤
      nonsmoothLyapunov c gStar zStar z₀ (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀) := by
    nlinarith [mul_nonneg h1mα_pos.le hD0_nn]
  rw [inv_mul_eq_div, le_div_iff₀' h1mα_pos]
  exact h2

/-- **Theorem 3**: Non-smooth sublinear convergence of Point-SAGA.
When each `f_i` is `μ`-strongly convex in `x`, `μ`-strongly concave in `y` (`μ > 0`), and
continuous, `gStar` is a subgradient decomposition at `(x^*, y^*)` satisfying
`g_i^* \in \partial f_i(x^*, y^*)` and `\sum_{i=1}^n g_i^* = 0`, `‖g_i(z^0) - g_i^*‖ ≤ B`, and
`‖z^0 - z^*‖ ≤ R`, running non-smooth Point-SAGA with step size `\gamma = R / (B \sqrt{n})` for
`K > 0` steps satisfies `E[‖\bar{z}^K - z^*‖^2] ≤ (1 / K) (2 \sqrt{n} B R / \mu + R^2)`. -/
theorem thm_nonsmooth {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    {μ B R : ℝ} (hμ : 0 < μ) (hB : 0 < B) (hR : 0 < R)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hcontx : ∀ j y, Continuous (fun x ↦ f j x y))
    (hconty : ∀ j x, Continuous (fun y ↦ f j x y))
    {xStar : H₁} {yStar : H₂}
    {gStar : Fin n → WithLp 2 (H₁ × H₂)}
    (hgStar_mem : ∀ i, gStar i ∈
      MonotoneOperator.saddleSubdiff (fun x' y' ↦ (f i x' y' : EReal))
        (WithLp.toLp 2 (xStar, yStar)))
    (hgStar_sum : ∑ i : Fin n, gStar i = 0)
    {z₀ : WithLp 2 (H₁ × H₂)}
    (hB_bound : ∀ i : Fin n, ‖Optimization.saddleGradOp (gx i) (gy i) z₀ - gStar i‖ ≤ B)
    (hR_bound : ‖z₀ - WithLp.toLp 2 (xStar, yStar)‖ ≤ R) :
    let γ := R / (B * Real.sqrt n)
    ∫ ω, ‖psagaSubgradAvg f gx gy γ z₀ K ω - WithLp.toLp 2 (xStar, yStar)‖ ^ 2
        ∂psagaMeasure K n ≤
      (K : ℝ)⁻¹ * (2 * Real.sqrt n * B * R / μ + R ^ 2) := by
  intro γ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hγ : 0 < γ := by
    dsimp only [γ]
    positivity
  set α : ℝ := alphaOpt μ γ
  set c : ℝ := α * γ ^ 2 * (n : ℝ)
  set zStar : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (xStar, yStar)
  have hα_pos : 0 < α := alphaOpt_pos hμ hγ
  have hα_lt : α < 1 := alphaOpt_lt_one hμ hγ
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hc_pos : 0 < c := by positivity
  have hsum_D := nonsmooth_telescope_bound (K := K) (gx := gx) (gy := gy) hn hμ hγ
    hconv hconc hcontx hconty hgStar_mem hgStar_sum z₀
  dsimp only at hsum_D
  let D : (m : ℕ) → (Fin m → Fin n) → ℝ := fun m ω ↦
    ‖(psagaSubgradState f gx gy γ z₀ m ω).1 - zStar‖ ^ 2
  have hjensen : ∀ ω : Fin K → Fin n,
      ‖psagaSubgradAvg f gx gy γ z₀ K ω - zStar‖ ^ 2 ≤
        (K : ℝ)⁻¹ * ∑ m : Fin K, D (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩) := by
    intro ω
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    let u : Fin K → WithLp 2 (H₁ × H₂) := fun m ↦
      (psagaSubgradState f gx gy γ z₀ (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩)).1 - zStar
    have hu_avg : (K : ℝ)⁻¹ • ∑ m : Fin K, u m = psagaSubgradAvg f gx gy γ z₀ K ω - zStar := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul,
        psagaSubgradAvg_def]
    rw [← hu_avg]
    exact jensen_fin_avg_sq hK u
  have hprobK := isProbabilityMeasure_psagaMeasure K hn
  have hint_sum : ∫ ω, (∑ m : Fin K, D (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩)) ∂psagaMeasure K n =
      ∑ m : Fin K, ∫ ω, D (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩) ∂psagaMeasure K n := by
    have h0 : ∀ s : Finset (Fin K),
        ∫ ω, (∑ m ∈ s, D (m.1 + 1) (fun r ↦ ω ⟨r.1, by omega⟩)) ∂psagaMeasure K n =
          ∑ m ∈ s, ∫ ω, D (m.1 + 1) (fun r ↦ ω ⟨r.1, by omega⟩) ∂psagaMeasure K n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
    exact h0 Finset.univ
  have hexp_avg :
      ∫ ω, ‖psagaSubgradAvg f gx gy γ z₀ K ω - zStar‖ ^ 2 ∂psagaMeasure K n ≤
        (K : ℝ)⁻¹ * ((1 - α)⁻¹ * nonsmoothLyapunov c gStar zStar z₀
          (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀)) := by
    calc ∫ ω, ‖psagaSubgradAvg f gx gy γ z₀ K ω - zStar‖ ^ 2 ∂psagaMeasure K n
        ≤ ∫ ω, ((K : ℝ)⁻¹ * ∑ m : Fin K, D (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩))
            ∂psagaMeasure K n := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            Integrable.of_finite (ae_of_all _ hjensen)
      _ = (K : ℝ)⁻¹ * ∑ m : Fin K,
            ∫ ω, D (m.1 + 1) (fun s ↦ ω ⟨s.1, by omega⟩) ∂psagaMeasure K n := by
          rw [integral_const_mul, hint_sum]
      _ = (K : ℝ)⁻¹ * ∑ m : Fin K,
            ∫ ω', D (m.1 + 1) ω' ∂psagaMeasure (m.1 + 1) n := by
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          exact integral_psagaMeasure_prefix hn (by omega) (D (m.1 + 1))
      _ ≤ (K : ℝ)⁻¹ * ((1 - α)⁻¹ * nonsmoothLyapunov c gStar zStar z₀
            (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀)) :=
          mul_le_mul_of_nonneg_left hsum_D (by positivity)
  have hT0_bound :
      nonsmoothLyapunov c gStar zStar z₀ (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀) ≤
        (c / (n : ℝ)) * ((n : ℝ) * B ^ 2) + R ^ 2 := by
    rw [nonsmoothLyapunov]
    have hsum_B : ∑ i : Fin n, ‖Optimization.saddleGradOp (gx i) (gy i) z₀ - gStar i‖ ^ 2 ≤
        (n : ℝ) * B ^ 2 := by
      have h1 : ∑ i : Fin n, ‖Optimization.saddleGradOp (gx i) (gy i) z₀ - gStar i‖ ^ 2 ≤
          ∑ _i : Fin n, B ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hB_bound i) 2
      simpa using h1
    have hR2 : ‖z₀ - zStar‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR_bound 2
    have hmul_B := mul_le_mul_of_nonneg_left hsum_B (div_nonneg hc_pos.le hn_pos.le)
    linarith
  have h1mα_inv : (1 - α)⁻¹ = 1 + (μ * γ)⁻¹ := by
    have hstep : 1 - α = μ * γ / (1 + μ * γ) := by
      simp only [α, alphaOpt_def]
      have hpos : 0 < 1 + μ * γ := by positivity
      field_simp [hpos.ne']
      ring
    rw [hstep]
    have hμγ : 0 < μ * γ := mul_pos hμ hγ
    field_simp [hμγ.ne']
    ring
  have hcoeff_prod : (1 - α)⁻¹ * (c / (n : ℝ)) = γ / μ := by
    have hc_div : c / (n : ℝ) = α * γ ^ 2 := by
      dsimp only [c]
      field_simp [hn_pos.ne']
    rw [hc_div, h1mα_inv]
    simp only [α, alphaOpt_def]
    have h1μγ : 0 < 1 + μ * γ := by positivity
    have hμγ : 0 < μ * γ := mul_pos hμ hγ
    field_simp [h1μγ.ne', hμγ.ne', hμ.ne']
    ring
  have halg : (1 - α)⁻¹ * ((c / (n : ℝ)) * ((n : ℝ) * B ^ 2) + R ^ 2) =
      2 * Real.sqrt n * B * R / μ + R ^ 2 := by
    have h1 : (1 - α)⁻¹ * ((c / (n : ℝ)) * ((n : ℝ) * B ^ 2) + R ^ 2) =
        ((1 - α)⁻¹ * (c / (n : ℝ))) * ((n : ℝ) * B ^ 2) + (1 - α)⁻¹ * R ^ 2 := by ring
    rw [h1, hcoeff_prod, h1mα_inv]
    have hsqn_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    dsimp only [γ]
    calc (R / (B * Real.sqrt n) / μ) * ((n : ℝ) * B ^ 2) +
          (1 + (μ * (R / (B * Real.sqrt n)))⁻¹) * R ^ 2
        = (R / (B * Real.sqrt n) / μ) * ((Real.sqrt n) ^ 2 * B ^ 2) +
            (1 + (μ * (R / (B * Real.sqrt n)))⁻¹) * R ^ 2 := by rw [hsqn_sq]
      _ = 2 * Real.sqrt n * B * R / μ + R ^ 2 := by
            field_simp [hB.ne', hR.ne', hμ.ne', hsqn_pos.ne']
            ring
  calc ∫ ω, ‖psagaSubgradAvg f gx gy γ z₀ K ω - zStar‖ ^ 2 ∂psagaMeasure K n
      ≤ (K : ℝ)⁻¹ * ((1 - α)⁻¹ *
          nonsmoothLyapunov c gStar zStar z₀
            (fun i ↦ Optimization.saddleGradOp (gx i) (gy i) z₀)) := hexp_avg
    _ ≤ (K : ℝ)⁻¹ * ((1 - α)⁻¹ * ((c / (n : ℝ)) * ((n : ℝ) * B ^ 2) + R ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hT0_bound (inv_nonneg.mpr h1mα_pos.le)) (by positivity)
    _ = (K : ℝ)⁻¹ * (2 * Real.sqrt n * B * R / μ + R ^ 2) := by rw [halg]

/-- Corollary of Theorem `\ref{thm:nonsmooth}` directly from `IsSaddlePointOn`: obtains the
zero-sum saddle subgradient decomposition at `(x^*, y^*)` via
`exists_saddleSubdiff_sum_eq_zero_of_isSaddlePointOn` and deduces the `O(1 / K)` ergodic
convergence rate. -/
theorem thm_nonsmooth_of_isSaddlePointOn {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {f : Fin n → H₁ → H₂ → ℝ} {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    {μ B R : ℝ} (hμ : 0 < μ) (hB : 0 < B) (hR : 0 < R)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hcontx : ∀ j y, Continuous (fun x ↦ f j x y))
    (hconty : ∀ j x, Continuous (fun y ↦ f j x y))
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar)
    {z₀ : WithLp 2 (H₁ × H₂)}
    (hB_bound : ∀ i : Fin n, ∀ g ∈
      MonotoneOperator.saddleSubdiff (fun x' y' ↦ (f i x' y' : EReal))
        (WithLp.toLp 2 (xStar, yStar)),
      ‖Optimization.saddleGradOp (gx i) (gy i) z₀ - g‖ ≤ B)
    (hR_bound : ‖z₀ - WithLp.toLp 2 (xStar, yStar)‖ ≤ R) :
    let γ := R / (B * Real.sqrt n)
    ∫ ω, ‖psagaSubgradAvg f gx gy γ z₀ K ω - WithLp.toLp 2 (xStar, yStar)‖ ^ 2
        ∂psagaMeasure K n ≤
      (K : ℝ)⁻¹ * (2 * Real.sqrt n * B * R / μ + R ^ 2) := by
  have hconv0 : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y) :=
    fun j y ↦ strongConvexOn_zero.mp ((hconv j y).mono hμ.le)
  have hconc0 : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y) :=
    fun j x ↦ strongConcaveOn_zero.mp ((hconc j x).mono hμ.le)
  obtain ⟨gStar, hgStar_mem, hgStar_sum⟩ :=
    exists_saddleSubdiff_sum_eq_zero_of_isSaddlePointOn hn hconv0 hconc0 hcontx hconty hsaddle
  exact thm_nonsmooth hn hK hμ hB hR hconv hconc hcontx hconty hgStar_mem hgStar_sum
    (fun i ↦ hB_bound i (gStar i) (hgStar_mem i)) hR_bound

end NonSmoothConvergence

/-! #### Nontrivial Intended-Domain Witness for Non-Smooth Point-SAGA -/

section NonSmoothWitness

/-- Concrete nontrivial 1D non-smooth saddle-point witness for Theorem `\ref{thm:nonsmooth}`:
for `n = 2`, `H₁ = H₂ = ℝ`, `f_0(x, y) = f_1(x, y) = |x| + x^2 / 2 - y^2 / 2` (`μ = 1`),
`z^* = (0, 0)` is a global saddle point with `g_0^* = g_1^* = 0`, `z_0 = (1, 1)` satisfies
`‖z_0 - z^*‖ ≤ √2` and `‖g_i(z_0) - g_i^*‖ ≤ √5`, and for every `K > 0` the ergodic average
converges at rate `K^{-1} (2 √2 √5 √2 + 2)`. -/
theorem exists_nontrivial_nonsmooth_psaga_witness :
    let f : Fin 2 → ℝ → ℝ → ℝ := fun _ x y ↦ |x| + x ^ 2 / 2 - y ^ 2 / 2
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun _ x _ ↦ (if 0 ≤ x then 1 else -1) + x
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun _ _ y ↦ -y
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    let R : ℝ := Real.sqrt 2
    let B : ℝ := Real.sqrt 5
    IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) 0 0 ∧
      (∀ k : ℕ, 0 < k →
        ∫ ω, ‖psagaSubgradAvg f gx gy (R / (B * Real.sqrt 2)) z₀ k ω - 0‖ ^ 2
            ∂psagaMeasure k 2 ≤
          (k : ℝ)⁻¹ * (2 * Real.sqrt 2 * B * R / 1 + R ^ 2)) := by
  intro f gx gy z₀ R B
  have hconv : ∀ j y, StrongConvexOn Set.univ 1 (fun x ↦ f j x y) := by
    intro j y
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, f, Real.norm_eq_abs, sq_abs]
    have habs : |a * x₁ + b * x₂| ≤ a * |x₁| + b * |x₂| := by
      calc |a * x₁ + b * x₂|
          ≤ |a * x₁| + |b * x₂| := abs_add_le _ _
        _ = |a| * |x₁| + |b| * |x₂| := by rw [abs_mul, abs_mul]
        _ = a * |x₁| + b * |x₂| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hq : (a * x₁ + b * x₂) ^ 2 / 2 - y ^ 2 / 2 ≤
        a * (x₁ ^ 2 / 2 - y ^ 2 / 2) + b * (x₂ ^ 2 / 2 - y ^ 2 / 2) -
          a * b * (1 / 2 * (x₁ - x₂) ^ 2) := by
      have hid : (a * x₁ + b * x₂) ^ 2 / 2 - y ^ 2 / 2 -
          (a * (x₁ ^ 2 / 2 - y ^ 2 / 2) + b * (x₂ ^ 2 / 2 - y ^ 2 / 2) -
            a * b * (1 / 2 * (x₁ - x₂) ^ 2)) =
          (a + b - 1) * (a * x₁ ^ 2 + b * x₂ ^ 2 + y ^ 2) / 2 := by ring
      have h0 : (a + b - 1) * (a * x₁ ^ 2 + b * x₂ ^ 2 + y ^ 2) / 2 = 0 := by
        rw [hab]
        ring
      linarith
    linarith
  have hconc : ∀ j x, StrongConcaveOn Set.univ 1 (fun y ↦ f j x y) := by
    intro j x
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [Pi.neg_apply, f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hid : -(|x| + x ^ 2 / 2 - (a * y₁ + b * y₂) ^ 2 / 2) -
        (a * -(|x| + x ^ 2 / 2 - y₁ ^ 2 / 2) + b * -(|x| + x ^ 2 / 2 - y₂ ^ 2 / 2) -
          a * b * (1 / 2 * (y₁ - y₂) ^ 2)) =
        (a + b - 1) * (a * y₁ ^ 2 + b * y₂ ^ 2 + 2 * |x| + x ^ 2) / 2 := by ring
    have h0 : (a + b - 1) * (a * y₁ ^ 2 + b * y₂ ^ 2 + 2 * |x| + x ^ 2) / 2 = 0 := by
      rw [hab]
      ring
    linarith
  have hcontx : ∀ j y, Continuous (fun x ↦ f j x y) := fun _ _ ↦ by fun_prop
  have hconty : ∀ j x, Continuous (fun y ↦ f j x y) := fun _ _ ↦ by fun_prop
  have hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) 0 0 := by
    rw [isSaddlePointOn_univ_iff, isMinOn_univ_iff, isMaxOn_univ_iff]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [saddleAvgObj_apply, Fin.sum_univ_two, f]
      nlinarith [abs_nonneg x, sq_nonneg x]
    · simp only [saddleAvgObj_apply, Fin.sum_univ_two, f]
      nlinarith [sq_nonneg y]
  have hgStar_mem : ∀ i : Fin 2, (0 : WithLp 2 (ℝ × ℝ)) ∈
      MonotoneOperator.saddleSubdiff (fun x' y' ↦ (f i x' y' : EReal))
        (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) := by
    intro i
    rw [MonotoneOperator.mem_saddleSubdiff_iff]
    refine ⟨?_, ?_⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      simp only [f, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, sub_self, WithLp.ofLp_zero, Prod.fst_zero, innerₗ_apply_apply,
        inner_zero_right]
      nlinarith [abs_nonneg x', sq_nonneg x']
    · have heq : (fun y' : ℝ ↦ -(f i (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))).ofLp.1 y' : EReal)) =
          fun y' ↦ ((-f i 0 y' : ℝ) : EReal) := by
        ext y'; simp
      rw [heq, TauCeti.mem_subdifferential_coe_iff]
      intro y'
      simp only [f, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, sub_self, neg_zero, WithLp.ofLp_zero, Prod.snd_zero, innerₗ_apply_apply,
        inner_zero_right]
      nlinarith [sq_nonneg y']
  have hB_bound : ∀ i : Fin 2,
      ‖Optimization.saddleGradOp (gx i) (gy i) z₀ - (0 : WithLp 2 (ℝ × ℝ))‖ ≤ B := by
    intro i
    rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5),
      WithLp.prod_norm_sq_eq_of_L2, Real.sq_sqrt (by norm_num)]
    simp only [z₀, gx, gy, Optimization.saddleGradOp_fst, Optimization.saddleGradOp_snd]
    norm_num
  have hR_bound : ‖z₀ - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ ≤ R := by
    have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = (0 : WithLp 2 (ℝ × ℝ)) := rfl
    rw [hz0, sub_zero, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2),
      WithLp.prod_norm_sq_eq_of_L2, Real.sq_sqrt (by norm_num)]
    simp only [z₀]
    norm_num
  refine ⟨hsaddle, fun k hk ↦ ?_⟩
  have hthm := thm_nonsmooth (n := 2) (by norm_num) hk zero_lt_one
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    hconv hconc hcontx hconty hgStar_mem (by simp) hB_bound hR_bound
  dsimp only at hthm
  have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = (0 : WithLp 2 (ℝ × ℝ)) := rfl
  rw [hz0] at hthm
  simpa only [Nat.cast_ofNat] using hthm

end NonSmoothWitness

end NonSmoothPSAGA

end Papers.arxiv_1909_06946

end

end
