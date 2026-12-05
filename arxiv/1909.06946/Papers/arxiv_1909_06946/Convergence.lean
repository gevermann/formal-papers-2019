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

public import Papers.arxiv_1909_06946.Defs
public import PaperLib.Optimization.MonotoneOperator.Yosida

import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Point-SAGA for Saddle-Point Problems: Monotonicity, Cocoercivity, and Linear Convergence

Formalizes Sections 2–4 and Appendices A–E of Luo, Chen, Li, Xie, and Zhang (`arXiv:1909.06946v1`):

1. **Lemma 1**: Strong monotonicity of `saddleSubdiff` (nonsmooth case)
   and `saddleGradOp` (smooth case) for separately `μ`-strongly convex and `μ`-strongly concave
   functions (`saddleSubdiff_isSetStronglyMonotone`, `saddleGradOp_isStronglyMonotoneOperator`).
2. **Lemma 2**: `(1 + μ * γ)`-cocoercivity / strengthened firm
   non-expansiveness of `saddleProx` in both nonsmooth and smooth settings (`saddleProx_nonexp`,
   `saddleProx_nonexp_smooth`).
3. **Theorem 1**: Strengthening firm non-expansiveness of the saddle-point
   gradient operator evaluated at `saddleProx` with factor `γ * (1 + μ / (L ^ 2 * γ))`
   (`saddleGradOp_saddleProx_strengthened_firm_nonexp`,
   `saddleGrad_saddleProx_cocoercive_of_nonexp`).
4. **Algorithm 1 Iteration Identity (`\eqref{iter:PSAGA}`) and Gradient-Table Update**:
   Exact equivalence between Steps `\ref{update:p}`–`\ref{update:xy}` and equation
   `\eqref{iter:PSAGA}` (`psagaStep_iter_eq`), the corrected gradient-table update formula
   (`psaga_table_grad_eq`), and an explicit counterexample to `psaga.tex:267-268`.
5. **Unified One-Step Lyapunov Bound, Theorem 2, Corollary 1, and Complexity Bound**: Abstract
single-step variance-reduced Lyapunov
   inequality (`psaga_one_step_abstract`), conditional and full expectation linear contraction
   `E[T^{k+1}] ≤ α T^k` (`thm_main_cond`, `thm_main`), iterate squared-distance decay
   (`cor_main`), iteration complexity `k ≥ (n + κ * √n) * log((c * L^2 + 1) * R^2 / ε)`
   (`psaga_iteration_complexity`), and a nontrivial quadratic saddle-point witness.

## Main declarations

- `Papers.arxiv_1909_06946.saddleSubdiff_isSetStronglyMonotone`,
  `Papers.arxiv_1909_06946.saddleGradOp_isStronglyMonotoneOperator`.
- `Papers.arxiv_1909_06946.saddleProx_nonexp`,
  `Papers.arxiv_1909_06946.saddleProx_nonexp_smooth`.
- `Papers.arxiv_1909_06946.saddleGradOp_saddleProx_strengthened_firm_nonexp`,
  `Papers.arxiv_1909_06946.saddleGrad_saddleProx_cocoercive_of_nonexp`.
- `Papers.arxiv_1909_06946.psagaStep_iter_eq`,
  `Papers.arxiv_1909_06946.psaga_table_grad_eq`,
  `Papers.arxiv_1909_06946.psaga_paper_grad_update_counterexample`.
- `Papers.arxiv_1909_06946.psaga_one_step_abstract`,
  `Papers.arxiv_1909_06946.thm_main_cond`, `Papers.arxiv_1909_06946.thm_main`,
  `Papers.arxiv_1909_06946.cor_main`, `Papers.arxiv_1909_06946.psaga_iteration_complexity`,
  `Papers.arxiv_1909_06946.exists_nontrivial_psaga_convergence_witness`.

## Source correspondence

Corresponds to `psaga.tex` (,
, `\eqref{iter:PSAGA}`, lines 267–268, ,
, , and Section  equations (421)–(429))
and `appendix.tex` (Appendices A–E).

## Formalization Notes

Equations `psaga.tex:267-268` write
`∂_x f_j(x_i^k, y_i^k) = γ⁻¹ (p_j^k - x_j^{k+1})` and
`∂_y f_j(x_i^k, y_i^k) = γ⁻¹ (q_j^k - y_j^{k+1})`, mixing up the evaluation point
`(x^{k+1}, y^{k+1})` (with dummy index `i`) and reversing the sign on the `∂_y` update
(`q_j^k - y^{k+1}` instead of `y^{k+1} - q_j^k`). Proved false on a concrete quadratic saddle in
`psaga_paper_grad_update_counterexample` and repaired in `psaga_table_grad_eq`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_1909_06946

/-! ### Lemma 1 (Monotonicity) and Lemma 2 (Non-expansiveness) -/

section MonotonicityAndNonexp

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma strongConvexOn_add_inner_sub_half_of_mem_subdiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ} {μ : ℝ}
    (hφ : StrongConvexOn Set.univ μ φ) {x₁ x₂ u : E}
    (hu : u ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (φ x : EReal)) x₁) :
    φ x₁ + ⟪u, x₂ - x₁⟫_ℝ + (μ / 2) * ‖x₂ - x₁‖ ^ 2 ≤ φ x₂ := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) φ).mp hu
  have hcont : Continuous (fun t : ℝ ↦
      (1 - t) * ((μ / 2) * ‖x₂ - x₁‖ ^ 2) + ⟪u, x₂ - x₁⟫_ℝ) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦
      (1 - t) * ((μ / 2) * ‖x₂ - x₁‖ ^ 2) + ⟪u, x₂ - x₁⟫_ℝ)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((μ / 2) * ‖x₂ - x₁‖ ^ 2 + ⟪u, x₂ - x₁⟫_ℝ)) := by
    simpa using (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have hle : (μ / 2) * ‖x₂ - x₁‖ ^ 2 + ⟪u, x₂ - x₁⟫_ℝ ≤ φ x₂ - φ x₁ := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1 := hsub ((1 - t) • x₁ + t • x₂)
    have hpt : ((1 - t) • x₁ + t • x₂) - x₁ = t • (x₂ - x₁) := by module
    rw [hpt, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at h1
    have hcv := hφ.2 (mem_univ x₁) (mem_univ x₂) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x₁ x₂] at hcv
    have hmul : t * ((1 - t) * ((μ / 2) * ‖x₂ - x₁‖ ^ 2) + ⟪u, x₂ - x₁⟫_ℝ) ≤
        t * (φ x₂ - φ x₁) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht.1
  linarith

/-- Nonsmooth Lemma 1: if `f` is `μ`-strongly convex in `x` and
`μ`-strongly concave in `y` (`μ ∈ ℝ`), then `MonotoneOperator.saddleSubdiff f` is `μ`-strongly
monotone (`MonotoneOperator.IsSetStronglyMonotone`). -/
theorem saddleSubdiff_isSetStronglyMonotone {f : H₁ → H₂ → ℝ} {μ : ℝ}
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μ (fun y ↦ f x y)) :
    MonotoneOperator.IsSetStronglyMonotone μ
      (MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal))) := by
  intro z₁ z₂ q₁ q₂ hq₁ hq₂
  rw [MonotoneOperator.mem_saddleSubdiff_iff] at hq₁ hq₂
  have hx1 := strongConvexOn_add_inner_sub_half_of_mem_subdiff (hconv z₁.snd) hq₁.1 (x₂ := z₂.fst)
  have hx2 := strongConvexOn_add_inner_sub_half_of_mem_subdiff (hconv z₂.snd) hq₂.1 (x₂ := z₁.fst)
  have heq_neg₁ :
      (fun y : H₂ ↦ -(f z₁.ofLp.1 y : EReal)) = fun y ↦ ((-f z₁.ofLp.1 y : ℝ) : EReal) := by
    ext y; simp
  have heq_neg₂ :
      (fun y : H₂ ↦ -(f z₂.ofLp.1 y : EReal)) = fun y ↦ ((-f z₂.ofLp.1 y : ℝ) : EReal) := by
    ext y; simp
  have hq₁_snd := hq₁.2
  have hq₂_snd := hq₂.2
  rw [heq_neg₁] at hq₁_snd
  rw [heq_neg₂] at hq₂_snd
  have hy1 := strongConvexOn_add_inner_sub_half_of_mem_subdiff (hconc z₁.fst).neg hq₁_snd
    (x₂ := z₂.snd)
  have hy2 := strongConvexOn_add_inner_sub_half_of_mem_subdiff (hconc z₂.fst).neg hq₂_snd
    (x₂ := z₁.snd)
  simp only [Pi.neg_apply] at hx1 hx2 hy1 hy2
  rw [show z₂.fst - z₁.ofLp.1 = -(z₁.fst - z₂.fst) by abel, inner_neg_right,
    norm_neg] at hx1
  rw [show z₂.snd - z₁.ofLp.2 = -(z₁.snd - z₂.snd) by abel, inner_neg_right,
    norm_neg] at hy1
  change f z₁.fst z₁.snd + -⟪q₁.ofLp.1, z₁.fst - z₂.fst⟫_ℝ +
      μ / 2 * ‖z₁.fst - z₂.fst‖ ^ 2 ≤ f z₂.fst z₁.snd at hx1
  change f z₂.fst z₂.snd + ⟪q₂.ofLp.1, z₁.fst - z₂.fst⟫_ℝ +
      μ / 2 * ‖z₁.fst - z₂.fst‖ ^ 2 ≤ f z₁.fst z₂.snd at hx2
  change -f z₁.fst z₁.snd + -⟪q₁.ofLp.2, z₁.snd - z₂.snd⟫_ℝ +
      μ / 2 * ‖z₁.snd - z₂.snd‖ ^ 2 ≤ -f z₁.fst z₂.snd at hy1
  change -f z₂.fst z₂.snd + ⟪q₂.ofLp.2, z₁.snd - z₂.snd⟫_ℝ +
      μ / 2 * ‖z₁.snd - z₂.snd‖ ^ 2 ≤ -f z₂.fst z₁.snd at hy2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  change μ * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) ≤
    ⟪z₁.fst - z₂.fst, q₁.ofLp.1 - q₂.ofLp.1⟫_ℝ + ⟪z₁.snd - z₂.snd, q₁.ofLp.2 - q₂.ofLp.2⟫_ℝ
  rw [real_inner_comm (q₁.ofLp.1 - q₂.ofLp.1) (z₁.fst - z₂.fst),
    real_inner_comm (q₁.ofLp.2 - q₂.ofLp.2) (z₁.snd - z₂.snd),
    inner_sub_left, inner_sub_left]
  linarith

/-- Smooth Lemma 1: if `f` has partial gradients `gx, gy` and is
`μ`-strongly convex in `x` and `μ`-strongly concave in `y`, then `saddleGradOp gx gy` is
`μ`-strongly monotone (`IsStronglyMonotoneOperator μ (saddleGradOp gx gy)`). -/
theorem saddleGradOp_isStronglyMonotoneOperator [CompleteSpace H₁] [CompleteSpace H₂]
    {f : H₁ → H₂ → ℝ} {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂} {μ : ℝ}
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y) :
    IsStronglyMonotoneOperator μ (Optimization.saddleGradOp gx gy) := by
  rw [isStronglyMonotoneOperator_iff]
  intro z₁ z₂
  have h1 := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (hconv z₁.snd).neg (mem_univ z₁.fst) (mem_univ z₂.fst)
    (by
      have hn := (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgx z₁.fst z₁.snd)).neg
      rwa [← map_neg] at hn)
  have h2 := Optimization.le_add_inner_sub_half_of_strongConcaveOn
    (hconv z₂.snd).neg (mem_univ z₂.fst) (mem_univ z₁.fst)
    (by
      have hn := (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgx z₂.fst z₂.snd)).neg
      rwa [← map_neg] at hn)
  have h3 := Optimization.le_add_inner_sub_half_of_strongConcaveOn (hconc z₁.fst)
    (mem_univ z₁.snd) (mem_univ z₂.snd)
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy z₁.fst z₁.snd))
  have h4 := Optimization.le_add_inner_sub_half_of_strongConcaveOn (hconc z₂.fst)
    (mem_univ z₂.snd) (mem_univ z₁.snd)
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy z₂.fst z₂.snd))
  dsimp only [Pi.neg_apply] at h1 h2
  simp only [inner_neg_left] at h1 h2
  rw [norm_sub_rev z₂.fst z₁.fst, show z₂.fst - z₁.fst = -(z₁.fst - z₂.fst) by abel,
    inner_neg_right] at h1
  rw [norm_sub_rev z₂.snd z₁.snd, show z₂.snd - z₁.snd = -(z₁.snd - z₂.snd) by abel,
    inner_neg_right] at h3
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  change μ * (‖(z₁ - z₂).fst‖ ^ 2 + ‖(z₁ - z₂).snd‖ ^ 2) ≤
    ⟪(Optimization.saddleGradOp gx gy z₁ - Optimization.saddleGradOp gx gy z₂).fst,
      (z₁ - z₂).fst⟫_ℝ +
    ⟪(Optimization.saddleGradOp gx gy z₁ - Optimization.saddleGradOp gx gy z₂).snd,
      (z₁ - z₂).snd⟫_ℝ
  simp only [WithLp.sub_fst, WithLp.sub_snd, Optimization.saddleGradOp_fst,
    Optimization.saddleGradOp_snd]
  rw [inner_sub_left, neg_sub_neg, inner_sub_left]
  linarith

/-- Nonsmooth Lemma 2: for separately `μ`-strongly convex-concave `f`
with `0 < γ` and `0 ≤ μ`, `saddleProx f γ` is `(1 + μ * γ)`-cocoercive (`IsCocoercive`), i.e.,
`(1 + μ * γ) * ‖u₁ - u₂‖ ^ 2 ≤ ⟪z₁ - z₂, u₁ - u₂⟫_ℝ` where `uᵢ = saddleProx f γ zᵢ`. -/
theorem saddleProx_nonexp [CompleteSpace H₁] [CompleteSpace H₂] {f : H₁ → H₂ → ℝ} {μ γ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 < γ)
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hlsc : ∀ y : H₂, LowerSemicontinuous (fun x ↦ f x y))
    (husc : ∀ x : H₁, UpperSemicontinuous (fun y ↦ f x y))
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    (1 + μ * γ) * ‖saddleProx f γ z₁ - saddleProx f γ z₂‖ ^ 2 ≤
      ⟪z₁ - z₂, saddleProx f γ z₁ - saddleProx f γ z₂⟫_ℝ := by
  have hconv0 : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y) := fun y ↦
    strongConvexOn_zero.mp ((hconv y).mono hμ)
  have hconc0 : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y) := fun x ↦
    strongConcaveOn_zero.mp ((hconc x).mono hμ)
  have hmax : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal))) :=
    MonotoneOperator.isMaximalMonotone_saddleSubdiff_of_real hconv0 hconc0 hlsc husc
  have hsm := saddleSubdiff_isSetStronglyMonotone hconv hconc
  have hcoc := (hmax.isSetStronglyMonotone_iff_isCocoercive_resolvent hγ).mp hsm
  have hineq := (isCocoercive_iff.mp hcoc) z₁ z₂
  rw [real_inner_comm] at hineq
  simpa only [saddleProx_def, mul_comm μ γ] using hineq

/-- Smooth Lemma 2: if `f` has partial gradients `gx, gy`, is `μ`-strongly
convex-concave (`0 ≤ μ`), and `0 < γ`, then
`(1 + μ * γ) * ‖saddleProx f γ z₁ - saddleProx f γ z₂‖ ^ 2 ≤ ⟪z₁ - z₂, u₁ - u₂⟫_ℝ`. -/
theorem saddleProx_nonexp_smooth [CompleteSpace H₁] [CompleteSpace H₂] {f : H₁ → H₂ → ℝ}
    {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂} {μ γ : ℝ} (hμ : 0 ≤ μ) (hγ : 0 < γ)
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    (1 + μ * γ) * ‖saddleProx f γ z₁ - saddleProx f γ z₂‖ ^ 2 ≤
      ⟪z₁ - z₂, saddleProx f γ z₁ - saddleProx f γ z₂⟫_ℝ := by
  have hconv0 : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y) := fun y ↦
    strongConvexOn_zero.mp ((hconv y).mono hμ)
  have hconc0 : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y) := fun x ↦
    strongConcaveOn_zero.mp ((hconc x).mono hμ)
  set u₁ := saddleProx f γ z₁
  set u₂ := saddleProx f γ z₂
  have hsm := (isStronglyMonotoneOperator_iff.mp
    (saddleGradOp_isStronglyMonotoneOperator hconv hconc hgx hgy)) u₁ u₂
  rw [saddleGradOp_saddleProx_eq hconv0 hconc0 hgx hgy hγ z₁,
    saddleGradOp_saddleProx_eq hconv0 hconc0 hgx hgy hγ z₂] at hsm
  have hdiff : γ⁻¹ • (z₁ - u₁) - γ⁻¹ • (z₂ - u₂) = γ⁻¹ • ((z₁ - z₂) - (u₁ - u₂)) := by
    rw [← smul_sub]
    congr 1
    abel
  rw [hdiff, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hsm
  have hmul := mul_le_mul_of_nonneg_left hsm hγ.le
  have hγ_cancel : γ * (γ⁻¹ * (⟪z₁ - z₂, u₁ - u₂⟫_ℝ - ‖u₁ - u₂‖ ^ 2)) =
      ⟪z₁ - z₂, u₁ - u₂⟫_ℝ - ‖u₁ - u₂‖ ^ 2 := by
    field_simp [hγ.ne']
  linarith

end MonotonicityAndNonexp

/-! ### Theorem 1 (Strengthening Firm Non-Expansiveness) -/

section StrengtheningFirmNonexp

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Theorem 1: Strengthening firm non-expansiveness of `saddleGradOp`
evaluated at `saddleProx`. Under separate `μ`-strong convex-concavity (`0 ≤ μ`) and
`L`-Lipschitzness of `saddleGradOp gx gy` (`0 < L`), for any `0 < γ` and `z₁ z₂`,
`γ * (1 + μ / (L ^ 2 * γ)) * ‖g(u₁) - g(u₂)‖^2 ≤ ⟪g(u₁) - g(u₂), z₁ - z₂⟫_ℝ` where
`uᵢ = saddleProx f γ zᵢ`. -/
theorem saddleGradOp_saddleProx_strengthened_firm_nonexp {f : H₁ → H₂ → ℝ}
    {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂} {μ L γ : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hγ : 0 < γ)
    (hconv : ∀ y : H₂, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y)
    (hlip : ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖Optimization.saddleGradOp gx gy z₁ - Optimization.saddleGradOp gx gy z₂‖ ≤ L * ‖z₁ - z₂‖)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    γ * (1 + μ / (L ^ 2 * γ)) *
        ‖Optimization.saddleGradOp gx gy (saddleProx f γ z₁) -
          Optimization.saddleGradOp gx gy (saddleProx f γ z₂)‖ ^ 2 ≤
      ⟪Optimization.saddleGradOp gx gy (saddleProx f γ z₁) -
        Optimization.saddleGradOp gx gy (saddleProx f γ z₂), z₁ - z₂⟫_ℝ := by
  have hconv0 : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y) := fun y ↦
    strongConvexOn_zero.mp ((hconv y).mono hμ)
  have hconc0 : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y) := fun x ↦
    strongConcaveOn_zero.mp ((hconc x).mono hμ)
  set g := Optimization.saddleGradOp gx gy
  set u₁ := saddleProx f γ z₁
  set u₂ := saddleProx f γ z₂
  have hgu₁ : g u₁ = γ⁻¹ • (z₁ - u₁) := saddleGradOp_saddleProx_eq hconv0 hconc0 hgx hgy hγ z₁
  have hgu₂ : g u₂ = γ⁻¹ • (z₂ - u₂) := saddleGradOp_saddleProx_eq hconv0 hconc0 hgx hgy hγ z₂
  have hdiff_g : g u₁ - g u₂ = γ⁻¹ • ((z₁ - z₂) - (u₁ - u₂)) := by
    rw [hgu₁, hgu₂, ← smul_sub]
    congr 1
    abel
  have hnorm_g_sq : ‖g u₁ - g u₂‖ ^ 2 =
      (γ ^ 2)⁻¹ * (‖z₁ - z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2) := by
    rw [hdiff_g, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ).le, mul_pow, inv_pow,
      norm_sub_sq_real]
  have hcoco2 : (γ ^ 2)⁻¹ * (‖z₁ - z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2) ≤
      L ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
    rw [← hnorm_g_sq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip u₁ u₂) 2
    rwa [mul_pow] at hsq
  have hcoco4 : -‖z₁ - z₂‖ ^ 2 ≥
      -2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + (1 - γ ^ 2 * L ^ 2) * ‖u₁ - u₂‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcoco2 (sq_nonneg γ)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hγ.ne'), one_mul] at hmul
    linarith
  have hnonexp : (1 + μ * γ) * ‖u₁ - u₂‖ ^ 2 ≤ ⟪z₁ - z₂, u₁ - u₂⟫_ℝ :=
    saddleProx_nonexp_smooth hμ hγ hconv hconc hgx hgy z₁ z₂
  have hL2γ : 0 < L ^ 2 * γ := by positivity
  have hμ_nn : 0 ≤ μ / (L ^ 2 * γ) := div_nonneg hμ hL2γ.le
  have hcoco1 : (1 + μ / (L ^ 2 * γ)) * ‖u₁ - u₂‖ ^ 2 ≤
      (1 + 2 * μ / (L ^ 2 * γ)) * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ - (μ / (L ^ 2 * γ)) * ‖z₁ - z₂‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcoco4 hμ_nn
    have hmul_cancel : μ / (L ^ 2 * γ) * (1 - γ ^ 2 * L ^ 2) = μ / (L ^ 2 * γ) - μ * γ := by
      field_simp [hL.ne', hγ.ne']
    have h2 : (μ / (L ^ 2 * γ)) * (-‖z₁ - z₂‖ ^ 2) ≥
        -(2 * μ / (L ^ 2 * γ)) * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ +
          (μ / (L ^ 2 * γ) - μ * γ) * ‖u₁ - u₂‖ ^ 2 := by
      have hmul_dist : (μ / (L ^ 2 * γ)) *
          (-2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + (1 - γ ^ 2 * L ^ 2) * ‖u₁ - u₂‖ ^ 2) =
          -(2 * μ / (L ^ 2 * γ)) * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ +
            (μ / (L ^ 2 * γ) - μ * γ) * ‖u₁ - u₂‖ ^ 2 := by
        calc (μ / (L ^ 2 * γ)) *
              (-2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + (1 - γ ^ 2 * L ^ 2) * ‖u₁ - u₂‖ ^ 2)
            = -(2 * μ / (L ^ 2 * γ)) * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ +
                (μ / (L ^ 2 * γ) * (1 - γ ^ 2 * L ^ 2)) * ‖u₁ - u₂‖ ^ 2 := by ring
          _ = -(2 * μ / (L ^ 2 * γ)) * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ +
                (μ / (L ^ 2 * γ) - μ * γ) * ‖u₁ - u₂‖ ^ 2 := by rw [hmul_cancel]
      linarith
    linarith [hnonexp, h2]
  have hlhs : ⟪g u₁ - g u₂, z₁ - z₂⟫_ℝ = γ⁻¹ * ‖z₁ - z₂‖ ^ 2 - γ⁻¹ * ⟪u₁ - u₂, z₁ - z₂⟫_ℝ := by
    rw [hdiff_g, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  have hrhs : γ * (1 + μ / (L ^ 2 * γ)) * ‖g u₁ - g u₂‖ ^ 2 =
      γ⁻¹ * (1 + μ / (L ^ 2 * γ)) *
        (‖z₁ - z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2) := by
    rw [hnorm_g_sq]
    field_simp [hγ.ne']
  rw [hlhs, hrhs, real_inner_comm (u₁ - u₂) (z₁ - z₂)]
  have hmul_inv := mul_le_mul_of_nonneg_left hcoco1 (inv_pos.mpr hγ).le
  have hexp_l : γ⁻¹ * ((1 + μ / (L ^ 2 * γ)) * ‖u₁ - u₂‖ ^ 2) =
      γ⁻¹ * (1 + μ / (L ^ 2 * γ)) * ‖u₁ - u₂‖ ^ 2 := by ring
  have hexp_r : γ⁻¹ * ((1 + 2 * μ / (L ^ 2 * γ)) * ⟪u₁ - u₂, z₁ - z₂⟫_ℝ -
      (μ / (L ^ 2 * γ)) * ‖z₁ - z₂‖ ^ 2) =
      γ⁻¹ * (1 + 2 * μ / (L ^ 2 * γ)) * ⟪u₁ - u₂, z₁ - z₂⟫_ℝ -
        γ⁻¹ * (μ / (L ^ 2 * γ)) * ‖z₁ - z₂‖ ^ 2 := by ring
  have h_ident : γ⁻¹ * (1 + μ / (L ^ 2 * γ)) *
      (‖z₁ - z₂‖ ^ 2 - 2 * ⟪u₁ - u₂, z₁ - z₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2) =
      (γ⁻¹ * ‖z₁ - z₂‖ ^ 2 - γ⁻¹ * ⟪u₁ - u₂, z₁ - z₂⟫_ℝ) +
        (γ⁻¹ * (1 + μ / (L ^ 2 * γ)) * ‖u₁ - u₂‖ ^ 2 -
          (γ⁻¹ * (1 + 2 * μ / (L ^ 2 * γ)) * ⟪u₁ - u₂, z₁ - z₂⟫_ℝ -
            γ⁻¹ * (μ / (L ^ 2 * γ)) * ‖z₁ - z₂‖ ^ 2)) := by ring
  rw [real_inner_comm (u₁ - u₂) (z₁ - z₂), hexp_l, hexp_r] at hmul_inv
  linarith

/-- Nonsmooth non-expansiveness corollary of Lemma `\ref{lem:nonexp}` written on
`g(u) = γ⁻¹(z - u)`: `γ * ‖g(u₁) - g(u₂)‖^2 ≤ ⟪g(u₁) - g(u₂), z₁ - z₂⟫_ℝ` for any
`(1 + μ * γ)`-cocoercive map `u ↦ saddleProx f γ z` (`0 ≤ μ`, `0 < γ`). -/
theorem saddleGrad_saddleProx_cocoercive_of_nonexp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u₁ u₂ z₁ z₂ : H} {μ γ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 < γ)
    (hnonexp : (1 + μ * γ) * ‖u₁ - u₂‖ ^ 2 ≤ ⟪z₁ - z₂, u₁ - u₂⟫_ℝ) :
    γ * ‖γ⁻¹ • (z₁ - u₁) - γ⁻¹ • (z₂ - u₂)‖ ^ 2 ≤
      ⟪γ⁻¹ • (z₁ - u₁) - γ⁻¹ • (z₂ - u₂), z₁ - z₂⟫_ℝ := by
  have hdiff : γ⁻¹ • (z₁ - u₁) - γ⁻¹ • (z₂ - u₂) = γ⁻¹ • ((z₁ - z₂) - (u₁ - u₂)) := by
    rw [← smul_sub]
    congr 1
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ).le, mul_pow, inv_pow,
    norm_sub_sq_real, real_inner_smul_left]
  conv_rhs => rw [inner_sub_left]
  have hnn : ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, z₁ - z₂⟫_ℝ := by
    have h0 : 0 ≤ μ * γ * ‖u₁ - u₂‖ ^ 2 := mul_nonneg (mul_nonneg hμ hγ.le) (sq_nonneg _)
    rw [real_inner_comm]
    linarith
  have hnorm_equiv : γ * ((γ ^ 2)⁻¹ * (‖z₁ - z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2)) =
      γ⁻¹ * (‖z₁ - z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, u₁ - u₂⟫_ℝ + ‖u₁ - u₂‖ ^ 2) := by
    field_simp [hγ.ne']
  rw [hnorm_equiv, real_inner_comm (u₁ - u₂) (z₁ - z₂), real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hγ).le

end StrengtheningFirmNonexp

/-! ### Iteration Equivalence (eq: iter:PSAGA) and Gradient-Table Update -/

section IterationAndErratum

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Equivalence between Steps `\ref{update:p}`–`\ref{update:xy}` of Algorithm `\ref{alg:PSAGA}`
and equation `\eqref{iter:PSAGA}`:
`z^{k+1} = z^k - γ (g_j(z^{k+1}) - g_j(z_j^k) + n⁻¹ ∑_i g_i(z_i^k))`. -/
theorem psagaStep_iter_eq {n : ℕ} {f : Fin n → H₁ → H₂ → ℝ}
    {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    (hconv : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y))
    (hconc : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    {γ : ℝ} (hγ : 0 < γ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂))
    (j : Fin n) :
    let g := fun i ↦ Optimization.saddleGradOp (gx i) (gy i)
    let zNext := (psagaStep f gx gy γ zCurr table j).1
    zNext = zCurr - γ • (g j zNext - g j (table j) + (n : ℝ)⁻¹ • ∑ i : Fin n, g i (table i)) := by
  intro g zNext
  have hzNext_def : zNext = saddleProx (f j) γ (psagaZeta gx gy γ zCurr table j) := by
    dsimp only [zNext]
    rw [psagaStep_def]
  have hz : zNext + γ • g j zNext = psagaZeta gx gy γ zCurr table j :=
    (saddleProx_eq_iff_saddleGradOp (hconv j) (hconc j) (hgx j) (hgy j) hγ).mp hzNext_def
  rw [psagaZeta_def] at hz
  dsimp only at hz
  calc zNext = (zNext + γ • g j zNext) - γ • g j zNext := (add_sub_cancel_right _ _).symm
    _ = (zCurr + γ • (g j (table j) - (n : ℝ)⁻¹ • ∑ i : Fin n, g i (table i))) - γ • g j zNext := by
          rw [hz]
    _ = zCurr - γ • (g j zNext - g j (table j) + (n : ℝ)⁻¹ • ∑ i : Fin n, g i (table i)) := by
          rw [smul_add, smul_sub, smul_sub]
          abel

/-- Corrected gradient-table update formula corresponding to `psaga.tex:267-268`: evaluating at the
newly accepted point `(x^{k+1}, y^{k+1})` gives
`∂_x f_j(x^{k+1}, y^{k+1}) = γ⁻¹ (p_j^k - x^{k+1})` and
`∂_y f_j(x^{k+1}, y^{k+1}) = γ⁻¹ (y^{k+1} - q_j^k)`. -/
theorem psaga_table_grad_eq {n : ℕ} {f : Fin n → H₁ → H₂ → ℝ}
    {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂}
    (hconv : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y))
    (hconc : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    {γ : ℝ} (hγ : 0 < γ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂))
    (j : Fin n) :
    let ζ := psagaZeta gx gy γ zCurr table j
    let zNext := (psagaStep f gx gy γ zCurr table j).1
    gx j zNext.fst zNext.snd = γ⁻¹ • (ζ.fst - zNext.fst) ∧
      gy j zNext.fst zNext.snd = γ⁻¹ • (zNext.snd - ζ.snd) := by
  intro ζ zNext
  have hzNext_def : saddleProx (f j) γ ζ = zNext := by
    dsimp only [zNext, ζ]
    rw [psagaStep_def]
  have hgrad := saddleGradOp_saddleProx_eq (hconv j) (hconc j) (hgx j) (hgy j) hγ ζ
  rw [hzNext_def] at hgrad
  have h1 := congrArg WithLp.fst hgrad
  have h2 := congrArg WithLp.snd hgrad
  simp only [Optimization.saddleGradOp_fst, Optimization.saddleGradOp_snd, WithLp.smul_fst,
    WithLp.smul_snd, WithLp.sub_fst, WithLp.sub_snd] at h1 h2
  refine ⟨h1, ?_⟩
  calc gy j zNext.fst zNext.snd = -(-gy j zNext.fst zNext.snd) := (neg_neg _).symm
    _ = -(γ⁻¹ • (ζ.snd - zNext.snd)) := by rw [h2]
    _ = γ⁻¹ • (zNext.snd - ζ.snd) := by rw [← smul_neg, neg_sub]

end IterationAndErratum

section ErratumCounterexample

/-- Concrete counterexample to equations `psaga.tex:267-268`: for `n = 1`, `H₁ = H₂ = ℝ`,
`f₀(x, y) = x^2 / 2 - y^2 / 2`, `γ = 1`, and `z⁰ = (0, 2)` (`p₀⁰ = 0`, `q₀⁰ = 2`), Algorithm 1
produces `(x¹, y¹) = (0, 1)` with `∂_x f₀(x¹, y¹) = 0`, `∂_y f₀(x¹, y¹) = -1`, violating the
printed `∂_y` sign `γ⁻¹ (q₀⁰ - y¹) = +1` (as well as evaluating at `(x⁰, y⁰)` where
`∂_y f₀(x⁰, y⁰) = -2 ≠ +1`). Conversely, the corrected formula `γ⁻¹ (y¹ - q₀⁰) = 1 - 2 = -1`
holds. -/
theorem psaga_paper_grad_update_counterexample :
    let f : Fin 1 → ℝ → ℝ → ℝ := fun _ x y ↦ x ^ 2 / 2 - y ^ 2 / 2
    let gx : Fin 1 → ℝ → ℝ → ℝ := fun _ x _ ↦ x
    let gy : Fin 1 → ℝ → ℝ → ℝ := fun _ _ y ↦ -y
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 2)
    let table : Fin 1 → WithLp 2 (ℝ × ℝ) := fun _ ↦ z₀
    let ζ := psagaZeta gx gy 1 z₀ table 0
    let zNext := (psagaStep f gx gy 1 z₀ table 0).1
    (∀ y, StrongConvexOn Set.univ 1 (fun x ↦ f 0 x y)) ∧
      (∀ x, StrongConcaveOn Set.univ 1 (fun y ↦ f 0 x y)) ∧
      (∀ x y, HasGradientAt (fun x' ↦ f 0 x' y) (gx 0 x y) x) ∧
      (∀ x y, HasGradientAt (fun y' ↦ f 0 x y') (gy 0 x y) y) ∧
      zNext = WithLp.toLp 2 (0, 1) ∧
      gy 0 zNext.fst zNext.snd ≠ (1 : ℝ)⁻¹ • (ζ.snd - zNext.snd) ∧
      gy 0 z₀.fst z₀.snd ≠ (1 : ℝ)⁻¹ • (ζ.snd - zNext.snd) ∧
      gy 0 zNext.fst zNext.snd = (1 : ℝ)⁻¹ • (zNext.snd - ζ.snd) := by
  intro f gx gy z₀ table ζ zNext
  have hgx : ∀ x y, HasGradientAt (fun x' ↦ f 0 x' y) (gx 0 x y) x := by
    intro x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 / 2 - y ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).sub_const (y ^ 2 / 2)
    refine hd.hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp [gx]
  have hgy : ∀ x y, HasGradientAt (fun y' ↦ f 0 x y') (gy 0 x y) y := by
    intro x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hd : HasDerivAt (fun y' : ℝ ↦ x ^ 2 / 2 - y' ^ 2 / 2) (-y) y := by
      have h1 : HasDerivAt (fun y' : ℝ ↦ x ^ 2 / 2 - y' ^ 2 / 2) (0 - 2 * y ^ 1 / 2) y :=
        (hasDerivAt_const y (x ^ 2 / 2)).sub ((hasDerivAt_pow 2 y).div_const 2)
      convert h1 using 1
      ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp [gy]
  have hconv1 : ∀ y, StrongConvexOn Set.univ 1 (fun x ↦ f 0 x y) := by
    intro y
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt
      (f' := fun x ↦ innerSL ℝ (gx 0 x y)) convex_univ
      (fun x _ ↦
        (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgx x y)).hasFDerivWithinAt)]
    intro x _ y' _
    simp [gx]
    linarith
  have hconc1 : ∀ x, StrongConcaveOn Set.univ 1 (fun y ↦ f 0 x y) := by
    intro x
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg,
      strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt
        (f' := fun y ↦ innerSL ℝ (-gy 0 x y)) convex_univ]
    · intro y₁ _ y₂ _
      simp [gy]
      linarith
    · intro y _
      have hn : HasFDerivAt (fun y' : ℝ ↦ -f 0 x y') (-innerSL ℝ (gy 0 x y)) y :=
        (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy x y)).neg
      rw [← map_neg] at hn
      exact hn.hasFDerivWithinAt
  have hζ : ζ = z₀ := by
    dsimp only [ζ]
    rw [psagaZeta_def]
    simp [table]
  have hconv0 : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f 0 x y) :=
    fun y ↦ strongConvexOn_zero.mp ((hconv1 y).mono zero_le_one)
  have hconc0 : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f 0 x y) :=
    fun x ↦ strongConcaveOn_zero.mp ((hconc1 x).mono zero_le_one)
  have hzNext_eq : saddleProx (f 0) 1 z₀ = WithLp.toLp 2 (0, 1) := by
    symm
    rw [saddleProx_eq_iff_saddleGradOp hconv0 hconc0 hgx hgy zero_lt_one]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [z₀, gx]
    · simp [z₀, gy]; norm_num
  have hzNext : zNext = WithLp.toLp 2 (0, 1) := by
    have hzStep : zNext = saddleProx (f 0) 1 ζ := by
      dsimp only [zNext, ζ]
      rw [psagaStep_def]
    rw [hzStep, hζ, hzNext_eq]
  refine ⟨hconv1, hconc1, hgx, hgy, hzNext, ?_, ?_, ?_⟩
  · rw [hzNext, hζ]
    simp [gy, z₀]
    norm_num
  · rw [hzNext, hζ]
    simp [gy, z₀]
    norm_num
  · rw [hzNext, hζ]
    simp [gy, z₀]
    norm_num

end ErratumCounterexample

/-! ### Unified One-Step Lyapunov Inequality, Theorem 2, Corollary 1, and Complexity -/

section LyapunovAndMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unified one-step variance-reduced proximal inequality covering both smooth (`η = μ/(L^2*γ)`,
Theorem `\ref{thm:main}`) and nonsmooth (`η = 0`, Theorem `\ref{thm:nonsmooth}`) Point-SAGA.
For `0 < n`, `0 < γ`, any current state `(zCurr, gCurr)`, target `(zStar, gStar)` with
`∑ i, gStar i = 0`, updated states `zNext j` and `gNext j` satisfying `zNext j + γ • gNext j = ζ j`
together with the non-expansive bound `(1 + μ * γ) * ‖zNext j - zStar‖^2 ≤ ⟪ζ j - uStar j,
zNext j - zStar⟫_ℝ` and cocoercivity bound `γ * (1 + η) * ‖gNext j - gStar j‖^2 ≤
⟪gNext j - gStar j, ζ j - uStar j⟫_ℝ`:
`(1 + μ * γ) * n⁻¹ ∑ j, ‖zNext j - zStar‖^2 + γ^2 * (1 + η) * n⁻¹ ∑ j, ‖gNext j - gStar j‖^2`
`≤ ‖zCurr - zStar‖^2 + (γ^2 / n) * ∑ i, ‖gCurr i - gStar i‖^2`. -/
theorem psaga_one_step_abstract {n : ℕ} (hn : 0 < n) {μ γ η : ℝ} (hγ : 0 < γ)
    (zCurr zStar : H) (gCurr gStar gNext zNext : Fin n → H)
    (hopt : ∑ i : Fin n, gStar i = 0)
    (hprox : ∀ j : Fin n,
      zNext j + γ • gNext j = zCurr + γ • (gCurr j - (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i))
    (hnonexp : ∀ j : Fin n,
      (1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 ≤
        ⟪(zCurr + γ • (gCurr j - (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i)) - (zStar + γ • gStar j),
          zNext j - zStar⟫_ℝ)
    (hcoco : ∀ j : Fin n,
      γ * (1 + η) * ‖gNext j - gStar j‖ ^ 2 ≤
        ⟪gNext j - gStar j,
          (zCurr + γ • (gCurr j - (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i)) - (zStar + γ • gStar j)⟫_ℝ) :
    (1 + μ * γ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2) +
        γ ^ 2 * (1 + η) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) ≤
      ‖zCurr - zStar‖ ^ 2 + (γ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let avgG : H := (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i
  let d : Fin n → H := fun j ↦ gCurr j - gStar j
  let avgD : H := (n : ℝ)⁻¹ • ∑ i : Fin n, d i
  have havgD : avgD = avgG := by
    simp only [avgD, d, Finset.sum_sub_distrib, hopt, sub_zero, avgG]
  let ζ : Fin n → H := fun j ↦ zCurr + γ • (gCurr j - avgG)
  let uStar : Fin n → H := fun j ↦ zStar + γ • gStar j
  have hζ_sub_u : ∀ j, ζ j - uStar j = (zCurr - zStar) + γ • (d j - avgD) := by
    intro j
    rw [havgD]
    simp only [ζ, uStar, d]
    rw [smul_sub, smul_sub, smul_sub]
    abel
  have hsum_d_sub : ∑ j : Fin n, (d j - avgD) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  have hsum_ζ_u : (n : ℝ)⁻¹ • ∑ j : Fin n, (ζ j - uStar j) = zCurr - zStar := by
    have h1 : ∑ j : Fin n, (ζ j - uStar j) =
        ∑ j : Fin n, ((zCurr - zStar) + γ • (d j - avgD)) :=
      Finset.sum_congr rfl fun j _ ↦ hζ_sub_u j
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, hsum_d_sub, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hvar : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j - avgD‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j‖ ^ 2 := by
    have hexp : ∑ j : Fin n, ‖d j - avgD‖ ^ 2 =
        ∑ j : Fin n, ‖d j‖ ^ 2 - (n : ℝ) * ‖avgD‖ ^ 2 := by
      simp_rw [norm_sub_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, ← sum_inner]
      have hsum_d : ∑ j : Fin n, d j = (n : ℝ) • avgD := by
        simp only [avgD, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      rw [hsum_d, real_inner_smul_left, real_inner_self_eq_norm_sq, nsmul_eq_mul]
      ring
    have hle : ∑ j : Fin n, ‖d j - avgD‖ ^ 2 ≤ ∑ j : Fin n, ‖d j‖ ^ 2 := by
      rw [hexp]
      linarith [mul_nonneg hn_pos.le (sq_nonneg ‖avgD‖)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hpoint : ∀ j : Fin n,
      (1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 + γ ^ 2 * (1 + η) * ‖gNext j - gStar j‖ ^ 2 ≤
        ⟪ζ j - uStar j, zCurr - zStar⟫_ℝ + γ * ⟪d j - avgD, ζ j - uStar j⟫_ℝ := by
    intro j
    have h1 := hnonexp j
    have h2 : γ ^ 2 * (1 + η) * ‖gNext j - gStar j‖ ^ 2 ≤
        γ * ⟪gNext j - gStar j, ζ j - uStar j⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left (hcoco j) hγ.le
      linarith
    have hz_split : zNext j - zStar = (zCurr - zStar) + (zNext j - zCurr) := by abel
    have hstep_j : zNext j - zCurr = γ • (d j - avgD) - γ • (gNext j - gStar j) := by
      have hp : zNext j + γ • gNext j = zCurr + γ • (gCurr j - avgG) := hprox j
      have hp2 : zNext j - zCurr = γ • (gCurr j - avgG) - γ • gNext j := by
        calc zNext j - zCurr = (zNext j + γ • gNext j) - zCurr - γ • gNext j := by abel
          _ = (zCurr + γ • (gCurr j - avgG)) - zCurr - γ • gNext j := by rw [hp]
          _ = γ • (gCurr j - avgG) - γ • gNext j := by abel
      rw [hp2, havgD]
      simp only [d, smul_sub]
      abel
    have h3 : ⟪ζ j - uStar j, zNext j - zStar⟫_ℝ =
        ⟪ζ j - uStar j, zCurr - zStar⟫_ℝ +
          γ * ⟪d j - avgD, ζ j - uStar j⟫_ℝ -
          γ * ⟪gNext j - gStar j, ζ j - uStar j⟫_ℝ := by
      rw [hz_split, inner_add_right, hstep_j,
        inner_sub_right (x := ζ j - uStar j) (y := γ • (d j - avgD)),
        real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (ζ j - uStar j) (d j - avgD),
        real_inner_comm (ζ j - uStar j) (gNext j - gStar j)]
      ring
    have h1' : (1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 ≤ ⟪ζ j - uStar j, zNext j - zStar⟫_ℝ := h1
    linarith
  have hsum_pt : (n : ℝ)⁻¹ * ∑ j : Fin n,
      ((1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 + γ ^ 2 * (1 + η) * ‖gNext j - gStar j‖ ^ 2) ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        (⟪ζ j - uStar j, zCurr - zStar⟫_ℝ + γ * ⟪d j - avgD, ζ j - uStar j⟫_ℝ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpoint j) (by positivity)
  have hlhs_eq : (n : ℝ)⁻¹ * ∑ j : Fin n,
      ((1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 + γ ^ 2 * (1 + η) * ‖gNext j - gStar j‖ ^ 2) =
      (1 + μ * γ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2) +
        γ ^ 2 * (1 + η) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hterm1 : (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪ζ j - uStar j, zCurr - zStar⟫_ℝ =
      ‖zCurr - zStar‖ ^ 2 := by
    change (n : ℝ)⁻¹ • ∑ j : Fin n, ⟪ζ j - uStar j, zCurr - zStar⟫_ℝ = ‖zCurr - zStar‖ ^ 2
    rw [← sum_inner, smul_eq_mul, ← real_inner_smul_left, hsum_ζ_u, real_inner_self_eq_norm_sq]
  have hterm2 : (n : ℝ)⁻¹ * ∑ j : Fin n, (γ * ⟪d j - avgD, ζ j - uStar j⟫_ℝ) =
      γ ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j - avgD‖ ^ 2) := by
    have hsplit : ∀ j : Fin n,
        ⟪d j - avgD, ζ j - uStar j⟫_ℝ =
          ⟪d j - avgD, zCurr - zStar⟫_ℝ + γ * ‖d j - avgD‖ ^ 2 := by
      intro j
      rw [hζ_sub_u, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ j : Fin n, ⟪d j - avgD, zCurr - zStar⟫_ℝ = 0 := by
      rw [← sum_inner, hsum_d_sub, inner_zero_left]
    rw [hzero, mul_zero, zero_add]
    ring
  have hrhs_eq : (n : ℝ)⁻¹ * ∑ j : Fin n,
      (⟪ζ j - uStar j, zCurr - zStar⟫_ℝ + γ * ⟪d j - avgD, ζ j - uStar j⟫_ℝ) =
      ‖zCurr - zStar‖ ^ 2 + γ ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j - avgD‖ ^ 2) := by
    rw [Finset.sum_add_distrib, mul_add, hterm1, hterm2]
  rw [hlhs_eq, hrhs_eq] at hsum_pt
  have hvar_γ : γ ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖d j - avgD‖ ^ 2) ≤
      (γ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvar (sq_nonneg γ)
    simpa [d, div_eq_mul_inv, mul_assoc] using hmul
  linarith

end LyapunovAndMain

section MainTheorems

private lemma table_sum_update {H : Type*} {n : ℕ} (v : Fin n → H → ℝ)
    (table : Fin n → H) (zNext : H) (j : Fin n) :
    ∑ i : Fin n, v i (Function.update table j zNext i) =
      (∑ i : Fin n, v i (table i)) - v j (table j) + v j zNext := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ v i (Function.update table j zNext i))
    (Finset.mem_univ j)
  have hsplit0 := Finset.add_sum_erase Finset.univ (fun i ↦ v i (table i)) (Finset.mem_univ j)
  have herase : ∑ i ∈ Finset.univ.erase j, v i (Function.update table j zNext i) =
      ∑ i ∈ Finset.univ.erase j, v i (table i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← hsplit, Function.update_self, herase]
  linarith

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Conditional one-step Lyapunov contraction (`\eqref{ieq:Lyap}` in Theorem `\ref{thm:main}`):
given any state `(zCurr, table)`, uniformly averaging over the sampled index `j : Fin n` at step
size `γ = gamOpt n μ L` and `c = cOpt n μ γ`, `α = alphaOpt μ γ` gives
`n⁻¹ * ∑ j, T(step(j)) ≤ α * T(zCurr, table)`. -/
theorem thm_main_cond {n : ℕ} (hn : 0 < n) {f : Fin n → H₁ → H₂ → ℝ}
    {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    (hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖Optimization.saddleGradOp (gx j) (gy j) z₁ -
        Optimization.saddleGradOp (gx j) (gy j) z₂‖ ≤ L * ‖z₁ - z₂‖)
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar)
    (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂)) :
    let g := fun i ↦ Optimization.saddleGradOp (gx i) (gy i)
    let γ := gamOpt n μ L
    let c := cOpt n μ γ
    let α := alphaOpt μ γ
    let zStar := WithLp.toLp 2 (xStar, yStar)
    (n : ℝ)⁻¹ * ∑ j : Fin n,
        psagaLyapunov c g zStar
          (psagaStep f gx gy γ zCurr table j).1
          (psagaStep f gx gy γ zCurr table j).2 ≤
      α * psagaLyapunov c g zStar zCurr table := by
  intro g γ c α zStar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < γ := gamOpt_pos hn μ hL
  have hc : 0 < c := cOpt_pos hn μ hL
  have hα_pos : 0 < α := alphaOpt_pos hμ hγ
  have hconv0 : ∀ j y, ConvexOn ℝ Set.univ (fun x ↦ f j x y) := fun j y ↦
    strongConvexOn_zero.mp ((hconv j y).mono hμ.le)
  have hconc0 : ∀ j x, ConcaveOn ℝ Set.univ (fun y ↦ f j x y) := fun j x ↦
    strongConcaveOn_zero.mp ((hconc j x).mono hμ.le)
  let gxAvg : H₁ → H₂ → H₁ := fun x y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gx i x y
  let gyAvg : H₁ → H₂ → H₂ := fun x y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gy i x y
  have hconvAvg : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ saddleAvgObj f x y) := by
    intro y
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [saddleAvgObj_apply, smul_eq_mul]
    have hsum_le : ∑ i : Fin n, f i (a • x₁ + b • x₂) y ≤
        ∑ i : Fin n, (a * f i x₁ y + b * f i x₂ y) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul] using (hconv0 i y).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    nlinarith [show 0 ≤ (n : ℝ)⁻¹ by positivity]
  have hconcAvg : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ saddleAvgObj f x y) := by
    intro x
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [saddleAvgObj_apply, smul_eq_mul]
    have hsum_ge : ∑ i : Fin n, (a * f i x y₁ + b * f i x y₂) ≤
        ∑ i : Fin n, f i x (a • y₁ + b • y₂) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul] using (hconc0 i x).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
    nlinarith [show 0 ≤ (n : ℝ)⁻¹ by positivity]
  have hgxAvg : ∀ x y, HasGradientAt (fun x' ↦ saddleAvgObj f x' y) (gxAvg x y) x := by
    intro x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgx i x y)
    have hsmul := hsum.const_smul (n : ℝ)⁻¹
    convert hsmul using 1
    · ext x'; simp [saddleAvgObj_apply, smul_eq_mul]
    · ext v
      simp only [gxAvg, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  have hgyAvg : ∀ x y, HasGradientAt (fun y' ↦ saddleAvgObj f x y') (gyAvg x y) y := by
    intro x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy i x y)
    have hsmul := hsum.const_smul (n : ℝ)⁻¹
    convert hsmul using 1
    · ext y'; simp [saddleAvgObj_apply, smul_eq_mul]
    · ext v
      simp only [gyAvg, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  have hopt_avg : Optimization.saddleGradOp gxAvg gyAvg zStar = 0 :=
    (Optimization.isSaddlePointOn_univ_iff_saddleGradOp_eq_zero hconvAvg hconcAvg hgxAvg hgyAvg
      xStar yStar).mp hsaddle
  have hopt_sum : ∑ i : Fin n, g i zStar = 0 := by
    have h0 : Optimization.saddleGradOp gxAvg gyAvg zStar =
        (n : ℝ)⁻¹ • ∑ i : Fin n, g i zStar := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change gxAvg xStar yStar = ((n : ℝ)⁻¹ • ∑ i : Fin n, g i zStar).fst
        rw [WithLp.smul_fst]
        have hfst : ∀ s : Finset (Fin n),
            (∑ i ∈ s, g i zStar).fst = ∑ i ∈ s, gx i xStar yStar := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s' ha ih =>
            rw [Finset.sum_insert ha, WithLp.add_fst, ih, Finset.sum_insert ha]
            rfl
        rw [hfst]
      · change -gyAvg xStar yStar = ((n : ℝ)⁻¹ • ∑ i : Fin n, g i zStar).snd
        rw [WithLp.smul_snd]
        have hsnd : ∀ s : Finset (Fin n),
            (∑ i ∈ s, g i zStar).snd = -∑ i ∈ s, gy i xStar yStar := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s' ha ih =>
            rw [Finset.sum_insert ha, WithLp.add_snd, ih, Finset.sum_insert ha]
            change (-gy a xStar yStar) + (-∑ i ∈ s', gy i xStar yStar) = _
            abel
        rw [hsnd, smul_neg, neg_inj]
    rw [h0, smul_eq_zero] at hopt_avg
    exact hopt_avg.resolve_left (inv_ne_zero hn_pos.ne')
  let zNext : Fin n → WithLp 2 (H₁ × H₂) := fun j ↦ (psagaStep f gx gy γ zCurr table j).1
  let gCurr : Fin n → WithLp 2 (H₁ × H₂) := fun i ↦ g i (table i)
  let gStar : Fin n → WithLp 2 (H₁ × H₂) := fun i ↦ g i zStar
  let gNext : Fin n → WithLp 2 (H₁ × H₂) := fun j ↦ g j (zNext j)
  have hprox : ∀ j,
      zNext j + γ • gNext j = zCurr + γ • (gCurr j - (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i) := by
    intro j
    have hzj : zNext j = saddleProx (f j) γ (psagaZeta gx gy γ zCurr table j) := by
      dsimp only [zNext]
      rw [psagaStep_def]
    have hp := (saddleProx_eq_iff_saddleGradOp (hconv0 j) (hconc0 j) (hgx j) (hgy j) hγ).mp hzj
    rw [psagaZeta_def] at hp
    exact hp
  have hstar_prox : ∀ j, zStar = saddleProx (f j) γ (zStar + γ • gStar j) := fun j ↦
    (saddleProx_add_smul_saddleGradOp (hconv0 j) (hconc0 j) (hgx j) (hgy j) hγ zStar).symm
  have hnonexp : ∀ j,
      (1 + μ * γ) * ‖zNext j - zStar‖ ^ 2 ≤
        ⟪(zCurr + γ • (gCurr j - (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i)) - (zStar + γ • gStar j),
          zNext j - zStar⟫_ℝ := by
    intro j
    have h := saddleProx_nonexp_smooth hμ.le hγ (hconv j) (hconc j) (hgx j) (hgy j)
      (psagaZeta gx gy γ zCurr table j) (zStar + γ • gStar j)
    have hzj : saddleProx (f j) γ (psagaZeta gx gy γ zCurr table j) = zNext j := by
      dsimp only [zNext]
      rw [psagaStep_def]
    rw [hzj, ← hstar_prox j, psagaZeta_def] at h
    exact h
  have hcoco : ∀ j,
      γ * (1 + μ / (L ^ 2 * γ)) * ‖gNext j - gStar j‖ ^ 2 ≤
        ⟪gNext j - gStar j,
          (zCurr + γ • (gCurr j - (n : ℝ)⁻¹ • ∑ i : Fin n, gCurr i)) -
            (zStar + γ • gStar j)⟫_ℝ := by
    intro j
    have h := saddleGradOp_saddleProx_strengthened_firm_nonexp hμ.le hL hγ
      (hconv j) (hconc j) (hgx j) (hgy j) (hlip j)
      (psagaZeta gx gy γ zCurr table j) (zStar + γ • gStar j)
    have hzj : saddleProx (f j) γ (psagaZeta gx gy γ zCurr table j) = zNext j := by
      dsimp only [zNext]
      rw [psagaStep_def]
    rw [hzj, ← hstar_prox j, psagaZeta_def] at h
    exact h
  have hone := psaga_one_step_abstract hn hγ zCurr zStar gCurr gStar gNext zNext hopt_sum hprox
    hnonexp hcoco
  have hα_eq : α = (1 + μ * γ)⁻¹ := by simp only [α, alphaOpt_def, one_div]
  have hone_scaled :
      (n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2 +
          α * γ ^ 2 * (1 + μ / (L ^ 2 * γ)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) ≤
        α * ‖zCurr - zStar‖ ^ 2 +
          α * (γ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hone hα_pos.le
    have h1 : α * ((1 + μ * γ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2)) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2 := by
      rw [hα_eq]
      have hne : (1 + μ * γ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hT_update : (n : ℝ)⁻¹ * ∑ j : Fin n,
      psagaLyapunov c g zStar
        (psagaStep f gx gy γ zCurr table j).1
        (psagaStep f gx gy γ zCurr table j).2 =
      (1 - (n : ℝ)⁻¹) * (c / (n : ℝ)) * ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 +
        (c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) +
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖zNext j - zStar‖ ^ 2 := by
    have hsum_lyap : ∀ j : Fin n,
        psagaLyapunov c g zStar
          (psagaStep f gx gy γ zCurr table j).1
          (psagaStep f gx gy γ zCurr table j).2 =
        (c / (n : ℝ)) * ((∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2) - ‖gCurr j - gStar j‖ ^ 2 +
          ‖gNext j - gStar j‖ ^ 2) + ‖zNext j - zStar‖ ^ 2 := by
      intro j
      rw [psagaLyapunov_def]
      congr 1
      congr 1
      have hupd : (psagaStep f gx gy γ zCurr table j).2 = Function.update table j (zNext j) := by
        dsimp only [zNext]
        rw [psagaStep_def]
      rw [hupd]
      exact table_sum_update (fun i w ↦ ‖g i w - g i zStar‖ ^ 2) table (zNext j) j
    simp_rw [hsum_lyap]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hp1 := param_eq_one hn hμ hL
  have hp2 := param_eq_two hn hμ hL
  have hcoeff1 : (1 - (n : ℝ)⁻¹) * (c / (n : ℝ)) + α * (γ ^ 2 / (n : ℝ)) = α * (c / (n : ℝ)) := by
    have hdiv : ((1 - α) * c + α * γ ^ 2 - c / (n : ℝ)) / (n : ℝ) = 0 := by
      dsimp only [γ, c, α] at hp1
      rw [hp1, zero_div]
    linarith [show (1 - (n : ℝ)⁻¹) * (c / (n : ℝ)) + α * (γ ^ 2 / (n : ℝ)) - α * (c / (n : ℝ)) =
        ((1 - α) * c + α * γ ^ 2 - c / (n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne']; ring]
  have hcoeff2 : c / (n : ℝ) = α * γ ^ 2 * (1 + μ / (L ^ 2 * γ)) := by
    dsimp only [γ, c, α] at hp2
    have h2' : c / (n : ℝ) - α * γ ^ 2 - α * γ * μ / L ^ 2 = 0 := hp2
    have hmul_eq : α * γ ^ 2 * (1 + μ / (L ^ 2 * γ)) = α * γ ^ 2 + α * γ * μ / L ^ 2 := by
      field_simp [hL.ne', hγ.ne']
    linarith
  rw [hT_update, psagaLyapunov_def]
  have hS : α * ((c / (n : ℝ)) * ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 + ‖zCurr - zStar‖ ^ 2) =
      α * (c / (n : ℝ)) * ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 + α * ‖zCurr - zStar‖ ^ 2 := by
    ring
  rw [hS, ← hcoeff1]
  have hterm_g : c / (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) =
      α * γ ^ 2 * (1 + μ / (L ^ 2 * γ)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖gNext j - gStar j‖ ^ 2) := by
    rw [hcoeff2]
  rw [hterm_g]
  have hScurr : ∑ i : Fin n, ‖gCurr i - gStar i‖ ^ 2 =
      ∑ i : Fin n, ‖g i (table i) - g i zStar‖ ^ 2 := rfl
  linarith

/-- Full expectation Theorem 2: for every `k : ℕ`,
`E_{psagaMeasure (k+1) n}[T^{k+1}] ≤ alphaOpt μ γ * E_{psagaMeasure k n}[T^k]`. -/
theorem thm_main {n : ℕ} (hn : 0 < n) {f : Fin n → H₁ → H₂ → ℝ}
    {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    (hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖Optimization.saddleGradOp (gx j) (gy j) z₁ -
        Optimization.saddleGradOp (gx j) (gy j) z₂‖ ≤ L * ‖z₁ - z₂‖)
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar)
    (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) :
    let g := fun i ↦ Optimization.saddleGradOp (gx i) (gy i)
    let γ := gamOpt n μ L
    let c := cOpt n μ γ
    let α := alphaOpt μ γ
    let zStar := WithLp.toLp 2 (xStar, yStar)
    ∫ ω, psagaLyapunov c g zStar
        (psagaState f gx gy γ z₀ (k + 1) ω).1
        (psagaState f gx gy γ z₀ (k + 1) ω).2 ∂psagaMeasure (k + 1) n ≤
      α * ∫ ω, psagaLyapunov c g zStar
        (psagaState f gx gy γ z₀ k ω).1
        (psagaState f gx gy γ z₀ k ω).2 ∂psagaMeasure k n := by
  intro g γ c α zStar
  rw [integral_psagaMeasure_succ k hn, ← integral_const_mul]
  have hprob := isProbabilityMeasure_psagaMeasure k hn
  refine integral_mono_of_nonneg (ae_of_all _ fun ω₀ ↦ ?_)
    (Integrable.of_finite) (ae_of_all _ fun ω₀ ↦ ?_)
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact psagaLyapunov_nonneg (cOpt_pos hn μ hL).le _ _ _ _
  · have hsnoc : ∀ j : Fin n,
        psagaState f gx gy γ z₀ (k + 1) (Fin.snoc ω₀ j) =
          psagaStep f gx gy γ (psagaState f gx gy γ z₀ k ω₀).1
            (psagaState f gx gy γ z₀ k ω₀).2 j := by
      intro j
      rw [psagaState_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hsnoc]
    exact thm_main_cond hn hμ hL hconv hconc hgx hgy hlip hsaddle
      (psagaState f gx gy γ z₀ k ω₀).1 (psagaState f gx gy γ z₀ k ω₀).2

/-- Corollary 1: for every `k : ℕ`,
`E[‖z^k - zStar‖^2] ≤ α^k * (c * L^2 + 1) * ‖z₀ - zStar‖^2`. -/
theorem cor_main {n : ℕ} (hn : 0 < n) {f : Fin n → H₁ → H₂ → ℝ}
    {gx : Fin n → H₁ → H₂ → H₁} {gy : Fin n → H₁ → H₂ → H₂} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hconv : ∀ j y, StrongConvexOn Set.univ μ (fun x ↦ f j x y))
    (hconc : ∀ j x, StrongConcaveOn Set.univ μ (fun y ↦ f j x y))
    (hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x)
    (hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y)
    (hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖Optimization.saddleGradOp (gx j) (gy j) z₁ -
        Optimization.saddleGradOp (gx j) (gy j) z₂‖ ≤ L * ‖z₁ - z₂‖)
    {xStar : H₁} {yStar : H₂}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) xStar yStar)
    (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) :
    let γ := gamOpt n μ L
    let c := cOpt n μ γ
    let α := alphaOpt μ γ
    let zStar := WithLp.toLp 2 (xStar, yStar)
    ∫ ω, ‖(psagaState f gx gy γ z₀ k ω).1 - zStar‖ ^ 2 ∂psagaMeasure k n ≤
      α ^ k * (c * L ^ 2 + 1) * ‖z₀ - zStar‖ ^ 2 := by
  intro γ c α zStar
  set g := fun i ↦ Optimization.saddleGradOp (gx i) (gy i)
  have hγ : 0 < γ := gamOpt_pos hn μ hL
  have hc : 0 < c := cOpt_pos hn μ hL
  have hα : 0 < α := alphaOpt_pos hμ hγ
  have hT_bound : ∀ m : ℕ,
      ∫ ω, psagaLyapunov c g zStar
          (psagaState f gx gy γ z₀ m ω).1
          (psagaState f gx gy γ z₀ m ω).2 ∂psagaMeasure m n ≤
        α ^ m * ∫ ω, psagaLyapunov c g zStar
          (psagaState f gx gy γ z₀ 0 ω).1
          (psagaState f gx gy γ z₀ 0 ω).2 ∂psagaMeasure 0 n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := thm_main hn hμ hL hconv hconc hgx hgy hlip hsaddle z₀ m
      calc ∫ ω, psagaLyapunov c g zStar
              (psagaState f gx gy γ z₀ (m + 1) ω).1
              (psagaState f gx gy γ z₀ (m + 1) ω).2 ∂psagaMeasure (m + 1) n
          ≤ α * ∫ ω, psagaLyapunov c g zStar
              (psagaState f gx gy γ z₀ m ω).1
              (psagaState f gx gy γ z₀ m ω).2 ∂psagaMeasure m n := hstep
        _ ≤ α * (α ^ m * ∫ ω, psagaLyapunov c g zStar
              (psagaState f gx gy γ z₀ 0 ω).1
              (psagaState f gx gy γ z₀ 0 ω).2 ∂psagaMeasure 0 n) :=
              mul_le_mul_of_nonneg_left ih hα.le
        _ = α ^ (m + 1) * ∫ ω, psagaLyapunov c g zStar
              (psagaState f gx gy γ z₀ 0 ω).1
              (psagaState f gx gy γ z₀ 0 ω).2 ∂psagaMeasure 0 n := by
              rw [pow_succ']
              ring
  have hprob := isProbabilityMeasure_psagaMeasure k hn
  have hnorm_le_T :
      ∫ ω, ‖(psagaState f gx gy γ z₀ k ω).1 - zStar‖ ^ 2 ∂psagaMeasure k n ≤
        ∫ ω, psagaLyapunov c g zStar
          (psagaState f gx gy γ z₀ k ω).1
          (psagaState f gx gy γ z₀ k ω).2 ∂psagaMeasure k n := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Integrable.of_finite) (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [psagaLyapunov_def]
    exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hc.le (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hT0 : ∫ ω, psagaLyapunov c g zStar
      (psagaState f gx gy γ z₀ 0 ω).1
      (psagaState f gx gy γ z₀ 0 ω).2 ∂psagaMeasure 0 n =
      (c / (n : ℝ)) * ∑ i : Fin n, ‖g i z₀ - g i zStar‖ ^ 2 + ‖z₀ - zStar‖ ^ 2 := by
    rw [integral_psagaMeasure_eq_avg]
    simp [psagaLyapunov_def, psagaState_zero]
  have hT0_bound : (c / (n : ℝ)) * ∑ i : Fin n, ‖g i z₀ - g i zStar‖ ^ 2 + ‖z₀ - zStar‖ ^ 2 ≤
      (c * L ^ 2 + 1) * ‖z₀ - zStar‖ ^ 2 := by
    have hsum : ∑ i : Fin n, ‖g i z₀ - g i zStar‖ ^ 2 ≤ (n : ℝ) * (L ^ 2 * ‖z₀ - zStar‖ ^ 2) := by
      have h1 : ∑ i : Fin n, ‖g i z₀ - g i zStar‖ ^ 2 ≤
          ∑ _i : Fin n, L ^ 2 * ‖z₀ - zStar‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip i z₀ zStar) 2
        rwa [mul_pow] at hsq
      simpa using h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hc.le hn_pos.le)
    have hcancel : (c / (n : ℝ)) * ((n : ℝ) * (L ^ 2 * ‖z₀ - zStar‖ ^ 2)) =
        c * L ^ 2 * ‖z₀ - zStar‖ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  calc ∫ ω, ‖(psagaState f gx gy γ z₀ k ω).1 - zStar‖ ^ 2 ∂psagaMeasure k n
      ≤ ∫ ω, psagaLyapunov c g zStar
          (psagaState f gx gy γ z₀ k ω).1
          (psagaState f gx gy γ z₀ k ω).2 ∂psagaMeasure k n := hnorm_le_T
    _ ≤ α ^ k * ∫ ω, psagaLyapunov c g zStar
          (psagaState f gx gy γ z₀ 0 ω).1
          (psagaState f gx gy γ z₀ 0 ω).2 ∂psagaMeasure 0 n := hT_bound k
    _ = α ^ k * ((c / (n : ℝ)) * ∑ i : Fin n, ‖g i z₀ - g i zStar‖ ^ 2 + ‖z₀ - zStar‖ ^ 2) := by
          rw [hT0]
    _ ≤ α ^ k * ((c * L ^ 2 + 1) * ‖z₀ - zStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hT0_bound (pow_nonneg hα.le k)
    _ = α ^ k * (c * L ^ 2 + 1) * ‖z₀ - zStar‖ ^ 2 := by ring

/-- Explicit iteration-complexity bound from Section `\ref{sec:convergence}` equations (421)–(429):
if `(1 + (μ * gamOpt n μ L)⁻¹) * Real.log (A / ε) ≤ k` where `A = (c * L^2 + 1) * ‖z₀ - zStar‖^2`,
and `0 < ε ≤ A`, then `α^k * (c * L^2 + 1) * ‖z₀ - zStar‖^2 ≤ ε` (and in particular
`(1 + (n - 1) / 2 + √((n - 1)^2 + 4 * n * (L / μ)^2) / 2) * Real.log (A / ε) ≤ k` suffices, matching
`O((n + κ √n) log (1 / ε))`). -/
theorem psaga_iteration_complexity {n : ℕ} (hn : 0 < n) {μ L ε R : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hε : 0 < ε) (hR : 0 ≤ R) {k : ℕ}
    (hk : (1 + (((n : ℝ) - 1) / 2 +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2) / 2)) *
        Real.log (((cOpt n μ (gamOpt n μ L) * L ^ 2 + 1) * R ^ 2) / ε) ≤ k) :
    alphaOpt μ (gamOpt n μ L) ^ k * (cOpt n μ (gamOpt n μ L) * L ^ 2 + 1) * R ^ 2 ≤ ε := by
  set γ := gamOpt n μ L
  set c := cOpt n μ γ
  set α := alphaOpt μ γ
  set A := (c * L ^ 2 + 1) * R ^ 2
  have hγ : 0 < γ := gamOpt_pos hn μ hL
  have hc : 0 < c := cOpt_pos hn μ hL
  have hα_pos : 0 < α := alphaOpt_pos hμ hγ
  have hα_lt : α < 1 := alphaOpt_lt_one hμ hγ
  have hinv_eq : (μ * γ)⁻¹ =
      ((n : ℝ) - 1) / 2 + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2) / 2 :=
    inv_mu_mul_gamOpt_eq hn hμ hL
  by_cases hR0 : R = 0
  · subst hR0
    simp [hε.le]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hApos : 0 < A := by
      have : 0 < c * L ^ 2 + 1 := by positivity
      positivity
    by_cases hA_le : A ≤ ε
    · calc α ^ k * (c * L ^ 2 + 1) * R ^ 2 = α ^ k * A := by simp only [A]; ring
        _ ≤ 1 * A := mul_le_mul_of_nonneg_right (pow_le_one₀ hα_pos.le hα_lt.le) hApos.le
        _ ≤ ε := by linarith
    · push Not at hA_le
      have hlog_pos : 0 < Real.log (A / ε) := Real.log_pos ((one_lt_div hε).mpr hA_le)
      have hstep1 : 1 - α = μ * γ / (1 + μ * γ) := by
        simp only [α, alphaOpt_def]
        have hpos : 0 < 1 + μ * γ := by positivity
        field_simp [hpos.ne']
        ring
      have hlog_α : Real.log α ≤ -(1 - α) := by
        have h1 := Real.log_le_sub_one_of_pos hα_pos
        linarith
      have hinv_1α : (1 - α)⁻¹ = 1 + (μ * γ)⁻¹ := by
        rw [hstep1]
        have hμγ : 0 < μ * γ := mul_pos hμ hγ
        field_simp [hμγ.ne']
        ring
      have hk_1α : Real.log (A / ε) ≤ (k : ℝ) * (1 - α) := by
        have h1m_pos : 0 < 1 - α := sub_pos.mpr hα_lt
        rw [← div_le_iff₀ h1m_pos, div_eq_inv_mul, hinv_1α, hinv_eq]
        exact hk
      have hk_log : (k : ℝ) * Real.log α ≤ Real.log (ε / A) := by
        have hk_neg : (k : ℝ) * Real.log α ≤ -((k : ℝ) * (1 - α)) := by
          have := mul_le_mul_of_nonneg_left hlog_α (Nat.cast_nonneg k)
          linarith
        have hneg_log : -Real.log (A / ε) = Real.log (ε / A) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have hexp : α ^ k ≤ ε / A := by
        have hpow : α ^ k = Real.exp ((k : ℝ) * Real.log α) := by
          rw [← Real.rpow_natCast α k, Real.rpow_def_of_pos hα_pos, mul_comm]
        rw [hpow, ← Real.exp_log (div_pos hε hApos)]
        exact Real.exp_le_exp.mpr hk_log
      calc α ^ k * (c * L ^ 2 + 1) * R ^ 2 = α ^ k * A := by simp only [A]; ring
        _ ≤ (ε / A) * A := mul_le_mul_of_nonneg_right hexp hApos.le
        _ = ε := div_mul_cancel₀ ε hApos.ne'

/-- Nontrivial intended-domain convergence witness for Theorems `\ref{thm:coco}`, `\ref{thm:main}`,
and Corollary `\ref{cor:main}`: for `n = 2` on `H₁ = H₂ = ℝ` with
`f₀(x, y) = (x - 1)^2 / 2 - y^2 / 2` and `f₁(x, y) = (x + 1)^2 / 2 - y^2 / 2` (`μ = 1, L = 1`),
`zStar = (0, 0)` is the unique global saddle point of `saddleAvgObj f`, all hypotheses of Theorem 2
and Corollary 1 hold jointly, `c = 1`, `α = 1 / (1 + gamOpt 2 1 1) < 1`, and strict linear decay
holds from `z₀ = (2, 2)`. -/
theorem exists_nontrivial_psaga_convergence_witness :
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then (x - 1) ^ 2 / 2 - y ^ 2 / 2 else (x + 1) ^ 2 / 2 - y ^ 2 / 2
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i x _ ↦ if i = 0 then x - 1 else x + 1
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun _ _ y ↦ -y
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2, 2)
    IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) 0 0 ∧
      cOpt 2 1 (gamOpt 2 1 1) = 1 ∧
      alphaOpt 1 (gamOpt 2 1 1) < 1 ∧
      (∀ k : ℕ, ∫ ω, ‖(psagaState f gx gy (gamOpt 2 1 1) z₀ k ω).1 - 0‖ ^ 2
          ∂psagaMeasure k 2 ≤
        alphaOpt 1 (gamOpt 2 1 1) ^ k * 2 * ‖z₀‖ ^ 2) := by
  intro f gx gy z₀
  have hgx : ∀ j x y, HasGradientAt (fun x' ↦ f j x' y) (gx j x y) x := by
    intro j x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    fin_cases j <;> simp only [f, gx]
    · have hd : HasDerivAt (fun x' : ℝ ↦ (x' - 1) ^ 2 / 2 - y ^ 2 / 2) (x - 1) x := by
        simpa using (((hasDerivAt_id x).sub_const 1 |>.pow 2).div_const 2).sub_const (y ^ 2 / 2)
      refine hd.hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    · have hd : HasDerivAt (fun x' : ℝ ↦ (x' + 1) ^ 2 / 2 - y ^ 2 / 2) (x + 1) x := by
        simpa using (((hasDerivAt_id x).add_const 1 |>.pow 2).div_const 2).sub_const (y ^ 2 / 2)
      refine hd.hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  have hgy : ∀ j x y, HasGradientAt (fun y' ↦ f j x y') (gy j x y) y := by
    intro j x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    fin_cases j <;> simp only [f, gy]
    · have hd : HasDerivAt (fun y' : ℝ ↦ (x - 1) ^ 2 / 2 - y' ^ 2 / 2) (-y) y := by
        have h1 : HasDerivAt (fun y' : ℝ ↦ (x - 1) ^ 2 / 2 - y' ^ 2 / 2) (0 - 2 * y ^ 1 / 2) y :=
          (hasDerivAt_const y ((x - 1) ^ 2 / 2)).sub ((hasDerivAt_pow 2 y).div_const 2)
        convert h1 using 1
        ring
      refine hd.hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v ↦ by simp
    · have hd : HasDerivAt (fun y' : ℝ ↦ (x + 1) ^ 2 / 2 - y' ^ 2 / 2) (-y) y := by
        have h1 : HasDerivAt (fun y' : ℝ ↦ (x + 1) ^ 2 / 2 - y' ^ 2 / 2) (0 - 2 * y ^ 1 / 2) y :=
          (hasDerivAt_const y ((x + 1) ^ 2 / 2)).sub ((hasDerivAt_pow 2 y).div_const 2)
        convert h1 using 1
        ring
      refine hd.hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v ↦ by simp
  have hconv : ∀ j y, StrongConvexOn Set.univ 1 (fun x ↦ f j x y) := by
    intro j y
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt
      (f' := fun x ↦ innerSL ℝ (gx j x y)) convex_univ
      (fun x _ ↦
        (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgx j x y)).hasFDerivWithinAt)]
    intro x₁ _ x₂ _
    fin_cases j <;> simp [gx] <;> ring_nf <;> rfl
  have hconc : ∀ j x, StrongConcaveOn Set.univ 1 (fun y ↦ f j x y) := by
    intro j x
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg,
      strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt
        (f' := fun y ↦ innerSL ℝ (-gy j x y)) convex_univ]
    · intro y₁ _ y₂ _
      fin_cases j <;> simp [gy] <;> linarith
    · intro y _
      have hn : HasFDerivAt (fun y' : ℝ ↦ -f j x y') (-innerSL ℝ (gy j x y)) y :=
        (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy j x y)).neg
      rw [← map_neg] at hn
      exact hn.hasFDerivWithinAt
  have hlip : ∀ j, ∀ z₁ z₂ : WithLp 2 (ℝ × ℝ),
      ‖Optimization.saddleGradOp (gx j) (gy j) z₁ -
        Optimization.saddleGradOp (gx j) (gy j) z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
    intro j z₁ z₂
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    fin_cases j <;> simp [gx, gy]
  have hsaddle : IsSaddlePointOn Set.univ Set.univ (saddleAvgObj f) 0 0 := by
    rw [isSaddlePointOn_univ_iff, isMinOn_univ_iff, isMaxOn_univ_iff]
    constructor
    · intro x
      simp only [saddleAvgObj_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, f]
      nlinarith [sq_nonneg x]
    · intro y
      simp only [saddleAvgObj_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, f]
      nlinarith [sq_nonneg y]
  have hc : cOpt 2 1 (gamOpt 2 1 1) = 1 := by
    simpa using cOpt_eq_inv_sq (n := 2) (by norm_num) 1 (L := 1) zero_lt_one
  have hα : alphaOpt 1 (gamOpt 2 1 1) < 1 :=
    alphaOpt_lt_one zero_lt_one (gamOpt_pos (n := 2) (by norm_num) 1 zero_lt_one)
  refine ⟨hsaddle, hc, hα, fun k ↦ ?_⟩
  have hcor := cor_main (n := 2) (by norm_num) zero_lt_one zero_lt_one hconv hconc hgx hgy hlip
    hsaddle z₀ k
  dsimp only at hcor
  have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = (0 : WithLp 2 (ℝ × ℝ)) := rfl
  rw [hz0, hc] at hcor
  simpa [sub_zero, one_add_one_eq_two] using hcor

end MainTheorems

end Papers.arxiv_1909_06946

end

end
