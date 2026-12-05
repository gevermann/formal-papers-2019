module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_1905_10828.BilateralConstraints

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Taylor Truncation Analysis and Decoupled First-Order Bilateral Scheme

This module formalizes Section 4.2 of Evan M. Drumwright, *An Unconditionally Stable First-Order
Constraint Solver for Multibody Systems* (`arXiv:1905.10828v1`, 2019-05-26, `wafr.tex`), covering
the Taylor truncation lemmas, the decoupled first-order bilateral constraint integration scheme,
its exact algebraic 3-block reduction, and the local quadratic truncation accuracy of the state
trajectories (building directly on `effectiveCompliance`, `effectiveInertia`, `bilateralLinOp`,
and `Pendulum2D` from `Papers.arxiv_1905_10828.BilateralConstraints`).

## Main declarations

* **First- and second-order Taylor asymptotic lemmas (Lemmas 1 and 2)**:
  - `Papers.arxiv_1905_10828.isBigO_comp_sub_of_hasFDerivAt`,
    `Papers.arxiv_1905_10828.isBigO_comp_sub_of_taylor`,
    `Papers.arxiv_1905_10828.isBigO_sub_of_hasDerivAt`: linear $O(h)$ truncation bounds for smooth
    time-composed maps $f(x(t_0 + h)) - f(x(t_0))$ without Jacobian evaluation.
  - `Papers.arxiv_1905_10828.isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv`: quadratic $O(h^2)$
    first-order Taylor remainder $g(t_0 + h) - g(t_0) - h \dot{g}(t_0) = O(h^2)$ for functions with
    locally defined derivative differentiable at $t_0$.
  - `Papers.arxiv_1905_10828.isBigO_sq_smul_sub_of_isBigO`,
    `Papers.arxiv_1905_10828.isBigO_sq_sub_euler_perturbed`,
    `Papers.arxiv_1905_10828.isBigO_sq_sub_euler_comp_shift`: preservation of quadratic $O(h^2)$
    local truncation error under $O(h)$ evaluation-time shifts in Euler step slopes, including
    arbitrary two-argument evaluation-time combinations $(t_0, t_0 + h)$ in $\dot{f}(x(t), w(t))$.
* **Decoupled first-order bilateral multibody scheme**:
  - `Papers.arxiv_1905_10828.bilateralY`: inverse implicit constraint operator
    $Y(h) = (I + \hat{M}_0^{-1}(h^2 K_0 + h B_0))^{-1}$ over `bilateralLinOp` and
    `effectiveCompliance`.
  - `Papers.arxiv_1905_10828.bilateralStepPhiDot`, `Papers.arxiv_1905_10828.bilateralStepPhi`,
    `Papers.arxiv_1905_10828.bilateralStepLambda`, `Papers.arxiv_1905_10828.bilateralStepV`,
    `Papers.arxiv_1905_10828.bilateralStepQ`: decoupled one-step updates for $\dot{\phi}_1$,
    $\phi_1$, $\lambda_1$, $v_1$, and $q_1$.
* **3-block elimination, small-step invertibility, and quadratic truncation accuracy**:
  - `Papers.arxiv_1905_10828.bilateral_3block_iff`: exact equivalence between the coupled 3-block
    linear system in $(\phi_1, \dot{\phi}_1, \lambda_1)$ and the closed-form decoupled update
    formulas when $\hat{M}_0^{-1}$ and the step matrix are nonsingular.
  - `Papers.arxiv_1905_10828.eventually_isUnit_det_bilateralStepMatrix`,
    `Papers.arxiv_1905_10828.tendsto_bilateralY_nhds_zero`: small-step nonsingularity of the step
    matrix and continuity $Y(h) \to I$ as $h \to 0$.
  - `Papers.arxiv_1905_10828.bilateral_decoupled_truncation_error`,
    `Papers.arxiv_1905_10828.bilateral_decoupled_truncation_error_of_hasDerivAt`,
    `Papers.arxiv_1905_10828.pendulum_decoupled_truncation_error`: local $O(h^2)$ truncation bounds
    for $\dot{\phi}$, $\phi$, $v$, and $q$ alongside the $O(h)$ bound for $\lambda_1$, plus
    specialization to the 2D pendulum constraint.
  - `Papers.arxiv_1905_10828.exists_bilateral_dae_trajectory_witness`: concrete non-degenerate 1D
    harmonic oscillator trajectory jointly inhabiting all hypotheses of
    `bilateral_decoupled_truncation_error_of_hasDerivAt`.

## Source correspondence

Anchored to `wafr.tex` (`arXiv:1905.10828v1`), Section 4.2 (lines 305–455):
- Lemma 1 (Eq. (40), lines 321–334): `isBigO_comp_sub_of_hasFDerivAt`,
  `isBigO_comp_sub_of_taylor`, `isBigO_sub_of_hasDerivAt`,
  `isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv`.
- Lemma 2 (lines 336–347): `isBigO_sq_smul_sub_of_isBigO`, `isBigO_sq_sub_euler_perturbed`,
  `isBigO_sq_sub_euler_comp_shift`.
- Eqs. (36)–(39) and Eqs. (51)–(62) (lines 311–317, 410–451):
  `bilateralY`, `bilateralStepPhiDot`, `bilateralStepPhi`, `bilateralStepLambda`, `bilateralStepV`,
  `bilateralStepQ`, `bilateral_3block_iff`, `eventually_isUnit_det_bilateralStepMatrix`,
  `tendsto_bilateralY_nhds_zero`.
- Theorem 1 (Eqs. (43)–(62), lines 349–452):
  `bilateral_decoupled_truncation_error`, `bilateral_decoupled_truncation_error_of_hasDerivAt`,
  `pendulum_decoupled_truncation_error`, `exists_bilateral_dae_trajectory_witness`.

## Formalization Notes

Two routine clarifications in Section 4.2:
1. Lines 424 and 436–437 of `wafr.tex` misplace a closing parenthesis in
   $G_0^\top(-K_0\phi_1 - B_0\dot{\phi}_1 + f_0)$, whereas lines 420, 428, and
   Eq. (61) (line 447) place $f_0$ outside $G_0^\top$, yielding
   $+h G_0 M_0^{-1} f_0$.
2. `bilateral_decoupled_truncation_error` requires only nonsingularity of $M_0$ and
   $\hat{M}_0^{-1} = G_0 M_0^{-1} G_0^\top$, since $Y(0) = I$ is automatically invertible near
   $h = 0$ by continuity of the determinant.
-/

@[expose] public section

open Asymptotics Filter Matrix Topology

namespace Papers.arxiv_1905_10828

/-! ### Section 1: First- and Second-Order Taylor Truncation Lemmas (Lemmas 1 and 2) -/

section TaylorHelpers

private lemma tendsto_add_nhds_zero (t₀ : ℝ) :
    Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
  have hcont : Continuous (fun h : ℝ ↦ t₀ + h) := continuous_const.add continuous_id
  simpa [add_zero] using hcont.tendsto 0

private lemma isBigO_id_pow_two :
    (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [hmem] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hle : ‖h‖ ≤ 1 := hh.le
  calc
    ‖h ^ 2‖ = ‖h‖ * ‖h‖ := by rw [norm_pow, sq]
    _ ≤ 1 * ‖h‖ := by gcongr

/-- Linear local truncation bound deduced from a first-order Taylor expansion with quadratic
remainder: if $f(x(t_0 + h)) - f(x(t_0)) - h v = O(h^2)$ as $h \to 0$, then
$f(x(t_0 + h)) - f(x(t_0)) = O(h)$ as $h \to 0$. -/
theorem isBigO_comp_sub_of_taylor {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℝ → E} {f : E → F} {v : F} {t₀ : ℝ}
    (htaylor : (fun h : ℝ ↦ f (x (t₀ + h)) - f (x t₀) - h • v) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ f (x (t₀ + h)) - f (x t₀)) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  have h1 : (fun h : ℝ ↦ f (x (t₀ + h)) - f (x t₀) - h • v) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    htaylor.trans isBigO_id_pow_two
  have h2 : (fun h : ℝ ↦ h • v) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    rw [isBigO_iff]
    refine ⟨‖v‖, ?_⟩
    filter_upwards with h
    rw [norm_smul, mul_comm]
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

end TaylorHelpers

section TaylorSingleSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear local truncation bound for a single-variable differentiable curve: if $g$ has
derivative $g'$ at $t_0$, then $g(t_0 + h) - g(t_0) = O(h)$ as $h \to 0$. -/
theorem isBigO_sub_of_hasDerivAt {g : ℝ → E} {g' : E} {t₀ : ℝ} (hg : HasDerivAt g g' t₀) :
    (fun h : ℝ ↦ g (t₀ + h) - g t₀) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  have hcomp := hg.isBigO_sub.comp_tendsto (tendsto_add_nhds_zero t₀)
  refine hcomp.congr' ?_ ?_
  · filter_upwards with h; rfl
  · filter_upwards with h; simp

/-- Quadratic local truncation bound for the first-order Taylor remainder: if $g$ has derivative
$g'(t)$ for $t$ near $t_0$ and $g'$ has derivative $g''$ at $t_0$, then
$g(t_0 + h) - g(t_0) - h g'(t_0) = O(h^2)$ as $h \to 0$. -/
theorem isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv {g g' : ℝ → E} {g'' : E} {t₀ : ℝ}
    (hg : ∀ᶠ t in 𝓝 t₀, HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' t₀) :
    (fun h : ℝ ↦ g (t₀ + h) - g t₀ - h • g' t₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  have hlip : (fun t ↦ g' t - g' t₀) =O[𝓝 t₀] (fun t ↦ t - t₀) := hg'.isBigO_sub
  rw [isBigO_iff] at hlip ⊢
  obtain ⟨C, hC⟩ := hlip
  let C' : ℝ := max C 0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hg.and hC)
  refine ⟨C', ?_⟩
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  have hnorm_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let s : Set ℝ := Metric.ball t₀ δ
  let φ : ℝ → E := fun t ↦ g t - (t - t₀) • g' t₀
  have hφ_deriv : ∀ t ∈ s, HasDerivWithinAt φ (g' t - g' t₀) s t := by
    intro t ht
    have hgt : HasDerivAt g (g' t) t := (hball t ht).1
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - t₀) • g' t₀) (g' t₀) t := by
      simpa [one_smul] using ((hasDerivAt_id t).sub_const t₀).smul_const (g' t₀)
    exact (hgt.sub hlin).hasDerivWithinAt
  let r : ℝ := ‖h‖
  let s_r : Set ℝ := Metric.closedBall t₀ r
  have hsr_conv : Convex ℝ s_r := convex_closedBall t₀ r
  have ht₀_sr : t₀ ∈ s_r := Metric.mem_closedBall_self (norm_nonneg h)
  have hth_sr : t₀ + h ∈ s_r := by
    simp [s_r, r, Metric.mem_closedBall, dist_eq_norm]
  have hsr_sub : s_r ⊆ s := Metric.closedBall_subset_ball hnorm_lt
  have hφ_sr : ∀ t ∈ s_r, HasDerivWithinAt φ (g' t - g' t₀) s_r t := fun t ht ↦
    (hφ_deriv t (hsr_sub ht)).mono hsr_sub
  have hbound_sr : ∀ t ∈ s_r, ‖g' t - g' t₀‖ ≤ C' * r := by
    intro t ht
    have ht_ball : t ∈ s := hsr_sub ht
    have hCt : ‖g' t - g' t₀‖ ≤ C * ‖t - t₀‖ := (hball t ht_ball).2
    have hdist : ‖t - t₀‖ ≤ r := by simpa [s_r, Metric.mem_closedBall, dist_eq_norm] using ht
    have hC_le : C ≤ C' := le_max_left C 0
    have hC'_nonneg : 0 ≤ C' := le_max_right C 0
    calc
      ‖g' t - g' t₀‖ ≤ C * ‖t - t₀‖ := hCt
      _ ≤ C' * ‖t - t₀‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
      _ ≤ C' * r := mul_le_mul_of_nonneg_left hdist hC'_nonneg
  have hmvt := hsr_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_sr hbound_sr ht₀_sr hth_sr
  have hφ_diff : φ (t₀ + h) - φ t₀ = g (t₀ + h) - g t₀ - h • g' t₀ := by
    simp [φ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  calc
    ‖g (t₀ + h) - g t₀ - h • g' t₀‖ = ‖φ (t₀ + h) - φ t₀‖ := by rw [← hφ_diff]
    _ ≤ C' * r * ‖t₀ + h - t₀‖ := hmvt
    _ = C' * ‖h ^ 2‖ := by simp [r, sq, mul_assoc]

/-- Multiplying an $O(h)$ vector error by step size $h$ yields an $O(h^2)$ error: if
$a(h) - a_0 = O(h)$ as $h \to 0$, then $h \cdot a(h) - h \cdot a_0 = O(h^2)$ as $h \to 0$. -/
theorem isBigO_sq_smul_sub_of_isBigO {a : ℝ → E} {a₀ : E}
    (ha : (fun h : ℝ ↦ a h - a₀) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ h • a h - h • a₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  have hsmul : (fun h : ℝ ↦ h • (a h - a₀)) =O[𝓝 0] (fun h : ℝ ↦ h * h) :=
    (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul ha
  simpa [smul_sub, sq] using hsmul

/-- Perturbing the slope in a locally quadratically accurate Euler step by an $O(h)$ term
preserves quadratic $O(h^2)$ truncation error: if $y(t_0 + h) - y(t_0) - h r_0 = O(h^2)$ and
$r(h) - r_0 = O(h)$ as $h \to 0$, then $y(t_0 + h) - (y(t_0) + h r(h)) = O(h^2)$. -/
theorem isBigO_sq_sub_euler_perturbed {y : ℝ → E} {r : ℝ → E} {r₀ : E} {t₀ : ℝ}
    (hy : (fun h : ℝ ↦ y (t₀ + h) - y t₀ - h • r₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hr : (fun h : ℝ ↦ r h - r₀) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ y (t₀ + h) - (y t₀ + h • r h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  have hpert : (fun h : ℝ ↦ h • r h - h • r₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    isBigO_sq_smul_sub_of_isBigO hr
  have hdiff := hy.sub hpert
  refine hdiff.congr' ?_ EventuallyEq.rfl
  filter_upwards with h
  abel

end TaylorSingleSpace

section TaylorCompSpaces

variable {E F E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Linear local truncation bound for a differentiable map composed with a differentiable curve:
if $x$ has derivative $x'$ at $t_0$ and $f$ has Fréchet derivative $f'$ at $x(t_0)$, then
$f(x(t_0 + h)) - f(x(t_0)) = O(h)$ as $h \to 0$ without evaluating $f'$ or $x'$. -/
theorem isBigO_comp_sub_of_hasFDerivAt {x : ℝ → E} {x' : E} {f : E → F} {f' : E →L[ℝ] F}
    {t₀ : ℝ} (hx : HasDerivAt x x' t₀) (hf : HasFDerivAt f f' (x t₀)) :
    (fun h : ℝ ↦ f (x (t₀ + h)) - f (x t₀)) =O[𝓝 0] (fun h : ℝ ↦ h) :=
  isBigO_sub_of_hasDerivAt (hf.comp_hasDerivAt t₀ hx)

/-- Evaluating either or both arguments of a differentiable two-argument ODE slope
$\dot{f}(x(t), w(t))$ at shifted times $t_0 + \alpha(h)$ and $t_0 + \beta(h)$ with
$\alpha(h) = O(h)$ and $\beta(h) = O(h)$ (for instance, $\alpha(h) \in \{0, h\}$ and
$\beta(h) \in \{0, h\}$) preserves the $O(h^2)$ local truncation error of the Euler step. -/
theorem isBigO_sq_sub_euler_comp_shift {y : ℝ → F} {fdot : E₁ → E₂ → F}
    {df : E₁ × E₂ →L[ℝ] F} {x : ℝ → E₁} {x' : E₁} {w : ℝ → E₂} {w' : E₂}
    {α β : ℝ → ℝ} {t₀ : ℝ}
    (hy : (fun h : ℝ ↦ y (t₀ + h) - y t₀ - h • fdot (x t₀) (w t₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hf : HasFDerivAt (Function.uncurry fdot) df (x t₀, w t₀))
    (hx : HasDerivAt x x' t₀) (hw : HasDerivAt w w' t₀)
    (hα : α =O[𝓝 0] (fun h : ℝ ↦ h)) (hβ : β =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ y (t₀ + h) - (y t₀ + h • fdot (x (t₀ + α h)) (w (t₀ + β h)))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) := by
  refine isBigO_sq_sub_euler_perturbed hy ?_
  have hα_tendsto : Tendsto α (𝓝 0) (𝓝 0) := hα.trans_tendsto tendsto_id
  have hβ_tendsto : Tendsto β (𝓝 0) (𝓝 0) := hβ.trans_tendsto tendsto_id
  have hx_shift : (fun h : ℝ ↦ x (t₀ + α h) - x t₀) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    ((isBigO_sub_of_hasDerivAt hx).comp_tendsto hα_tendsto).trans hα
  have hw_shift : (fun h : ℝ ↦ w (t₀ + β h) - w t₀) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    ((isBigO_sub_of_hasDerivAt hw).comp_tendsto hβ_tendsto).trans hβ
  have hpair_tendsto :
      Tendsto (fun h : ℝ ↦ (x (t₀ + α h), w (t₀ + β h))) (𝓝 0) (𝓝 (x t₀, w t₀)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact hx.continuousAt.tendsto.comp ((tendsto_add_nhds_zero t₀).comp hα_tendsto)
    · exact hw.continuousAt.tendsto.comp ((tendsto_add_nhds_zero t₀).comp hβ_tendsto)
  have hf_comp := hf.isBigO_sub.comp_tendsto hpair_tendsto
  have hf_sub :
      (fun h : ℝ ↦ fdot (x (t₀ + α h)) (w (t₀ + β h)) - fdot (x t₀) (w t₀)) =O[𝓝 0]
        (fun h : ℝ ↦ (x (t₀ + α h) - x t₀, w (t₀ + β h) - w t₀)) :=
    hf_comp.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
  have hpair_O :
      (fun h : ℝ ↦ (x (t₀ + α h) - x t₀, w (t₀ + β h) - w t₀)) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    rw [isBigO_iff] at hx_shift hw_shift ⊢
    obtain ⟨C₁, hC₁⟩ := hx_shift
    obtain ⟨C₂, hC₂⟩ := hw_shift
    refine ⟨max C₁ C₂, ?_⟩
    filter_upwards [hC₁, hC₂] with h h₁ h₂
    rw [Prod.norm_def]
    exact max_le (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)))
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)))
  exact hf_sub.trans hpair_O

end TaylorCompSpaces

/-! ### Section 2: Decoupled First-Order Bilateral Multibody Integration Scheme -/

section BilateralDefs

variable {ι_q ι_v ι_c : Type*}

/-- Inverse implicit bilateral constraint operator
$Y(h) = (I + \hat{M}_0^{-1}(h^2 K_0 + h B_0))^{-1}$. -/
noncomputable def bilateralY [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ) (h : ℝ) :
    Matrix ι_c ι_c ℝ :=
  (bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀))⁻¹

lemma bilateralY_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ) (h : ℝ) :
    bilateralY M₀ G₀ K₀ B₀ h =
      (bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀))⁻¹ := rfl

@[simp, grind =]
lemma bilateralY_zero_step [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ) :
    bilateralY M₀ G₀ K₀ B₀ 0 = 1 := by
  simp [bilateralY_def]

/-- Decoupled implicit update for the constraint velocity
$\dot{\phi}_1 = Y(h)(\dot{\phi}_0 - h \hat{M}_0^{-1} K_0 \phi_0 + h G_0 M_0^{-1} f_0)$. -/
noncomputable def bilateralStepPhiDot [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v]
    [DecidableEq ι_c] (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ)
    (K₀ B₀ : Matrix ι_c ι_c ℝ) (f₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  bilateralY M₀ G₀ K₀ B₀ h *ᵥ
    (φDot₀ - h • ((effectiveCompliance M₀ G₀ * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀))

lemma bilateralStepPhiDot_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) :
    bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h =
      bilateralY M₀ G₀ K₀ B₀ h *ᵥ
        (φDot₀ - h • ((effectiveCompliance M₀ G₀ * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀)) := rfl

@[simp, grind =]
lemma bilateralStepPhiDot_zero_step [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v]
    [DecidableEq ι_c] (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ)
    (K₀ B₀ : Matrix ι_c ι_c ℝ) (f₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) :
    bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ 0 = φDot₀ := by
  simp [bilateralStepPhiDot_def]

/-- Decoupled implicit update for the constraint deformation
$\phi_1 = \phi_0 + h \dot{\phi}_1$. -/
noncomputable def bilateralStepPhi [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  φ₀ + h • bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h

lemma bilateralStepPhi_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) :
    bilateralStepPhi M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h =
      φ₀ + h • bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h := rfl

@[simp, grind =]
lemma bilateralStepPhi_zero_step [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) :
    bilateralStepPhi M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ 0 = φ₀ := by
  simp [bilateralStepPhi_def]

/-- Bilateral constraint force computed from the implicit constraint step:
$\lambda_1 = -K_0 \phi_1 - B_0 \dot{\phi}_1 - \hat{M}_0 \dot{G}_0 v_0$. -/
noncomputable def bilateralStepLambda [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v]
    [DecidableEq ι_c] (M₀ : Matrix ι_v ι_v ℝ) (G₀ Gdot₀ : Matrix ι_c ι_v ℝ)
    (K₀ B₀ : Matrix ι_c ι_c ℝ) (f₀ v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  -(K₀ *ᵥ bilateralStepPhi M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h) -
    B₀ *ᵥ bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h -
    (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀

lemma bilateralStepLambda_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ Gdot₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) :
    bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ h =
      -(K₀ *ᵥ bilateralStepPhi M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h) -
        B₀ *ᵥ bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h -
        (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀ := rfl

@[simp, grind =]
lemma bilateralStepLambda_zero_step [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v]
    [DecidableEq ι_c] (M₀ : Matrix ι_v ι_v ℝ) (G₀ Gdot₀ : Matrix ι_c ι_v ℝ)
    (K₀ B₀ : Matrix ι_c ι_c ℝ) (f₀ v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) :
    bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ 0 =
      -(K₀ *ᵥ φ₀) - B₀ *ᵥ φDot₀ - (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀ := by
  simp [bilateralStepLambda_def]

/-- Explicit multibody generalized velocity update using the implicitly computed constraint force:
$v_1 = v_0 + h M_0^{-1} (G_0^\top \lambda_1 + f_0)$. -/
noncomputable def bilateralStepV [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ Gdot₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) : ι_v → ℝ :=
  v₀ + h • (M₀⁻¹ *ᵥ
    (G₀ᵀ *ᵥ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ h + f₀))

lemma bilateralStepV_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ Gdot₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) :
    bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ h =
      v₀ + h • (M₀⁻¹ *ᵥ
        (G₀ᵀ *ᵥ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ h + f₀)) := rfl

@[simp, grind =]
lemma bilateralStepV_zero_step [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M₀ : Matrix ι_v ι_v ℝ) (G₀ Gdot₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ)
    (f₀ v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) :
    bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ 0 = v₀ := by
  simp [bilateralStepV_def]

/-- Semi-explicit multibody generalized coordinate update:
$q_1 = q_0 + h N_0 v_1$. -/
def bilateralStepQ [Fintype ι_v] (N₀ : Matrix ι_q ι_v ℝ) (q₀ : ι_q → ℝ) (v₁ : ι_v → ℝ)
    (h : ℝ) : ι_q → ℝ :=
  q₀ + h • (N₀ *ᵥ v₁)

lemma bilateralStepQ_def [Fintype ι_v] (N₀ : Matrix ι_q ι_v ℝ) (q₀ : ι_q → ℝ) (v₁ : ι_v → ℝ)
    (h : ℝ) :
    bilateralStepQ N₀ q₀ v₁ h = q₀ + h • (N₀ *ᵥ v₁) := rfl

@[simp, grind =]
lemma bilateralStepQ_zero_step [Fintype ι_v] (N₀ : Matrix ι_q ι_v ℝ) (q₀ : ι_q → ℝ)
    (v₁ : ι_v → ℝ) :
    bilateralStepQ N₀ q₀ v₁ 0 = q₀ := by
  simp [bilateralStepQ_def]

end BilateralDefs

/-! ### Section 3: Algebraic 3-Block Elimination and Small-Step Continuity -/

section EliminationAndContinuity

variable {ι_v ι_c : Type*} [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]

/-- Exact algebraic reduction of the coupled 3-block bilateral linear system: when
$\hat{M}_0^{-1} = G_0 M_0^{-1} G_0^\top$ and $A(h) = I + \hat{M}_0^{-1}(h^2 K_0 + h B_0)$ are
nonsingular, a triple $(\phi_1, \dot{\phi}_1, \lambda_1)$ satisfies the 3-block equations
$\phi_1 = \phi_0 + h \dot{\phi}_1$,
$\dot{\phi}_1 = \dot{\phi}_0 + h (G_0 M_0^{-1} (G_0^\top \lambda_1 + f_0) + \dot{G}_0 v_0)$, and
$\lambda_1 = -K_0 \phi_1 - B_0 \dot{\phi}_1 - \hat{M}_0 \dot{G}_0 v_0$
if and only if $\dot{\phi}_1$, $\phi_1$, and $\lambda_1$ are given by `bilateralStepPhiDot`,
`bilateralStepPhi`, and `bilateralStepLambda`. -/
theorem bilateral_3block_iff {M₀ : Matrix ι_v ι_v ℝ} {G₀ Gdot₀ : Matrix ι_c ι_v ℝ}
    {K₀ B₀ : Matrix ι_c ι_c ℝ} {f₀ v₀ : ι_v → ℝ} {φ₀ φDot₀ φ₁ φDot₁ lam₁ : ι_c → ℝ} {h : ℝ}
    (hW : IsUnit (effectiveCompliance M₀ G₀).det)
    (hA : IsUnit (bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)).det) :
    (φ₁ = φ₀ + h • φDot₁ ∧
      φDot₁ = φDot₀ + h • ((G₀ * M₀⁻¹) *ᵥ (G₀ᵀ *ᵥ lam₁ + f₀) + Gdot₀ *ᵥ v₀) ∧
      lam₁ = -(K₀ *ᵥ φ₁) - B₀ *ᵥ φDot₁ - (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀) ↔
      (φDot₁ = bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h ∧
        φ₁ = bilateralStepPhi M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h ∧
        lam₁ = bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ h) := by
  set W := effectiveCompliance M₀ G₀
  set A := bilateralLinOp W (h ^ 2 • K₀ + h • B₀)
  have hW_mul : W * effectiveInertia M₀ G₀ = 1 :=
    effectiveCompliance_mul_effectiveInertia hW
  have hkey : ∀ u : ι_c → ℝ,
      (G₀ * M₀⁻¹) *ᵥ (G₀ᵀ *ᵥ (-(K₀ *ᵥ (φ₀ + h • u)) - B₀ *ᵥ u -
          (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀) + f₀) + Gdot₀ *ᵥ v₀ =
        -((W * K₀) *ᵥ φ₀) - h • ((W * K₀) *ᵥ u) - (W * B₀) *ᵥ u + (G₀ * M₀⁻¹) *ᵥ f₀ := by
    intro u
    have hcancel : W *ᵥ ((effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀) = Gdot₀ *ᵥ v₀ := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW_mul, Matrix.one_mul]
    have hGMG : (G₀ * M₀⁻¹) *ᵥ (G₀ᵀ *ᵥ (-(K₀ *ᵥ (φ₀ + h • u)) - B₀ *ᵥ u -
          (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀)) =
        W *ᵥ (-(K₀ *ᵥ (φ₀ + h • u)) - B₀ *ᵥ u -
          (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v₀) := by
      rw [Matrix.mulVec_mulVec, ← effectiveCompliance_def]
    rw [Matrix.mulVec_add, hGMG]
    simp only [Matrix.mulVec_sub, hcancel, Matrix.mulVec_neg, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    abel
  have hA_mulVec : ∀ u : ι_c → ℝ,
      A *ᵥ u = u + h • (h • ((W * K₀) *ᵥ u) + (W * B₀) *ᵥ u) := by
    intro u
    change bilateralLinOp W (h ^ 2 • K₀ + h • B₀) *ᵥ u =
      u + h • (h • ((W * K₀) *ᵥ u) + (W * B₀) *ᵥ u)
    rw [bilateralLinOp_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, sq, mul_smul]
    change u + (h • h • ((W * K₀) *ᵥ u) + h • ((W * B₀) *ᵥ u)) =
      u + h • (h • ((W * K₀) *ᵥ u) + (W * B₀) *ᵥ u)
    rw [smul_add]
  constructor
  · rintro ⟨hφ₁, hφDot₁, hlam₁⟩
    have hlin : A *ᵥ φDot₁ = φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀) := by
      rw [hlam₁, hφ₁, hkey φDot₁] at hφDot₁
      rw [hA_mulVec]
      calc
        φDot₁ + h • (h • ((W * K₀) *ᵥ φDot₁) + (W * B₀) *ᵥ φDot₁)
            = (φDot₀ + h • (-((W * K₀) *ᵥ φ₀) - h • ((W * K₀) *ᵥ φDot₁) -
                (W * B₀) *ᵥ φDot₁ + (G₀ * M₀⁻¹) *ᵥ f₀)) +
              h • (h • ((W * K₀) *ᵥ φDot₁) + (W * B₀) *ᵥ φDot₁) := by rw [← hφDot₁]
        _ = φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀) := by
          simp only [smul_add, smul_sub, smul_neg]
          abel
    have hφDot_eq : φDot₁ = bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h := by
      rw [bilateralStepPhiDot_def, bilateralY_def]
      change φDot₁ = A⁻¹ *ᵥ (φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀))
      rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    have hφ_eq : φ₁ = bilateralStepPhi M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h := by
      rw [hφ₁, hφDot_eq, bilateralStepPhi_def]
    have hlam_eq : lam₁ = bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ v₀ φ₀ φDot₀ h := by
      rw [hlam₁, hφ_eq, hφDot_eq, bilateralStepLambda_def]
    exact ⟨hφDot_eq, hφ_eq, hlam_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    let u := bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ φ₀ φDot₀ h
    have hAu : A *ᵥ u = φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀) := by
      change A *ᵥ (A⁻¹ *ᵥ (φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀))) =
        φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
    rw [bilateralStepLambda_def, bilateralStepPhi_def, hkey u]
    rw [hA_mulVec u] at hAu
    calc
      u = (u + h • (h • ((W * K₀) *ᵥ u) + (W * B₀) *ᵥ u)) -
            h • (h • ((W * K₀) *ᵥ u) + (W * B₀) *ᵥ u) := by abel
      _ = (φDot₀ - h • ((W * K₀) *ᵥ φ₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀)) -
            h • (h • ((W * K₀) *ᵥ u) + (W * B₀) *ᵥ u) := by rw [hAu]
      _ = φDot₀ + h • (-((W * K₀) *ᵥ φ₀) - h • ((W * K₀) *ᵥ u) -
            (W * B₀) *ᵥ u + (G₀ * M₀⁻¹) *ᵥ f₀) := by
        simp only [smul_add, smul_sub, smul_neg]
        abel

private lemma continuous_bilateralStepMatrix (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ)
    (K₀ B₀ : Matrix ι_c ι_c ℝ) :
    Continuous (fun h : ℝ ↦ bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)) := by
  have hfun : (fun h : ℝ ↦ bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)) =
      fun h : ℝ ↦ 1 + effectiveCompliance M₀ G₀ * (h ^ 2 • K₀ + h • B₀) := by
    ext h i j
    rw [bilateralLinOp_def]
  rw [hfun]
  fun_prop

/-- For any inertia matrix $M_0$, Jacobian $G_0$, stiffness $K_0$, and damping $B_0$, the implicit
bilateral step matrix $A(h) = I + \hat{M}_0^{-1}(h^2 K_0 + h B_0)$ has unit determinant on a
neighborhood of $h = 0$. -/
theorem eventually_isUnit_det_bilateralStepMatrix (M₀ : Matrix ι_v ι_v ℝ)
    (G₀ : Matrix ι_c ι_v ℝ) (K₀ B₀ : Matrix ι_c ι_c ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      IsUnit (bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)).det := by
  have hcont : Continuous (fun h : ℝ ↦
      (bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)).det) :=
    (continuous_bilateralStepMatrix M₀ G₀ K₀ B₀).matrix_det
  have hopen : IsOpen {x : ℝ | IsUnit x} := by
    simpa [isUnit_iff_ne_zero] using isOpen_ne (x := (0 : ℝ))
  have hmem : (0 : ℝ) ∈ (fun h : ℝ ↦
      (bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)).det) ⁻¹'
      {x : ℝ | IsUnit x} := by
    simp
  exact (hopen.preimage hcont).mem_nhds hmem

/-- The inverse bilateral constraint operator $Y(h) = (I + \hat{M}_0^{-1}(h^2 K_0 + h B_0))^{-1}$
converges to the identity matrix $I$ as $h \to 0$. -/
theorem tendsto_bilateralY_nhds_zero (M₀ : Matrix ι_v ι_v ℝ) (G₀ : Matrix ι_c ι_v ℝ)
    (K₀ B₀ : Matrix ι_c ι_c ℝ) :
    Tendsto (bilateralY M₀ G₀ K₀ B₀) (𝓝 0) (𝓝 1) := by
  let A : ℝ → Matrix ι_c ι_c ℝ :=
    fun h ↦ bilateralLinOp (effectiveCompliance M₀ G₀) (h ^ 2 • K₀ + h • B₀)
  have hA_cont : Continuous A := continuous_bilateralStepMatrix M₀ G₀ K₀ B₀
  have hdet_cont : Continuous (fun h : ℝ ↦ (A h).det) := hA_cont.matrix_det
  have hadj_cont : Continuous (fun h : ℝ ↦ (A h).adjugate) := hA_cont.matrix_adjugate
  have hinv_det : Tendsto (fun h : ℝ ↦ ((A h).det)⁻¹) (𝓝 0) (𝓝 (1 : ℝ)⁻¹) := by
    refine (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp ?_
    simpa [A] using hdet_cont.tendsto 0
  have hadj_zero : Tendsto (fun h : ℝ ↦ (A h).adjugate)
      (𝓝 0) (𝓝 (1 : Matrix ι_c ι_c ℝ).adjugate) := by
    simpa [A] using hadj_cont.tendsto 0
  have hsmul := hinv_det.smul hadj_zero
  simp only [inv_one, Matrix.adjugate_one, one_smul] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [eventually_isUnit_det_bilateralStepMatrix M₀ G₀ K₀ B₀] with h hh
  rw [bilateralY_def, Matrix.inv_def, Ring.inverse_eq_inv']

end EliminationAndContinuity

/-! ### Section 4: Theorem 1 — Local Quadratic Truncation Error of the Decoupled Scheme -/

section TruncationTheorem

private lemma isBigO_mulVec_const {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] {l : Filter α}
    (A : Matrix ι₁ ι₂ ℝ) {u : α → ι₂ → ℝ} {g : α → ℝ} (hu : u =O[l] g) :
    (fun x ↦ A *ᵥ u x) =O[l] g := by
  rw [isBigO_pi]
  intro i
  change (fun x ↦ ∑ j ∈ (Finset.univ : Finset ι₂), A i j * u x j) =O[l] g
  refine IsBigO.fun_sum fun j _ ↦ ?_
  have hj : (fun x ↦ u x j) =O[l] g := isBigO_pi.mp hu j
  exact hj.const_mul_left (A i j)

private lemma isBigO_mulVec_tendsto {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : ℝ → Matrix ι₁ ι₂ ℝ} {A₀ : Matrix ι₁ ι₂ ℝ}
    (hA : Tendsto A (𝓝 0) (𝓝 A₀))
    {u : ℝ → ι₂ → ℝ} {g : ℝ → ℝ} (hu : u =O[𝓝 0] g) :
    (fun h ↦ A h *ᵥ u h) =O[𝓝 0] g := by
  rw [isBigO_pi]
  intro i
  change (fun h ↦ ∑ j ∈ (Finset.univ : Finset ι₂), A h i j * u h j) =O[𝓝 0] g
  refine IsBigO.fun_sum fun j _ ↦ ?_
  have hij : Tendsto (fun h ↦ A h i j) (𝓝 0) (𝓝 (A₀ i j)) := by
    have hcont : Continuous (fun M : Matrix ι₁ ι₂ ℝ ↦ M i j) := by fun_prop
    exact (hcont.tendsto A₀).comp hA
  have hbdd : (fun h ↦ A h i j) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := hij.isBigO_one ℝ
  have hj : (fun h ↦ u h j) =O[𝓝 0] g := isBigO_pi.mp hu j
  simpa [one_mul] using hbdd.mul hj

private lemma isBigO_sub_of_sq_sub_and_O1 {E : Type*} [NormedAddCommGroup E]
    {a u : ℝ → E} {a₀ : E}
    (hsq : (fun h : ℝ ↦ a h - u h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (ha : (fun h : ℝ ↦ a h - a₀) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ u h - a₀) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  have hu_a : (fun h : ℝ ↦ u h - a h) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    (hsq.neg_left.congr' (Eventually.of_forall fun _ ↦ neg_sub _ _) EventuallyEq.rfl).trans
      isBigO_id_pow_two
  exact (hu_a.add ha).congr' (Eventually.of_forall fun _ ↦ sub_add_sub_cancel _ _ _)
    EventuallyEq.rfl

/-- Local truncation accuracy of the decoupled first-order bilateral multibody scheme:
at time $t_0$, suppose $M_0$ and $\hat{M}_0^{-1} = G_0 M_0^{-1} G_0^\top$ are nonsingular, the
constraint trajectory $(\phi, \dot{\phi})$ satisfies first-order Taylor expansions with $O(h^2)$
remainder, and the continuous bilateral DAE holds at $t_0$:
- $\ddot{\phi}_0 = G_0 \dot{v}_0 + \dot{G}_0 v(t_0)$,
- $M_0 \dot{v}_0 = G_0^\top \lambda(t_0) + f_0$,
- $\lambda(t_0) = -K_0 \phi(t_0) - B_0 \dot{\phi}(t_0) - \hat{M}_0 \dot{G}_0 v(t_0)$.

Then without computing $q_1$ or $v_1$:
1. $\dot{\phi}(t_0 + h) - \dot{\phi}_1(h) = O(h^2)$,
2. $\phi(t_0 + h) - \phi_1(h) = O(h^2)$,
3. $\lambda_1(h) - \lambda(t_0) = O(h)$,
4. if $v(t_0 + h) - v(t_0) - h \dot{v}_0 = O(h^2)$, then $v(t_0 + h) - v_1(h) = O(h^2)$, and
5. if moreover $q(t_0 + h) - q(t_0) - h N_0 v(t_0) = O(h^2)$, then
   $q(t_0 + h) - q_1(h) = O(h^2)$. -/
theorem bilateral_decoupled_truncation_error
    {ι_q ι_v ι_c : Type*} [Fintype ι_q] [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    {q : ℝ → ι_q → ℝ} {v : ℝ → ι_v → ℝ} {φ φDot lam : ℝ → ι_c → ℝ}
    {N₀ : Matrix ι_q ι_v ℝ} {M₀ : Matrix ι_v ι_v ℝ} {G₀ Gdot₀ : Matrix ι_c ι_v ℝ}
    {K₀ B₀ : Matrix ι_c ι_c ℝ} {f₀ vDot₀ : ι_v → ℝ} {φDDot₀ : ι_c → ℝ} {t₀ : ℝ}
    (hM : IsUnit M₀.det) (hW : IsUnit (effectiveCompliance M₀ G₀).det)
    (hφ_taylor :
      (fun h : ℝ ↦ φ (t₀ + h) - φ t₀ - h • φDot t₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hφDot_taylor :
      (fun h : ℝ ↦ φDot (t₀ + h) - φDot t₀ - h • φDDot₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2))
    (hφDDot_eq : φDDot₀ = G₀ *ᵥ vDot₀ + Gdot₀ *ᵥ v t₀)
    (hvDot_eq : M₀ *ᵥ vDot₀ = G₀ᵀ *ᵥ lam t₀ + f₀)
    (hlam_eq : lam t₀ = -(K₀ *ᵥ φ t₀) - B₀ *ᵥ φDot t₀ -
      (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v t₀) :
    ((fun h : ℝ ↦ φDot (t₀ + h) -
        bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ φ (t₀ + h) -
        bilateralStepPhi M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam t₀) =O[𝓝 0] (fun h : ℝ ↦ h)) ∧
    (((fun h : ℝ ↦ v (t₀ + h) - v t₀ - h • vDot₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) →
      (fun h : ℝ ↦ v (t₀ + h) -
        bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2)) ∧
    (((fun h : ℝ ↦ v (t₀ + h) - v t₀ - h • vDot₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) →
      ((fun h : ℝ ↦ q (t₀ + h) - q t₀ - h • (N₀ *ᵥ v t₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) →
      (fun h : ℝ ↦ q (t₀ + h) -
        bilateralStepQ N₀ (q t₀)
          (bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2)) := by
  set W := effectiveCompliance M₀ G₀
  have hW_mul : W * effectiveInertia M₀ G₀ = 1 :=
    effectiveCompliance_mul_effectiveInertia hW
  have hvDot_inv : vDot₀ = M₀⁻¹ *ᵥ (G₀ᵀ *ᵥ lam t₀ + f₀) := by
    rw [← hvDot_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₀ hM, Matrix.one_mulVec]
  have hφDDot_reduced :
      φDDot₀ = -((W * K₀) *ᵥ φ t₀) - (W * B₀) *ᵥ φDot t₀ + (G₀ * M₀⁻¹) *ᵥ f₀ := by
    have hcancel : W *ᵥ ((effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v t₀) = Gdot₀ *ᵥ v t₀ := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW_mul, Matrix.one_mul]
    have hGMG : G₀ *ᵥ (M₀⁻¹ *ᵥ (G₀ᵀ *ᵥ lam t₀ + f₀)) =
        W *ᵥ lam t₀ + (G₀ * M₀⁻¹) *ᵥ f₀ := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← effectiveCompliance_def]
    rw [hφDDot_eq, hvDot_inv, hGMG, hlam_eq]
    simp only [Matrix.mulVec_sub, hcancel, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    abel
  have hφDot_O1 : (fun h : ℝ ↦ φDot (t₀ + h) - φDot t₀) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    isBigO_comp_sub_of_taylor (x := id) (f := φDot) hφDot_taylor
  have hres :
      (fun h : ℝ ↦ bilateralLinOp W (h ^ 2 • K₀ + h • B₀) *ᵥ φDot (t₀ + h) -
          (φDot t₀ - h • ((W * K₀) *ᵥ φ t₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀))) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2) := by
    have hterm_K :
        (fun h : ℝ ↦ h ^ 2 • ((W * K₀) *ᵥ φDot (t₀ + h))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
      have h1 : (fun h : ℝ ↦ φDot (t₀ + h) - φDot t₀) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        hφDot_O1.trans (tendsto_id.isBigO_one ℝ)
      have h2 : (fun _ : ℝ ↦ φDot t₀) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_const_const (φDot t₀) one_ne_zero (𝓝 0)
      have hφDot_bdd : (fun h : ℝ ↦ φDot (t₀ + h)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (h1.add h2).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
      simpa [mul_one] using (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).smul
        (isBigO_mulVec_const (W * K₀) hφDot_bdd)
    have hterm_B :
        (fun h : ℝ ↦ h • ((W * B₀) *ᵥ (φDot (t₀ + h) - φDot t₀))) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ 2) := by
      have hWB := isBigO_mulVec_const (W * B₀) hφDot_O1
      simpa [smul_zero, sub_zero] using isBigO_sq_smul_sub_of_isBigO
        (a := fun h ↦ (W * B₀) *ᵥ (φDot (t₀ + h) - φDot t₀)) (a₀ := 0) (by simpa using hWB)
    refine ((hφDot_taylor.add hterm_K).add hterm_B).congr' ?_ EventuallyEq.rfl
    filter_upwards with h
    rw [bilateralLinOp_def]
    change (φDot (t₀ + h) - φDot t₀ - h • φDDot₀ +
        h ^ 2 • ((W * K₀) *ᵥ φDot (t₀ + h))) +
        h • ((W * B₀) *ᵥ (φDot (t₀ + h) - φDot t₀)) =
      (1 + W * (h ^ 2 • K₀ + h • B₀)) *ᵥ φDot (t₀ + h) -
        (φDot t₀ - h • ((W * K₀) *ᵥ φ t₀) + h • ((G₀ * M₀⁻¹) *ᵥ f₀))
    rw [hφDDot_reduced, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
    simp only [smul_add, smul_sub, smul_neg]
    abel
  have h1 :
      (fun h : ℝ ↦ φDot (t₀ + h) -
        bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    refine (isBigO_mulVec_tendsto (tendsto_bilateralY_nhds_zero M₀ G₀ K₀ B₀) hres).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_isUnit_det_bilateralStepMatrix M₀ G₀ K₀ B₀] with h hh
    rw [Matrix.mulVec_sub, bilateralY_def, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hh, Matrix.one_mulVec, bilateralStepPhiDot_def, bilateralY_def]
  have hu_diff_O1 := isBigO_sub_of_sq_sub_and_O1 h1 hφDot_O1
  have h2 :
      (fun h : ℝ ↦ φ (t₀ + h) -
        bilateralStepPhi M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    simpa [bilateralStepPhi_def] using isBigO_sq_sub_euler_perturbed hφ_taylor hu_diff_O1
  have hφ1_diff_O1 :
      (fun h : ℝ ↦ bilateralStepPhi M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h - φ t₀) =O[𝓝 0]
        (fun h : ℝ ↦ h) :=
    isBigO_sub_of_sq_sub_and_O1 h2
      (isBigO_comp_sub_of_taylor (x := fun t : ℝ ↦ t) (f := φ) hφ_taylor)
  have h3 :
      (fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam t₀) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    refine ((isBigO_mulVec_const K₀ hφ1_diff_O1).neg_left.sub
      (isBigO_mulVec_const B₀ hu_diff_O1)).congr' ?_ EventuallyEq.rfl
    filter_upwards with h
    rw [bilateralStepLambda_def, hlam_eq, Matrix.mulVec_sub, Matrix.mulVec_sub]
    abel
  have h4 :
      ((fun h : ℝ ↦ v (t₀ + h) - v t₀ - h • vDot₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) →
      (fun h : ℝ ↦ v (t₀ + h) -
        bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2) := fun hv_taylor ↦ by
    have hslope :
        (fun h : ℝ ↦ M₀⁻¹ *ᵥ (G₀ᵀ *ᵥ
            bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h + f₀) -
          vDot₀) =O[𝓝 0] (fun h : ℝ ↦ h) := by
      refine (isBigO_mulVec_const (M₀⁻¹ * G₀ᵀ) h3).congr' ?_ EventuallyEq.rfl
      filter_upwards with h
      rw [hvDot_inv, Matrix.mulVec_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_sub]
      abel
    simpa [bilateralStepV_def] using isBigO_sq_sub_euler_perturbed hv_taylor hslope
  have h5 :
      ((fun h : ℝ ↦ v (t₀ + h) - v t₀ - h • vDot₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) →
      ((fun h : ℝ ↦ q (t₀ + h) - q t₀ - h • (N₀ *ᵥ v t₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) →
      (fun h : ℝ ↦ q (t₀ + h) -
        bilateralStepQ N₀ (q t₀)
          (bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2) := fun hv_taylor hq_taylor ↦ by
    have hv1_diff_O1 :
        (fun h : ℝ ↦ bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
          v t₀) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      isBigO_sub_of_sq_sub_and_O1 (h4 hv_taylor)
        (isBigO_comp_sub_of_taylor (x := fun t : ℝ ↦ t) (f := v) hv_taylor)
    have hN_slope :
        (fun h : ℝ ↦ N₀ *ᵥ bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
          N₀ *ᵥ v t₀) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      (isBigO_mulVec_const N₀ hv1_diff_O1).congr'
        (Eventually.of_forall fun _ ↦ Matrix.mulVec_sub _ _ _) EventuallyEq.rfl
    simpa [bilateralStepQ_def] using isBigO_sq_sub_euler_perturbed hq_taylor hN_slope
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Differentiable-trajectory formulation of local truncation accuracy: if the multibody and
constraint trajectories $(q, v, \phi, \dot{\phi}, \lambda)$ satisfy local `HasDerivAt` regularity
around $t_0$ and obey the coupled bilateral DAE at $t_0$, then the decoupled bilateral step
achieves local $O(h^2)$ truncation error in $\dot{\phi}$, $\phi$, $v$, and $q$, and local $O(h)$
accuracy in $\lambda$ both relative to $\lambda(t_0)$ and relative to $\lambda(t_0 + h)$. -/
theorem bilateral_decoupled_truncation_error_of_hasDerivAt
    {ι_q ι_v ι_c : Type*} [Fintype ι_q] [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    {q qDot : ℝ → ι_q → ℝ} {v vDot : ℝ → ι_v → ℝ} {φ φDot φDDot lam : ℝ → ι_c → ℝ}
    {qDDot₀ : ι_q → ℝ} {vDDot₀ : ι_v → ℝ} {φTDot₀ lamDot₀ : ι_c → ℝ}
    {N₀ : Matrix ι_q ι_v ℝ} {M₀ : Matrix ι_v ι_v ℝ} {G₀ Gdot₀ : Matrix ι_c ι_v ℝ}
    {K₀ B₀ : Matrix ι_c ι_c ℝ} {f₀ : ι_v → ℝ} {t₀ : ℝ}
    (hM : IsUnit M₀.det) (hW : IsUnit (effectiveCompliance M₀ G₀).det)
    (hq : ∀ᶠ t in 𝓝 t₀, HasDerivAt q (qDot t) t) (hq' : HasDerivAt qDot qDDot₀ t₀)
    (hv : ∀ᶠ t in 𝓝 t₀, HasDerivAt v (vDot t) t) (hv' : HasDerivAt vDot vDDot₀ t₀)
    (hφ : ∀ᶠ t in 𝓝 t₀, HasDerivAt φ (φDot t) t)
    (hφDot : ∀ᶠ t in 𝓝 t₀, HasDerivAt φDot (φDDot t) t)
    (hφDDot : HasDerivAt φDDot φTDot₀ t₀)
    (hlam : HasDerivAt lam lamDot₀ t₀)
    (hqDot_eq : qDot t₀ = N₀ *ᵥ v t₀)
    (hφDDot_eq : φDDot t₀ = G₀ *ᵥ vDot t₀ + Gdot₀ *ᵥ v t₀)
    (hvDot_eq : M₀ *ᵥ vDot t₀ = G₀ᵀ *ᵥ lam t₀ + f₀)
    (hlam_eq : lam t₀ = -(K₀ *ᵥ φ t₀) - B₀ *ᵥ φDot t₀ -
      (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v t₀) :
    ((fun h : ℝ ↦ φDot (t₀ + h) -
        bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ φ (t₀ + h) -
        bilateralStepPhi M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam t₀) =O[𝓝 0] (fun h : ℝ ↦ h)) ∧
    ((fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam (t₀ + h)) =O[𝓝 0] (fun h : ℝ ↦ h)) ∧
    ((fun h : ℝ ↦ v (t₀ + h) -
        bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ q (t₀ + h) -
        bilateralStepQ N₀ (q t₀)
          (bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2)) := by
  have hφDot_at : HasDerivAt φDot (φDDot t₀) t₀ := hφDot.self_of_nhds
  have hφ_taylor :
      (fun h : ℝ ↦ φ (t₀ + h) - φ t₀ - h • φDot t₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv hφ hφDot_at
  have hφDot_taylor :
      (fun h : ℝ ↦ φDot (t₀ + h) - φDot t₀ - h • φDDot t₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv hφDot hφDDot
  have hv_taylor :
      (fun h : ℝ ↦ v (t₀ + h) - v t₀ - h • vDot t₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv hv hv'
  have hq_taylor :
      (fun h : ℝ ↦ q (t₀ + h) - q t₀ - h • (N₀ *ᵥ v t₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    rw [← hqDot_eq]
    exact isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv hq hq'
  obtain ⟨h1, h2, h3, h4, h5⟩ := bilateral_decoupled_truncation_error
    (q := q) (v := v) (N₀ := N₀) hM hW hφ_taylor hφDot_taylor hφDDot_eq hvDot_eq hlam_eq
  have hlam_shift : (fun h : ℝ ↦ lam (t₀ + h) - lam t₀) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    isBigO_sub_of_hasDerivAt hlam
  have h3_shift :
      (fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam (t₀ + h)) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    refine (h3.sub hlam_shift).congr' ?_ EventuallyEq.rfl
    filter_upwards with h
    abel
  exact ⟨h1, h2, h3, h3_shift, h4 hv_taylor, h5 hv_taylor hq_taylor⟩

/-- Specialization of `bilateral_decoupled_truncation_error_of_hasDerivAt` to the 2D absolute
pendulum (`pendulumConstraint`, `pendulumJacobian`, mass $m > 0$, rotational inertia $I_b > 0$,
and nonnegative diagonal stiffness and damping matrices): automatic nonsingularity of $M_0$,
$\hat{M}_0^{-1}$, and $I + \hat{M}_0^{-1}(h^2 K_0 + h B_0)$ (for all $h \ge 0$), together with
quadratic $O(h^2)$ local truncation error in $\dot{\phi}$, $\phi$, $v$, and $q$ and $O(h)$
accuracy in $\lambda$. -/
theorem pendulum_decoupled_truncation_error
    {m I_b : ℝ} (hm : 0 < m) (hI : 0 < I_b) {k b : Fin 2 → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i) (u : Fin 2 → ℝ)
    {q v vDot : ℝ → Fin 3 → ℝ} {φDDot lam : ℝ → Fin 2 → ℝ}
    {vDDot₀ : Fin 3 → ℝ} {φTDot₀ lamDot₀ : Fin 2 → ℝ}
    {Gdot₀ : Matrix (Fin 2) (Fin 3) ℝ} {f₀ : Fin 3 → ℝ} {t₀ : ℝ}
    (hq : ∀ᶠ t in 𝓝 t₀, HasDerivAt q (v t) t)
    (hv : ∀ᶠ t in 𝓝 t₀, HasDerivAt v (vDot t) t) (hv' : HasDerivAt vDot vDDot₀ t₀)
    (hφDot : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s ↦ pendulumJacobian u (q s) *ᵥ v s) (φDDot t) t)
    (hφDDot : HasDerivAt φDDot φTDot₀ t₀)
    (hlam : HasDerivAt lam lamDot₀ t₀)
    (hφDDot_eq : φDDot t₀ = pendulumJacobian u (q t₀) *ᵥ vDot t₀ + Gdot₀ *ᵥ v t₀)
    (hvDot_eq : Matrix.diagonal ![m, m, I_b] *ᵥ vDot t₀ =
      (pendulumJacobian u (q t₀))ᵀ *ᵥ lam t₀ + f₀)
    (hlam_eq : lam t₀ = bilateralConstraintForce (Matrix.diagonal ![m, m, I_b])
      (pendulumJacobian u (q t₀)) Gdot₀ (Matrix.diagonal k) (Matrix.diagonal b)
      (v t₀) (pendulumConstraint u (q t₀)) (pendulumJacobian u (q t₀) *ᵥ v t₀)) :
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![m, m, I_b]
    let G₀ : Matrix (Fin 2) (Fin 3) ℝ := pendulumJacobian u (q t₀)
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal k
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal b
    let φ : ℝ → Fin 2 → ℝ := fun s ↦ pendulumConstraint u (q s)
    let φDot : ℝ → Fin 2 → ℝ := fun s ↦ pendulumJacobian u (q s) *ᵥ v s
    (∀ h : ℝ, 0 ≤ h → IsUnit (bilateralLinOp (effectiveCompliance M₀ G₀)
      (h ^ 2 • K₀ + h • B₀)).det) ∧
    ((fun h : ℝ ↦ φDot (t₀ + h) -
        bilateralStepPhiDot M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ φ (t₀ + h) -
        bilateralStepPhi M₀ G₀ K₀ B₀ f₀ (φ t₀) (φDot t₀) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam t₀) =O[𝓝 0] (fun h : ℝ ↦ h)) ∧
    ((fun h : ℝ ↦ bilateralStepLambda M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h -
        lam (t₀ + h)) =O[𝓝 0] (fun h : ℝ ↦ h)) ∧
    ((fun h : ℝ ↦ v (t₀ + h) -
        bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2)) ∧
    ((fun h : ℝ ↦ q (t₀ + h) -
        bilateralStepQ (1 : Matrix (Fin 3) (Fin 3) ℝ) (q t₀)
          (bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v t₀) (φ t₀) (φDot t₀) h) h) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2)) := by
  intro M₀ G₀ K₀ B₀ φ φDot
  have hM : IsUnit M₀.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact IsUnit.mul (IsUnit.mul hm.ne'.isUnit hm.ne'.isUnit) hI.ne'.isUnit
  have hW : IsUnit (effectiveCompliance M₀ G₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_pendulum_effectiveCompliance hm hI u (q t₀)).isUnit
  have hφ : ∀ᶠ t in 𝓝 t₀, HasDerivAt φ (φDot t) t :=
    hq.mono fun s hs ↦ hasDerivAt_pendulumConstraint_comp u hs
  have hv_at : HasDerivAt v (vDot t₀) t₀ := hv.self_of_nhds
  have hqDot_eq : v t₀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v t₀ := by simp
  have hlam_eq' : lam t₀ = -(K₀ *ᵥ φ t₀) - B₀ *ᵥ φDot t₀ -
      (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v t₀ := by
    rw [hlam_eq, bilateralConstraintForce_def]
    congr 1
    exact Matrix.mulVec_mulVec _ _ _
  obtain ⟨h1, h2, h3, h3', h4, h5⟩ := bilateral_decoupled_truncation_error_of_hasDerivAt
    (qDot := v) (qDDot₀ := vDot t₀) (N₀ := 1)
    hM hW hq hv_at hv hv' hφ hφDot hφDDot hlam hqDot_eq hφDDot_eq hvDot_eq hlam_eq'
  exact ⟨fun _ hh ↦ (isUnit_det_pendulum_bilateral hm hI hh hk hb u (q t₀)).1,
    h1, h2, h3, h3', h4, h5⟩

/-- Concrete non-degenerate harmonic-oscillator witness jointly inhabiting every hypothesis of
`bilateral_decoupled_truncation_error_of_hasDerivAt`: a unit-mass 1D body attached to a
unit-stiffness bilateral spring ($q(t) = \phi(t) = \cos t$, $v(t) = \dot{\phi}(t) = -\sin t$,
$\lambda(t) = -\cos t$) at $t_0 = 0$ with $q(0) = 1 \neq 0$ and $\lambda(0) = -1 \neq 0$. -/
theorem exists_bilateral_dae_trajectory_witness :
    ∃ (q qDot v vDot φ φDot φDDot lam : ℝ → Fin 1 → ℝ)
      (qDDot₀ vDDot₀ φTDot₀ lamDot₀ : Fin 1 → ℝ)
      (N₀ M₀ G₀ Gdot₀ K₀ B₀ : Matrix (Fin 1) (Fin 1) ℝ) (f₀ : Fin 1 → ℝ),
      q 0 ≠ 0 ∧ lam 0 ≠ 0 ∧ K₀ ≠ 0 ∧
      IsUnit M₀.det ∧ IsUnit (effectiveCompliance M₀ G₀).det ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt q (qDot t) t) ∧ HasDerivAt qDot qDDot₀ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt v (vDot t) t) ∧ HasDerivAt vDot vDDot₀ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φDot t) t) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φDot (φDDot t) t) ∧
      HasDerivAt φDDot φTDot₀ 0 ∧ HasDerivAt lam lamDot₀ 0 ∧
      qDot 0 = N₀ *ᵥ v 0 ∧
      φDDot 0 = G₀ *ᵥ vDot 0 + Gdot₀ *ᵥ v 0 ∧
      M₀ *ᵥ vDot 0 = G₀ᵀ *ᵥ lam 0 + f₀ ∧
      lam 0 = -(K₀ *ᵥ φ 0) - B₀ *ᵥ φDot 0 - (effectiveInertia M₀ G₀ * Gdot₀) *ᵥ v 0 ∧
      ((fun h : ℝ ↦ φ (0 + h) -
          bilateralStepPhi M₀ G₀ K₀ B₀ f₀ (φ 0) (φDot 0) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) ∧
      ((fun h : ℝ ↦ q (0 + h) -
          bilateralStepQ N₀ (q 0)
            (bilateralStepV M₀ G₀ Gdot₀ K₀ B₀ f₀ (v 0) (φ 0) (φDot 0) h) h) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ 2)) := by
  let cVec : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.cos t
  let nsVec : ℝ → Fin 1 → ℝ := fun t _ ↦ -Real.sin t
  let ncVec : ℝ → Fin 1 → ℝ := fun t _ ↦ -Real.cos t
  let sVec : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.sin t
  have hc_deriv : ∀ t : ℝ, HasDerivAt cVec (nsVec t) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_cos t
  have hns_deriv : ∀ t : ℝ, HasDerivAt nsVec (ncVec t) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦ (Real.hasDerivAt_sin t).neg
  have hnc_deriv : ∀ t : ℝ, HasDerivAt ncVec (sVec t) t := fun t ↦
    hasDerivAt_pi.mpr fun _ ↦ by
      have hd := (Real.hasDerivAt_cos t).neg
      rw [neg_neg] at hd
      exact hd
  refine ⟨cVec, nsVec, nsVec, ncVec, cVec, nsVec, ncVec, ncVec,
    ncVec 0, sVec 0, sVec 0, sVec 0,
    1, 1, 1, 0, 1, 0, 0, ?_⟩
  have hM : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by simp
  have hW : IsUnit (effectiveCompliance (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
    rw [effectiveCompliance_one_left, Matrix.one_mul, Matrix.transpose_one, Matrix.det_one]
    exact isUnit_one
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt cVec (nsVec t) t := Eventually.of_forall hc_deriv
  have hq' : HasDerivAt nsVec (ncVec 0) 0 := hns_deriv 0
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt nsVec (ncVec t) t := Eventually.of_forall hns_deriv
  have hv' : HasDerivAt ncVec (sVec 0) 0 := hnc_deriv 0
  have hφDDot : HasDerivAt ncVec (sVec 0) 0 := hnc_deriv 0
  have hqDot_eq : nsVec 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ nsVec 0 := by simp
  have hφDDot_eq : ncVec 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ncVec 0 +
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ nsVec 0 := by simp
  have hvDot_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ncVec 0 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ ncVec 0 + 0 := by simp
  have hlam_eq : ncVec 0 = -((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ cVec 0) -
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ nsVec 0 -
      (effectiveInertia (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 * 0) *ᵥ nsVec 0 := by
    ext i
    simp [ncVec, cVec]
  obtain ⟨_, hφ_err, _, _, _, hq_err⟩ := bilateral_decoupled_truncation_error_of_hasDerivAt
    hM hW hq hq' hv hv' hq hv hφDDot hv' hqDot_eq hφDDot_eq hvDot_eq hlam_eq
  refine ⟨?_, ?_, ?_, hM, hW, hq, hq', hv, hv', hq, hv, hφDDot, hv',
    hqDot_eq, hφDDot_eq, hvDot_eq, hlam_eq, hφ_err, hq_err⟩
  · intro h0
    have hval := congr_fun h0 0
    simp [cVec] at hval
  · intro h0
    have hval := congr_fun h0 0
    simp [ncVec] at hval
  · intro h0
    have hval := congr_fun (congr_fun h0 0) 0
    simp at hval

end TruncationTheorem

end Papers.arxiv_1905_10828
