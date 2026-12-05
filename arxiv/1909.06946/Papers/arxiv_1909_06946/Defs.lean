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

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.MonotoneOperator.SaddleSubdifferential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Point-SAGA for Saddle-Point Problems: Definitions, Proximal Map, and Step Sizes

Core definitions and API for Luo, Chen, Li, Xie, and Zhang (`arXiv:1909.06946v1`),
*A Stochastic Proximal Point Algorithm for Saddle-Point Problems*, Sections 2–4:

1. **Finite-sum saddle objective and proximal operator**: uniform average
   `saddleAvgObj`, the saddle proximal operator `saddleProx` built canonically as
   `MonotoneOperator.resolvent (MonotoneOperator.saddleSubdiff _)`, variational saddle-point
   characterization `saddleProx_eq_iff_isSaddlePointOn`, nonsmooth subgradient inclusion
   `sub_saddleProx_mem_saddleSubdiff`, and smooth first-order equivalence
   `saddleProx_eq_iff_saddleGradOp`.
2. **Algorithm 1 (Point-SAGA for Saddle Point) and uniform tape probability space**:
   extrapolation center `psagaZeta` (`\ref{update:p}`, `\ref{update:q}`), single-step transition
   `psagaStep`, finite-horizon state recursion `psagaState`, uniform product probability measure
   `psagaMeasure` on `Fin k → Fin n`, and Lyapunov energy `psagaLyapunov` (`\ref{eq:Lyap}`).
3. **Optimal step size and Lyapunov coefficients**: `gamOpt` (`\ref{eq:stepsize}`), `cOpt`,
   `alphaOpt`, the exact identity `cOpt = 1 / L ^ 2`, algebraic verification of the parameter
   system `\eqref{eq:para}`, and the condition-number identity for `(μ * gamOpt)⁻¹`.

## Main declarations

- `Papers.arxiv_1909_06946.saddleAvgObj`, `Papers.arxiv_1909_06946.saddleProx`,
  `Papers.arxiv_1909_06946.saddleProx_eq_iff_isSaddlePointOn`,
  `Papers.arxiv_1909_06946.sub_saddleProx_mem_saddleSubdiff`,
  `Papers.arxiv_1909_06946.saddleProx_eq_iff_saddleGradOp`,
  `Papers.arxiv_1909_06946.saddleGradOp_saddleProx_eq`.
- `Papers.arxiv_1909_06946.gamOpt`, `Papers.arxiv_1909_06946.cOpt`,
  `Papers.arxiv_1909_06946.alphaOpt`, `Papers.arxiv_1909_06946.gamOpt_pos`,
  `Papers.arxiv_1909_06946.cOpt_eq_inv_sq`, `Papers.arxiv_1909_06946.cOpt_pos`,
  `Papers.arxiv_1909_06946.alphaOpt_pos`, `Papers.arxiv_1909_06946.alphaOpt_lt_one`,
  `Papers.arxiv_1909_06946.param_eq_one`, `Papers.arxiv_1909_06946.param_eq_two`,
  `Papers.arxiv_1909_06946.inv_mu_mul_gamOpt_eq`.
- `Papers.arxiv_1909_06946.psagaZeta`, `Papers.arxiv_1909_06946.psagaStep`,
  `Papers.arxiv_1909_06946.psagaState`, `Papers.arxiv_1909_06946.psagaMeasure`,
  `Papers.arxiv_1909_06946.isProbabilityMeasure_psagaMeasure`,
  `Papers.arxiv_1909_06946.integral_psagaMeasure_eq_avg`,
  `Papers.arxiv_1909_06946.integral_psagaMeasure_succ`,
  `Papers.arxiv_1909_06946.psagaLyapunov`.

## Source correspondence

Corresponds to `psaga.tex` (, Section
, Algorithm , Theorem  equations
`\eqref{eq:Lyap}` and `\eqref{eq:stepsize}`, and Section  condition-number
formula) and `appendix.tex` (equations `\eqref{ieq:nonexp1}`–
`\eqref{ieq:nonexp4}` and `\eqref{eq:para}`).

## Formalization Notes

None in the declarations of this module (equation `psaga.tex:267-268` gradient-table update
discrepancies are documented and disproved in `Convergence.lean` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1909_06946

/-! ### Finite-Sum Saddle Objective and Proximal Operator -/

section ObjectiveAndProx

/-- Finite-sum saddle-point objective `f(x, y) = n⁻¹ * ∑ i : Fin n, f i x y`. -/
def saddleAvgObj {H₁ H₂ : Type*} {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ) (x : H₁) (y : H₂) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x y

/-- Definitional unfolding of `saddleAvgObj`. -/
theorem saddleAvgObj_def {H₁ H₂ : Type*} {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ) (x : H₁) (y : H₂) :
    saddleAvgObj f x y = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x y := by rfl

@[simp, grind =]
theorem saddleAvgObj_apply {H₁ H₂ : Type*} {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (x : H₁) (y : H₂) :
    saddleAvgObj f x y = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x y := by rfl

/-- Saddle-point proximal operator `prox_f^γ(x, y)` on `WithLp 2 (H₁ × H₂)`, defined
canonically as the resolvent of `MonotoneOperator.saddleSubdiff`. -/
def saddleProx {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (f : H₁ → H₂ → ℝ) (γ : ℝ) (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  MonotoneOperator.resolvent
    (MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal))) γ z

/-- Definitional unfolding of `saddleProx`. -/
theorem saddleProx_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (f : H₁ → H₂ → ℝ) (γ : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    saddleProx f γ z = MonotoneOperator.resolvent
      (MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal))) γ z := by rfl

section ProxChar

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma saddleSubdiff_eq_singleton_saddleGradOp {f : H₁ → H₂ → ℝ}
    {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y)
    (w q : WithLp 2 (H₁ × H₂)) :
    q ∈ MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal)) w ↔
      q = Optimization.saddleGradOp gx gy w := by
  rw [MonotoneOperator.mem_saddleSubdiff_iff]
  have hfst : q.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H₁) (fun x ↦ (f x w.snd : EReal))
      w.fst ↔ q.ofLp.1 = gx w.fst w.snd := by
    exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := fun x ↦ gx x w.snd) (hconv w.snd)
      (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgx w.fst w.snd))
  have hsnd : q.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y ↦ -(f w.fst y : EReal)) w.snd ↔ q.ofLp.2 = -gy w.fst w.snd := by
    have heq : (fun y : H₂ ↦ -(f w.fst y : EReal)) = fun y ↦ ((-f w.fst y : ℝ) : EReal) := by
      ext y; simp
    rw [heq]
    refine TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := fun y ↦ -gy w.fst y) (hconc w.fst).neg ?_
    convert (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy w.fst w.snd)).neg using 1
    ext v
    simp
  rw [show w.ofLp.1 = w.fst from rfl, show w.ofLp.2 = w.snd from rfl, hfst, hsnd]
  constructor
  · rintro ⟨h1, h2⟩
    refine WithLp.ofLp_injective 2 (Prod.ext h1 h2)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Subgradient inclusion for `saddleProx` under separate convex-concavity and semicontinuity:
`γ⁻¹ • (z - saddleProx f γ z) ∈ saddleSubdiff (fun x y ↦ (f x y : EReal)) (saddleProx f γ z)`. -/
theorem sub_saddleProx_mem_saddleSubdiff {f : H₁ → H₂ → ℝ}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hlsc : ∀ y : H₂, LowerSemicontinuous (fun x ↦ f x y))
    (husc : ∀ x : H₁, UpperSemicontinuous (fun y ↦ f x y))
    {γ : ℝ} (hγ : 0 < γ) (z : WithLp 2 (H₁ × H₂)) :
    γ⁻¹ • (z - saddleProx f γ z) ∈
      MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal)) (saddleProx f γ z) :=
  (MonotoneOperator.isMaximalMonotone_saddleSubdiff_of_real hconv hconc hlsc husc).sub_resolvent_mem
    hγ z

/-- Equivalence between `saddleProx f γ z` and Rockafellar's saddle subdifferential inclusion. -/
theorem eq_saddleProx_iff_mem {f : H₁ → H₂ → ℝ}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hlsc : ∀ y : H₂, LowerSemicontinuous (fun x ↦ f x y))
    (husc : ∀ x : H₁, UpperSemicontinuous (fun y ↦ f x y))
    {γ : ℝ} (hγ : 0 < γ) {w z : WithLp 2 (H₁ × H₂)} :
    w = saddleProx f γ z ↔
      γ⁻¹ • (z - w) ∈ MonotoneOperator.saddleSubdiff (fun x y ↦ (f x y : EReal)) w :=
  (MonotoneOperator.isMaximalMonotone_saddleSubdiff_of_real hconv hconc hlsc
    husc).eq_resolvent_iff_mem hγ

private lemma forall_inner_le_iff_isMinOn_add_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {γ : ℝ} (hγ : 0 < γ) (w₀ z₀ : E) :
    (∀ u : E, φ w₀ + ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ ≤ φ u) ↔
      IsMinOn (fun u ↦ φ u + (2 * γ)⁻¹ * ‖u - z₀‖ ^ 2) Set.univ w₀ := by
  rw [isMinOn_univ_iff]
  constructor
  · intro h u
    have hu := h u
    have hsq : ‖u - z₀‖ ^ 2 - ‖w₀ - z₀‖ ^ 2 =
        ‖u - w₀‖ ^ 2 - 2 * ⟪u - w₀, z₀ - w₀⟫_ℝ := by
      have hid : u - z₀ = (u - w₀) - (z₀ - w₀) := by abel
      rw [hid, norm_sub_sq_real, norm_sub_rev z₀ w₀]
      ring
    have hinner : (2 * γ)⁻¹ * (2 * ⟪u - w₀, z₀ - w₀⟫_ℝ) = ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ := by
      rw [real_inner_smul_right]
      field_simp [hγ.ne']
    have hnn : 0 ≤ (2 * γ)⁻¹ * ‖u - w₀‖ ^ 2 := by positivity
    have hcomb : (2 * γ)⁻¹ * ‖w₀ - z₀‖ ^ 2 - (2 * γ)⁻¹ * ‖u - z₀‖ ^ 2 =
        -(2 * γ)⁻¹ * ‖u - w₀‖ ^ 2 + ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ := by
      calc (2 * γ)⁻¹ * ‖w₀ - z₀‖ ^ 2 - (2 * γ)⁻¹ * ‖u - z₀‖ ^ 2
          = -((2 * γ)⁻¹ * (‖u - z₀‖ ^ 2 - ‖w₀ - z₀‖ ^ 2)) := by ring
        _ = -((2 * γ)⁻¹ * (‖u - w₀‖ ^ 2 - 2 * ⟪u - w₀, z₀ - w₀⟫_ℝ)) := by rw [hsq]
        _ = -(2 * γ)⁻¹ * ‖u - w₀‖ ^ 2 + ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ := by
              rw [← hinner]; ring
    linarith
  · intro h u
    have hlim : Tendsto (fun t : ℝ ↦
        (φ u - φ w₀) - ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ + t * ((2 * γ)⁻¹ * ‖u - w₀‖ ^ 2))
        (𝓝[>] 0) (𝓝 ((φ u - φ w₀) - ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ)) := by
      simpa using (tendsto_const_nhds.add
        ((continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).mul_const _))
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ (φ u - φ w₀) - ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ +
          t * ((2 * γ)⁻¹ * ‖u - w₀‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      let ut : E := (1 - t) • w₀ + t • u
      have hut_min := h ut
      have hcv := hφ.2 (mem_univ w₀) (mem_univ u)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hcv
      have hut_sub : ut - z₀ = (w₀ - z₀) + t • (u - w₀) := by dsimp only [ut]; module
      have hsq : ‖ut - z₀‖ ^ 2 =
          ‖w₀ - z₀‖ ^ 2 + 2 * t * ⟪w₀ - z₀, u - w₀⟫_ℝ + t ^ 2 * ‖u - w₀‖ ^ 2 := by
        rw [hut_sub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow,
          real_inner_smul_right]
        ring
      have hinner : (2 * γ)⁻¹ * (2 * ⟪w₀ - z₀, u - w₀⟫_ℝ) =
          -⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_comm (u - w₀),
          show w₀ - z₀ = -(z₀ - w₀) by abel, inner_neg_right]
        field_simp [hγ.ne']
      have hmul : 0 ≤ t * ((φ u - φ w₀) - ⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ +
          t * ((2 * γ)⁻¹ * ‖u - w₀‖ ^ 2)) := by
        have h1 : φ w₀ + (2 * γ)⁻¹ * ‖w₀ - z₀‖ ^ 2 ≤
            ((1 - t) * φ w₀ + t * φ u) + (2 * γ)⁻¹ * ‖ut - z₀‖ ^ 2 := by
          linarith [hut_min, hcv]
        have h2 : (2 * γ)⁻¹ * ‖ut - z₀‖ ^ 2 - (2 * γ)⁻¹ * ‖w₀ - z₀‖ ^ 2 =
            t * (-⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ + t * ((2 * γ)⁻¹ * ‖u - w₀‖ ^ 2)) := by
          rw [hsq]
          calc (2 * γ)⁻¹ * (‖w₀ - z₀‖ ^ 2 + 2 * t * ⟪w₀ - z₀, u - w₀⟫_ℝ +
                  t ^ 2 * ‖u - w₀‖ ^ 2) - (2 * γ)⁻¹ * ‖w₀ - z₀‖ ^ 2
              = t * ((2 * γ)⁻¹ * (2 * ⟪w₀ - z₀, u - w₀⟫_ℝ)) +
                  t * (t * ((2 * γ)⁻¹ * ‖u - w₀‖ ^ 2)) := by ring
            _ = t * (-⟪u - w₀, γ⁻¹ • (z₀ - w₀)⟫_ℝ +
                  t * ((2 * γ)⁻¹ * ‖u - w₀‖ ^ 2)) := by rw [hinner]; ring
        linarith
      exact nonneg_of_mul_nonneg_right hmul ht.1
    linarith [ge_of_tendsto hlim hev]

/-- Variational characterization of `saddleProx`: `w = saddleProx f γ z` if and only if
`(w.fst, w.snd)` is a global saddle point of
`(u, v) ↦ f u v + (2 * γ)⁻¹ * ‖u - z.fst‖ ^ 2 - (2 * γ)⁻¹ * ‖v - z.snd‖ ^ 2`. -/
theorem saddleProx_eq_iff_isSaddlePointOn {f : H₁ → H₂ → ℝ}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hlsc : ∀ y : H₂, LowerSemicontinuous (fun x ↦ f x y))
    (husc : ∀ x : H₁, UpperSemicontinuous (fun y ↦ f x y))
    {γ : ℝ} (hγ : 0 < γ) {w z : WithLp 2 (H₁ × H₂)} :
    w = saddleProx f γ z ↔
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ f u v + (2 * γ)⁻¹ * ‖u - z.fst‖ ^ 2 - (2 * γ)⁻¹ * ‖v - z.snd‖ ^ 2)
        w.fst w.snd := by
  rw [eq_saddleProx_iff_mem hconv hconc hlsc husc hγ, MonotoneOperator.mem_saddleSubdiff_iff,
    isSaddlePointOn_univ_iff]
  rw [show w.ofLp.1 = w.fst from rfl, show w.ofLp.2 = w.snd from rfl]
  have heq_neg : (fun y : H₂ ↦ -(f w.fst y : EReal)) = fun y ↦ ((-f w.fst y : ℝ) : EReal) := by
    ext y; simp
  rw [heq_neg]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply]
  rw [show z.ofLp.1 = z.fst from rfl, show z.ofLp.2 = z.snd from rfl]
  have h_fst_iff : (∀ u : H₁, f w.fst w.snd + ⟪u - w.fst, γ⁻¹ • (z.fst - w.fst)⟫_ℝ ≤ f u w.snd) ↔
      IsMinOn (fun u ↦ f u w.snd + (2 * γ)⁻¹ * ‖u - z.fst‖ ^ 2 - (2 * γ)⁻¹ * ‖w.snd - z.snd‖ ^ 2)
        Set.univ w.fst := by
    rw [forall_inner_le_iff_isMinOn_add_sq (hconv w.snd) hγ w.fst z.fst,
      isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun u ↦ ⟨fun hu ↦ by linarith, fun hu ↦ by linarith⟩
  have h_snd_iff : (∀ v : H₂, -f w.fst w.snd + ⟪v - w.snd, γ⁻¹ • (z.snd - w.snd)⟫_ℝ ≤ -f w.fst v) ↔
      IsMaxOn (fun v ↦ f w.fst v + (2 * γ)⁻¹ * ‖w.fst - z.fst‖ ^ 2 - (2 * γ)⁻¹ * ‖v - z.snd‖ ^ 2)
        Set.univ w.snd := by
    have hneg := forall_inner_le_iff_isMinOn_add_sq (hconc w.fst).neg hγ w.snd z.snd
    simp only [Pi.neg_apply] at hneg
    rw [hneg, isMinOn_univ_iff, isMaxOn_univ_iff]
    refine forall_congr' fun v ↦ ⟨fun hv ↦ by linarith, fun hv ↦ by linarith⟩
  exact and_congr h_fst_iff h_snd_iff

/-- Smooth first-order characterization of `saddleProx`: for convex-concave `f` with partial
gradients `gx, gy`, `w = saddleProx f γ z` iff `w + γ • saddleGradOp gx gy w = z`. -/
theorem saddleProx_eq_iff_saddleGradOp {f : H₁ → H₂ → ℝ}
    {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y)
    {γ : ℝ} (hγ : 0 < γ) {w z : WithLp 2 (H₁ × H₂)} :
    w = saddleProx f γ z ↔ w + γ • Optimization.saddleGradOp gx gy w = z := by
  have hlsc : ∀ y : H₂, LowerSemicontinuous (fun x ↦ f x y) := fun y ↦
    (continuous_iff_continuousAt.mpr fun x ↦ (hgx x y).continuousAt).lowerSemicontinuous
  have husc : ∀ x : H₁, UpperSemicontinuous (fun y ↦ f x y) := fun x ↦
    (continuous_iff_continuousAt.mpr fun y ↦ (hgy x y).continuousAt).upperSemicontinuous
  rw [eq_saddleProx_iff_mem hconv hconc hlsc husc hγ,
    saddleSubdiff_eq_singleton_saddleGradOp hconv hconc hgx hgy]
  constructor
  · intro h
    calc w + γ • Optimization.saddleGradOp gx gy w
        = w + γ • (γ⁻¹ • (z - w)) := by rw [← h]
      _ = w + (z - w) := by rw [smul_inv_smul₀ hγ.ne']
      _ = z := add_sub_cancel w z
  · intro h
    have hsub : γ • Optimization.saddleGradOp gx gy w = z - w := eq_sub_of_add_eq' h
    rw [← hsub, inv_smul_smul₀ hγ.ne']

/-- Evaluating `saddleGradOp gx gy` at `saddleProx f γ z` gives `γ⁻¹ • (z - saddleProx f γ z)`,
combining equations `\eqref{ieq:nonexp1}`–`\eqref{ieq:nonexp4}` from the appendix. -/
theorem saddleGradOp_saddleProx_eq {f : H₁ → H₂ → ℝ}
    {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y)
    {γ : ℝ} (hγ : 0 < γ) (z : WithLp 2 (H₁ × H₂)) :
    Optimization.saddleGradOp gx gy (saddleProx f γ z) = γ⁻¹ • (z - saddleProx f γ z) := by
  have h : saddleProx f γ z + γ • Optimization.saddleGradOp gx gy (saddleProx f γ z) = z :=
    (saddleProx_eq_iff_saddleGradOp hconv hconc hgx hgy hγ).mp rfl
  have hsub : γ • Optimization.saddleGradOp gx gy (saddleProx f γ z) = z - saddleProx f γ z :=
    eq_sub_of_add_eq' h
  rw [← hsub, inv_smul_smul₀ hγ.ne']

/-- Fixed-point proximal identity (`\eqref{eq:proxstar}` in the appendix): at any point `zStar`,
`saddleProx f γ (zStar + γ • saddleGradOp gx gy zStar) = zStar`. -/
theorem saddleProx_add_smul_saddleGradOp {f : H₁ → H₂ → ℝ}
    {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y : H₂, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x : H₁, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y)
    {γ : ℝ} (hγ : 0 < γ) (zStar : WithLp 2 (H₁ × H₂)) :
    saddleProx f γ (zStar + γ • Optimization.saddleGradOp gx gy zStar) = zStar :=
  ((saddleProx_eq_iff_saddleGradOp hconv hconc hgx hgy hγ).mpr rfl).symm

end ProxChar

end ObjectiveAndProx

/-! ### Optimal Step Size, Lyapunov Weight, Contraction Factor, and Parameter Identities -/

section Parameters

/-- Optimal Point-SAGA step size `\gamma` from equation `\eqref{eq:stepsize}`:
`(√((n - 1)^2 * μ^2 + 4 * L^2 * n) - (n - 1) * μ) / (2 * L^2 * n)`. -/
def gamOpt (n : ℕ) (μ L : ℝ) : ℝ :=
  (Real.sqrt (((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ)) - ((n : ℝ) - 1) * μ) /
    (2 * L ^ 2 * (n : ℝ))

/-- Definitional unfolding of `gamOpt`. -/
theorem gamOpt_def (n : ℕ) (μ L : ℝ) :
    gamOpt n μ L =
      (Real.sqrt (((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ)) - ((n : ℝ) - 1) * μ) /
        (2 * L ^ 2 * (n : ℝ)) := by rfl

/-- Optimal Lyapunov weight `c = n * γ ^ 2 / (1 - (n - 1) * μ * γ)` from Theorem `\ref{thm:main}`.
-/
def cOpt (n : ℕ) (μ γ : ℝ) : ℝ :=
  (n : ℝ) * γ ^ 2 / (1 - ((n : ℝ) - 1) * μ * γ)

/-- Definitional unfolding of `cOpt`. -/
theorem cOpt_def (n : ℕ) (μ γ : ℝ) :
    cOpt n μ γ = (n : ℝ) * γ ^ 2 / (1 - ((n : ℝ) - 1) * μ * γ) := by rfl

/-- One-step contraction factor `α = 1 / (1 + μ * γ)` from Theorem `\ref{thm:main}`. -/
def alphaOpt (μ γ : ℝ) : ℝ :=
  1 / (1 + μ * γ)

/-- Definitional unfolding of `alphaOpt`. -/
theorem alphaOpt_def (μ γ : ℝ) :
    alphaOpt μ γ = 1 / (1 + μ * γ) := by rfl

/-- Positivity `0 < gamOpt n μ L` whenever `0 < n` and `0 < L`. -/
theorem gamOpt_pos {n : ℕ} (hn : 0 < n) (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    0 < gamOpt n μ L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < 2 * L ^ 2 * (n : ℝ) := by positivity
  have hlt : ((n : ℝ) - 1) * μ < Real.sqrt (((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have h4 : 0 < 4 * L ^ 2 * (n : ℝ) := by positivity
    nlinarith
  rw [gamOpt_def]
  exact div_pos (sub_pos.mpr hlt) hden

/-- Fundamental quadratic identity for `γ = gamOpt n μ L`:
`L ^ 2 * n * γ ^ 2 + (n - 1) * μ * γ = 1`. -/
theorem gamOpt_quad_eq {n : ℕ} (hn : 0 < n) (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    L ^ 2 * (n : ℝ) * gamOpt n μ L ^ 2 + ((n : ℝ) - 1) * μ * gamOpt n μ L = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set γ : ℝ := gamOpt n μ L
  have hmul : 2 * L ^ 2 * (n : ℝ) * γ + ((n : ℝ) - 1) * μ =
      Real.sqrt (((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ)) := by
    dsimp only [γ, gamOpt]
    have hden : (2 * L ^ 2 * (n : ℝ)) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hden]
    ring
  have hsq : (2 * L ^ 2 * (n : ℝ) * γ + ((n : ℝ) - 1) * μ) ^ 2 =
      ((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ) := by
    rw [hmul, Real.sq_sqrt (by positivity)]
  have h4 : 4 * L ^ 2 * (n : ℝ) *
      (L ^ 2 * (n : ℝ) * γ ^ 2 + ((n : ℝ) - 1) * μ * γ - 1) = 0 := by
    linear_combination hsq
  have h4ne : 4 * L ^ 2 * (n : ℝ) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)

/-- The denominator `1 - (n - 1) * μ * gamOpt n μ L` equals `L ^ 2 * n * (gamOpt n μ L) ^ 2 > 0`.
-/
theorem one_sub_pred_mul_gamOpt_eq {n : ℕ} (hn : 0 < n) (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    1 - ((n : ℝ) - 1) * μ * gamOpt n μ L = L ^ 2 * (n : ℝ) * gamOpt n μ L ^ 2 := by
  linarith [gamOpt_quad_eq hn μ hL]

/-- At the optimal step size `γ = gamOpt n μ L`, `cOpt n μ γ = 1 / L ^ 2`. -/
theorem cOpt_eq_inv_sq {n : ℕ} (hn : 0 < n) (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    cOpt n μ (gamOpt n μ L) = 1 / L ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < gamOpt n μ L := gamOpt_pos hn μ hL
  rw [cOpt_def, one_sub_pred_mul_gamOpt_eq hn μ hL]
  field_simp [hL.ne', hn_pos.ne', hγ.ne']

/-- Positivity `0 < cOpt n μ (gamOpt n μ L)` for `0 < n` and `0 < L`. -/
theorem cOpt_pos {n : ℕ} (hn : 0 < n) (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    0 < cOpt n μ (gamOpt n μ L) := by
  rw [cOpt_eq_inv_sq hn μ hL]
  positivity

/-- Positivity `0 < alphaOpt μ γ` for `0 < μ` and `0 < γ`. -/
theorem alphaOpt_pos {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) : 0 < alphaOpt μ γ := by
  rw [alphaOpt_def]
  positivity

/-- Strict contraction `alphaOpt μ γ < 1` for `0 < μ` and `0 < γ`. -/
theorem alphaOpt_lt_one {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) : alphaOpt μ γ < 1 := by
  rw [alphaOpt_def, div_lt_one (by linarith [mul_pos hμ hγ])]
  linarith [mul_pos hμ hγ]

/-- First equation of `\eqref{eq:para}` in the appendix:
`(1 - α) * c + α * γ ^ 2 - c / n = 0` for `γ = gamOpt n μ L`, `c = cOpt n μ γ`, and
`α = alphaOpt μ γ`. -/
theorem param_eq_one {n : ℕ} (hn : 0 < n) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    let γ := gamOpt n μ L
    let c := cOpt n μ γ
    let α := alphaOpt μ γ
    (1 - α) * c + α * γ ^ 2 - c / (n : ℝ) = 0 := by
  intro γ c α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < γ := gamOpt_pos hn μ hL
  have hden : 1 - ((n : ℝ) - 1) * μ * γ ≠ 0 := by
    rw [one_sub_pred_mul_gamOpt_eq hn μ hL]
    positivity
  set d : ℝ := 1 - ((n : ℝ) - 1) * μ * γ
  have h1μγ : 1 + μ * γ ≠ 0 := by positivity
  have h1α : 1 - α = μ * γ / (1 + μ * γ) := by
    dsimp only [α, alphaOpt]
    field_simp [h1μγ]
    ring
  rw [h1α]
  dsimp only [α, alphaOpt, c, cOpt]
  change (μ * γ / (1 + μ * γ)) * ((n : ℝ) * γ ^ 2 / d) +
      (1 / (1 + μ * γ)) * γ ^ 2 - ((n : ℝ) * γ ^ 2 / d) / (n : ℝ) = 0
  have hd_eq : μ * γ * (n : ℝ) * γ ^ 2 + d * γ ^ 2 - (1 + μ * γ) * γ ^ 2 = 0 := by
    dsimp only [d]
    ring
  calc (μ * γ / (1 + μ * γ)) * ((n : ℝ) * γ ^ 2 / d) +
        (1 / (1 + μ * γ)) * γ ^ 2 - ((n : ℝ) * γ ^ 2 / d) / (n : ℝ)
      = (μ * γ * (n : ℝ) * γ ^ 2 + d * γ ^ 2 - (1 + μ * γ) * γ ^ 2) / ((1 + μ * γ) * d) := by
          field_simp [hn_pos.ne', hden, h1μγ]
    _ = 0 := by rw [hd_eq, zero_div]

/-- Second equation of `\eqref{eq:para}` in the appendix:
`c / n - α * γ ^ 2 - α * γ * μ / L ^ 2 = 0` for `γ = gamOpt n μ L`, `c = cOpt n μ γ`, and
`α = alphaOpt μ γ`. -/
theorem param_eq_two {n : ℕ} (hn : 0 < n) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    let γ := gamOpt n μ L
    let c := cOpt n μ γ
    let α := alphaOpt μ γ
    c / (n : ℝ) - α * γ ^ 2 - α * γ * μ / L ^ 2 = 0 := by
  intro γ c α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < γ := gamOpt_pos hn μ hL
  have h1μγ : 1 + μ * γ ≠ 0 := by positivity
  have hc : c = 1 / L ^ 2 := cOpt_eq_inv_sq hn μ hL
  have hq : L ^ 2 * (n : ℝ) * γ ^ 2 + ((n : ℝ) - 1) * μ * γ = 1 := gamOpt_quad_eq hn μ hL
  rw [hc]
  dsimp only [α, alphaOpt]
  have halg : (1 / L ^ 2) / (n : ℝ) - 1 / (1 + μ * γ) * γ ^ 2 -
      1 / (1 + μ * γ) * γ * μ / L ^ 2 =
      (1 - (L ^ 2 * (n : ℝ) * γ ^ 2 + ((n : ℝ) - 1) * μ * γ)) /
        ((n : ℝ) * L ^ 2 * (1 + μ * γ)) := by
    field_simp [hn_pos.ne', hL.ne', h1μγ]
    ring
  rw [halg, hq, sub_self, zero_div]

/-- Condition-number identity from Section `\ref{sec:convergence}`:
`(μ * gamOpt n μ L)⁻¹ = (n - 1) / 2 + √((n - 1) ^ 2 + 4 * n * (L / μ) ^ 2) / 2`. -/
theorem inv_mu_mul_gamOpt_eq {n : ℕ} (hn : 0 < n) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    (μ * gamOpt n μ L)⁻¹ =
      ((n : ℝ) - 1) / 2 +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrad : ((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ) =
      μ ^ 2 * (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2) := by
    field_simp [hμ.ne']
  have hsqrt : Real.sqrt (((n : ℝ) - 1) ^ 2 * μ ^ 2 + 4 * L ^ 2 * (n : ℝ)) =
      μ * Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  set s := Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2)
  have hs_sq : s ^ 2 = ((n : ℝ) - 1) ^ 2 + 4 * (n : ℝ) * (L / μ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdiff : s ^ 2 - ((n : ℝ) - 1) ^ 2 = 4 * (n : ℝ) * (L / μ) ^ 2 := by linarith
  have hprod : (s - ((n : ℝ) - 1)) * (s + ((n : ℝ) - 1)) * μ ^ 2 = 4 * (n : ℝ) * L ^ 2 := by
    calc (s - ((n : ℝ) - 1)) * (s + ((n : ℝ) - 1)) * μ ^ 2
        = (s ^ 2 - ((n : ℝ) - 1) ^ 2) * μ ^ 2 := by ring
      _ = (4 * (n : ℝ) * (L / μ) ^ 2) * μ ^ 2 := by rw [hdiff]
      _ = 4 * (n : ℝ) * L ^ 2 := by field_simp [hμ.ne']
  have hs_gt : ((n : ℝ) - 1) < s := by
    have : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < 4 * (n : ℝ) * (L / μ) ^ 2 := by positivity
    linarith
  have hne : s - ((n : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr hs_gt.ne'
  have hγ_simp : μ * gamOpt n μ L =
      (μ ^ 2 * (s - ((n : ℝ) - 1))) / (2 * L ^ 2 * (n : ℝ)) := by
    rw [gamOpt_def, hsqrt]
    ring
  rw [hγ_simp, inv_div]
  calc (2 * L ^ 2 * (n : ℝ)) / (μ ^ 2 * (s - ((n : ℝ) - 1)))
      = ((4 * (n : ℝ) * L ^ 2) / (μ ^ 2 * (s - ((n : ℝ) - 1)))) / 2 := by ring
    _ = (((s - ((n : ℝ) - 1)) * (s + ((n : ℝ) - 1)) * μ ^ 2) /
          (μ ^ 2 * (s - ((n : ℝ) - 1)))) / 2 := by rw [hprod]
    _ = (s + ((n : ℝ) - 1)) / 2 := by field_simp [hμ.ne', hne]
    _ = ((n : ℝ) - 1) / 2 + s / 2 := by ring

end Parameters

/-! ### Algorithm 1 (Point-SAGA), Uniform Tape Measure, and Lyapunov Function -/

section AlgorithmAndMeasure

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Extrapolation target `ζ_j^k = (p_j^k, q_j^k)` in Steps `\ref{update:p}`–`\ref{update:q}`
of Algorithm `\ref{alg:PSAGA}`:
`zCurr + γ • (saddleGradOp gx gy (table j) - n⁻¹ • ∑ i, saddleGradOp gx gy (table i))`. -/
def psagaZeta {n : ℕ} (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂))
    (j : Fin n) : WithLp 2 (H₁ × H₂) :=
  let g := fun i ↦ Optimization.saddleGradOp (gx i) (gy i)
  zCurr + γ • (g j (table j) - (n : ℝ)⁻¹ • ∑ i : Fin n, g i (table i))

/-- Definitional unfolding of `psagaZeta`. -/
theorem psagaZeta_def {n : ℕ} (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂)) (j : Fin n) :
    psagaZeta gx gy γ zCurr table j =
      let g := fun i ↦ Optimization.saddleGradOp (gx i) (gy i)
      zCurr + γ • (g j (table j) - (n : ℝ)⁻¹ • ∑ i : Fin n, g i (table i)) := by rfl

/-- Primal coordinate `p_j^k` of `psagaZeta` matching Step `\ref{update:p}` of Algorithm
`\ref{alg:PSAGA}`. -/
@[simp, grind =]
theorem psagaZeta_fst {n : ℕ} (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂)) (j : Fin n) :
    (psagaZeta gx gy γ zCurr table j).fst =
      zCurr.fst + γ • (gx j (table j).fst (table j).snd -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gx i (table i).fst (table i).snd) := by
  have hsum : (∑ i : Fin n, Optimization.saddleGradOp (gx i) (gy i) (table i)).fst =
      ∑ i : Fin n, gx i (table i).fst (table i).snd := by
    have h0 : ∀ s : Finset (Fin n),
        (∑ i ∈ s, Optimization.saddleGradOp (gx i) (gy i) (table i)).fst =
          ∑ i ∈ s, gx i (table i).fst (table i).snd := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, WithLp.add_fst, ih, Finset.sum_insert ha,
          Optimization.saddleGradOp_fst]
    exact h0 Finset.univ
  simp only [psagaZeta_def, WithLp.add_fst, WithLp.smul_fst, WithLp.sub_fst,
    Optimization.saddleGradOp_fst, hsum]

/-- Dual coordinate `q_j^k` of `psagaZeta` matching Step `\ref{update:q}` of Algorithm
`\ref{alg:PSAGA}`. -/
@[simp, grind =]
theorem psagaZeta_snd {n : ℕ} (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂)) (j : Fin n) :
    (psagaZeta gx gy γ zCurr table j).snd =
      zCurr.snd - γ • (gy j (table j).fst (table j).snd -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gy i (table i).fst (table i).snd) := by
  have hsum : (∑ i : Fin n, Optimization.saddleGradOp (gx i) (gy i) (table i)).snd =
      -∑ i : Fin n, gy i (table i).fst (table i).snd := by
    have h0 : ∀ s : Finset (Fin n),
        (∑ i ∈ s, Optimization.saddleGradOp (gx i) (gy i) (table i)).snd =
          -∑ i ∈ s, gy i (table i).fst (table i).snd := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, WithLp.add_snd, ih, Finset.sum_insert ha,
          Optimization.saddleGradOp_snd]
        abel
    exact h0 Finset.univ
  simp only [psagaZeta_def, WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd,
    Optimization.saddleGradOp_snd, hsum]
  module

/-- One step of Algorithm `\ref{alg:PSAGA}` upon sampling index `j : Fin n`. -/
def psagaStep {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂))
    (j : Fin n) : (WithLp 2 (H₁ × H₂)) × (Fin n → WithLp 2 (H₁ × H₂)) :=
  let zNext := saddleProx (f j) γ (psagaZeta gx gy γ zCurr table j)
  (zNext, Function.update table j zNext)

/-- Definitional unfolding of `psagaStep`. -/
theorem psagaStep_def {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (zCurr : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂)) (j : Fin n) :
    psagaStep f gx gy γ zCurr table j =
      let zNext := saddleProx (f j) γ (psagaZeta gx gy γ zCurr table j)
      (zNext, Function.update table j zNext) := by rfl

/-- Finite-horizon Point-SAGA state `(z^k, i ↦ z_i^k)` driven by uniform sample tape
`ω : Fin k → Fin n` from initialization `z₀`. -/
def psagaState {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) :
    (k : ℕ) → (Fin k → Fin n) → (WithLp 2 (H₁ × H₂)) × (Fin n → WithLp 2 (H₁ × H₂))
  | 0, _ => (z₀, fun _ ↦ z₀)
  | k + 1, ω =>
    let prev := psagaState f gx gy γ z₀ k (fun s ↦ ω s.castSucc)
    psagaStep f gx gy γ prev.1 prev.2 (ω (Fin.last k))

@[simp, grind =]
theorem psagaState_zero {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (ω : Fin 0 → Fin n) :
    psagaState f gx gy γ z₀ 0 ω = (z₀, fun _ ↦ z₀) := by rfl

@[simp, grind =]
theorem psagaState_succ {n : ℕ} (f : Fin n → H₁ → H₂ → ℝ)
    (gx : Fin n → H₁ → H₂ → H₁) (gy : Fin n → H₁ → H₂ → H₂)
    (γ : ℝ) (z₀ : WithLp 2 (H₁ × H₂)) (k : ℕ) (ω : Fin (k + 1) → Fin n) :
    psagaState f gx gy γ z₀ (k + 1) ω =
      let prev := psagaState f gx gy γ z₀ k (fun s ↦ ω s.castSucc)
      psagaStep f gx gy γ prev.1 prev.2 (ω (Fin.last k)) := by rfl

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
/-- Pointwise Lyapunov energy `\eqref{eq:Lyap}` of Theorem `\ref{thm:main}`:
`T = (c / n) * ∑ i, ‖g i (table i) - g i zStar‖ ^ 2 + ‖z - zStar‖ ^ 2`. -/
def psagaLyapunov {n : ℕ} (c : ℝ) (g : Fin n → WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂))
    (zStar : WithLp 2 (H₁ × H₂)) (z : WithLp 2 (H₁ × H₂))
    (table : Fin n → WithLp 2 (H₁ × H₂)) : ℝ :=
  (c / (n : ℝ)) * ∑ i : Fin n, ‖g i (table i) - g i zStar‖ ^ 2 + ‖z - zStar‖ ^ 2

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
/-- Definitional unfolding of `psagaLyapunov`. -/
theorem psagaLyapunov_def {n : ℕ} (c : ℝ)
    (g : Fin n → WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂))
    (zStar : WithLp 2 (H₁ × H₂)) (z : WithLp 2 (H₁ × H₂))
    (table : Fin n → WithLp 2 (H₁ × H₂)) :
    psagaLyapunov c g zStar z table =
      (c / (n : ℝ)) * ∑ i : Fin n, ‖g i (table i) - g i zStar‖ ^ 2 + ‖z - zStar‖ ^ 2 := by rfl

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] in
/-- Nonnegativity of `psagaLyapunov` whenever `0 ≤ c`. -/
theorem psagaLyapunov_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (g : Fin n → WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂))
    (zStar z : WithLp 2 (H₁ × H₂)) (table : Fin n → WithLp 2 (H₁ × H₂)) :
    0 ≤ psagaLyapunov c g zStar z table := by
  rw [psagaLyapunov_def]
  exact add_nonneg (mul_nonneg (div_nonneg hc (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- Uniform probability measure on the finite index tape space `Fin k → Fin n`. -/
def psagaMeasure (k n : ℕ) : Measure (Fin k → Fin n) :=
  ((Fintype.card (Fin k → Fin n) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `psagaMeasure`. -/
theorem psagaMeasure_def (k n : ℕ) :
    psagaMeasure k n = ((Fintype.card (Fin k → Fin n) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

/-- Whenever `0 < n`, `psagaMeasure k n` is a probability measure. -/
theorem isProbabilityMeasure_psagaMeasure (k : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (psagaMeasure k n) := by
  have hcard_pos : 0 < Fintype.card (Fin k → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact pow_pos hn k
  refine ⟨?_⟩
  rw [psagaMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `psagaMeasure k n` equals the uniform finite average over all tapes
`ω : Fin k → Fin n`. -/
theorem integral_psagaMeasure_eq_avg (k n : ℕ) (φ : (Fin k → Fin n) → ℝ) :
    ∫ ω, φ ω ∂psagaMeasure k n =
      ((Fintype.card (Fin k → Fin n) : ℝ))⁻¹ * ∑ ω : Fin k → Fin n, φ ω := by
  rw [psagaMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Tower-property decomposition of `∫ ω, φ ω ∂psagaMeasure (k + 1) n` into the `k`-step tape
expectation followed by the uniform average over the `(k + 1)`-st index `j : Fin n`. -/
theorem integral_psagaMeasure_succ (k : ℕ) {n : ℕ} (hn : 0 < n) (φ : (Fin (k + 1) → Fin n) → ℝ) :
    ∫ ω, φ ω ∂psagaMeasure (k + 1) n =
      ∫ ω₀, ((n : ℝ)⁻¹ * ∑ j : Fin n, φ (Fin.snoc ω₀ j)) ∂psagaMeasure k n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let e : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun ω ↦ (fun s ↦ ω s.castSucc, ω (Fin.last k))
      left_inv := fun ⟨_, _⟩ ↦ by ext s <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
      right_inv := fun _ ↦ by
        ext s
        exact Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s }
  rw [integral_psagaMeasure_eq_avg, integral_psagaMeasure_eq_avg]
  have hsum : ∑ ω : Fin (k + 1) → Fin n, φ ω =
      ∑ ω₀ : Fin k → Fin n, ∑ j : Fin n, φ (Fin.snoc ω₀ j) := by
    rw [← Fintype.sum_equiv e (fun p ↦ φ (e p)) φ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rfl
  rw [hsum, ← Finset.mul_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]
  push_cast
  field_simp [hn_pos.ne']

end AlgorithmAndMeasure

end Papers.arxiv_1909_06946

end

end
