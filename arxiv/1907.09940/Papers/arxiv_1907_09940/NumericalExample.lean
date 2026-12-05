module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "On
   Critical Point for Functions with Bounded Parameters", arXiv:1907.09940v1,
   https://arxiv.org/abs/1907.09940. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09940.CriticalPoint

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Example and Table 1 Verification (`arXiv:1907.09940v1`, Example 1)

This module formalizes Example 1 and Table 1 of Priyanka Roy and Geetanjali Panda, *On Critical
Point for Functions with Bounded Parameters* (`arXiv:1907.09940v1`):

* The interval objective function
  `exampleFunc x = [2, 4] x₁² ⊕ [2, 3] x₁ x₂ ⊕ [1, 2] x₂² ⊕ [1, 2] x₁ ⊖ₘ [1, 3] x₂`
  and its four exact quadrant polynomial representations (`exampleFunc_eq_q1` through
  `exampleFunc_eq_q4`).
* Endpoint `C¹` smoothness near `(1, -1)` (`exampleFunc_isEndpointC1On_ball_q4`), exact
  interval gradient `([2, 8], [-3, -2])`, failure of metric Markov--Fr\'echet differentiability
  at `(1, -1)` (`exampleFunc_not_hasMarkovFDerivAt_one_negOne`), and verification of the
  Remark 2 descent direction `d = (-3, 2)` (`exampleFunc_descent_one_negOne`).
* Exact rational verification of Table 1: the Q1 branch formula `exampleQ1Branch` is strictly
  decreasing along `tabX0 .. tabX4`, whereas the full piecewise function `exampleFunc` in
  Quadrant 2 satisfies `(exampleFunc tabX3).snd < (exampleFunc tabX4).snd` and hence fails
  `exampleFunc tabX4 ⪯ᵢ exampleFunc tabX3` (`erratum4_table1_piecewise_not_le`).
* Verification that `tabX4 = (-0.71926, 1.25136)` is a critical point of `exampleFunc` using the
  exact Quadrant 2 interval gradient `([-2.25136, 2.87704], [-0.65506, 0.56692])`
  (`exampleFunc_grad_x4`, `exampleFunc_isCriticalPoint_x4`).

## Main declarations

* `Papers.arxiv_1907_09940.exampleFunc`, `Papers.arxiv_1907_09940.exampleFunc_eq_q1`,
  `Papers.arxiv_1907_09940.exampleFunc_eq_q2`, `Papers.arxiv_1907_09940.exampleFunc_eq_q3`,
  `Papers.arxiv_1907_09940.exampleFunc_eq_q4`.
* `Papers.arxiv_1907_09940.exampleFunc_isEndpointC1On_ball_q4`,
  `Papers.arxiv_1907_09940.exampleFunc_grad_one_negOne`,
  `Papers.arxiv_1907_09940.exampleFunc_not_hasMarkovFDerivAt_one_negOne`,
  `Papers.arxiv_1907_09940.exampleFunc_descent_one_negOne`.
* `Papers.arxiv_1907_09940.exampleQ1Branch`, `Papers.arxiv_1907_09940.tabX0`,
  `Papers.arxiv_1907_09940.tabX1`, `Papers.arxiv_1907_09940.tabX2`,
  `Papers.arxiv_1907_09940.tabX3`, `Papers.arxiv_1907_09940.tabX4`.
* `Papers.arxiv_1907_09940.table1_q1_branch_strictly_decreasing`,
  `Papers.arxiv_1907_09940.erratum4_table1_piecewise_not_le`.
* `Papers.arxiv_1907_09940.exampleFunc_isEndpointC1On_ball_x4`,
  `Papers.arxiv_1907_09940.exampleFunc_grad_x4`,
  `Papers.arxiv_1907_09940.exampleFunc_isCriticalPoint_x4`.

## Source correspondence

* `arxiv-ieee.tex` (`arXiv:1907.09940v1`), Section 4, Example 1:
  * line 487 -> `exampleFunc`
  * lines 489–494 -> `exampleFunc_eq_q1`..`exampleFunc_eq_q4`
  * lines 510–518 -> `exampleFunc_isEndpointC1On_ball_q4`, `exampleFunc_grad_one_negOne`,
    `exampleFunc_not_hasMarkovFDerivAt_one_negOne`, `exampleFunc_descent_one_negOne`
  * Table 1 (lines 581–596, 666) -> `exampleQ1Branch`, `tabX0`..`tabX4`,
    `table1_q1_branch_strictly_decreasing`, `erratum4_table1_piecewise_not_le`
  * lines 667–693 -> `exampleFunc_isEndpointC1On_ball_x4`, `exampleFunc_grad_x4`,
    `exampleFunc_isCriticalPoint_x4`

## Formalization notes

* Line 493: the fourth quadrant branch label of `F(x₁, x₂)` prints `x₁ ≥ 0, x₂ ≥ 0` instead of
  `x₁ ≥ 0, x₂ ≤ 0`; `exampleFunc_eq_q4` records the corrected `0 ≤ x₁ ∧ x₂ ≤ 0` condition.
* Table 1 (lines 581–596, 666): evaluates the first-quadrant polynomial branch `exampleQ1Branch`
  (`F_Q1`) at `x¹..x⁴` (where `F_Q1(x⁴) ⪯ ... ⪯ F_Q1(x⁰)` holds, verified in
  `table1_q1_branch_strictly_decreasing`), whereas on the actual piecewise `exampleFunc` in
  Quadrant 2, `exampleFunc tabX4 ⋠ exampleFunc tabX3` (`erratum4_table1_piecewise_not_le`). See
  `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set Topology NonemptyInterval
open scoped NonemptyInterval

namespace Papers.arxiv_1907_09940

/-- Piecewise interval objective function
`F(x₁, x₂) = [2, 4] x₁² ⊕ [2, 3] x₁ x₂ ⊕ [1, 2] x₂² ⊕ [1, 2] x₁ ⊖ₘ [1, 3] x₂`. -/
@[expose] def exampleFunc (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ :=
  markovSub
    ((⟨(2, 4), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 0 ^ 2) +
      (⟨(2, 3), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 0 * x 1) +
      (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 1 ^ 2) +
      (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 0))
    ((⟨(1, 3), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 1))

private lemma exampleFunc_endpoints_helper (x : EuclideanSpace ℝ (Fin 2))
    {a b c d e f g h : ℝ}
    (hprod1 : (⟨(2, 3), by norm_num⟩ : NonemptyInterval ℝ) *
      NonemptyInterval.pure (x 0 * x 1) = unordered a b)
    (hprod2 : (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ) *
      NonemptyInterval.pure (x 0) = unordered c d)
    (hprod3 : (⟨(1, 3), by norm_num⟩ : NonemptyInterval ℝ) *
      NonemptyInterval.pure (x 1) = unordered e f)
    (ha : a ≤ b) (hc : c ≤ d) (he : e ≤ f)
    (hg : g = 2 * x 0 ^ 2 + a + x 1 ^ 2 + c - e)
    (hh : h = 4 * x 0 ^ 2 + b + 2 * x 1 ^ 2 + d - f) :
    exampleFunc x = unordered g h := by
  have ht1 : (⟨(2, 4), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 0 ^ 2) =
      ⟨(2 * x 0 ^ 2, 4 * x 0 ^ 2), by nlinarith [sq_nonneg (x 0)]⟩ := by
    rw [mul_pure, smul_of_nonneg (sq_nonneg (x 0))]
    ext <;> simp [mul_comm]
  have ht3 : (⟨(1, 2), by norm_num⟩ : NonemptyInterval ℝ) * NonemptyInterval.pure (x 1 ^ 2) =
      ⟨(x 1 ^ 2, 2 * x 1 ^ 2), by nlinarith [sq_nonneg (x 1)]⟩ := by
    rw [mul_pure, smul_of_nonneg (sq_nonneg (x 1))]
    ext <;> simp [mul_comm]
  rw [exampleFunc, ht1, ht3, hprod1, hprod2, hprod3,
    unordered_of_le ha, unordered_of_le hc, unordered_of_le he, markovSub_def]
  subst hg hh
  congr 1

/-- Quadrant 1 formula (`0 ≤ x 0`, `0 ≤ x 1`) for `exampleFunc`. -/
theorem exampleFunc_eq_q1 {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    exampleFunc x =
      unordered (2 * x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 + x 0 - x 1)
        (4 * x 0 ^ 2 + 3 * x 0 * x 1 + 2 * x 1 ^ 2 + 2 * x 0 - 3 * x 1) := by
  have hxy : 0 ≤ x 0 * x 1 := mul_nonneg hx0 hx1
  refine exampleFunc_endpoints_helper x (a := 2 * x 0 * x 1) (b := 3 * x 0 * x 1)
    (c := x 0) (d := 2 * x 0) (e := x 1) (f := 3 * x 1) ?_ ?_ ?_
    (by linarith) (by linarith) (by linarith) (by ring) (by ring)
  · rw [mul_pure, smul_of_nonneg hxy, unordered_of_le (by linarith)]
    ext <;> simp <;> ring
  · rw [mul_pure, smul_of_nonneg hx0, unordered_of_le (by linarith)]
    ext <;> simp; ring
  · rw [mul_pure, smul_of_nonneg hx1, unordered_of_le (by linarith)]
    ext <;> simp; ring

/-- Quadrant 2 formula (`x 0 ≤ 0`, `0 ≤ x 1`) for `exampleFunc`. -/
theorem exampleFunc_eq_q2 {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0) (hx1 : 0 ≤ x 1) :
    exampleFunc x =
      unordered (2 * x 0 ^ 2 + 3 * x 0 * x 1 + x 1 ^ 2 + 2 * x 0 - x 1)
        (4 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 + x 0 - 3 * x 1) := by
  have hxy : x 0 * x 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 hx1
  refine exampleFunc_endpoints_helper x (a := 3 * x 0 * x 1) (b := 2 * x 0 * x 1)
    (c := 2 * x 0) (d := x 0) (e := x 1) (f := 3 * x 1) ?_ ?_ ?_
    (by linarith) (by linarith) (by linarith) (by ring) (by ring)
  · rw [mul_pure, smul_of_nonpos hxy, unordered_of_le (by linarith)]
    ext <;> simp <;> ring
  · rw [mul_pure, smul_of_nonpos hx0, unordered_of_le (by linarith)]
    ext <;> simp; ring
  · rw [mul_pure, smul_of_nonneg hx1, unordered_of_le (by linarith)]
    ext <;> simp; ring

/-- Quadrant 3 formula (`x 0 ≤ 0`, `x 1 ≤ 0`) for `exampleFunc`. -/
theorem exampleFunc_eq_q3 {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≤ 0) (hx1 : x 1 ≤ 0) :
    exampleFunc x =
      unordered (2 * x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 + 2 * x 0 - 3 * x 1)
        (4 * x 0 ^ 2 + 3 * x 0 * x 1 + 2 * x 1 ^ 2 + x 0 - x 1) := by
  have hxy : 0 ≤ x 0 * x 1 := mul_nonneg_of_nonpos_of_nonpos hx0 hx1
  refine exampleFunc_endpoints_helper x (a := 2 * x 0 * x 1) (b := 3 * x 0 * x 1)
    (c := 2 * x 0) (d := x 0) (e := 3 * x 1) (f := x 1) ?_ ?_ ?_
    (by linarith) (by linarith) (by linarith) (by ring) (by ring)
  · rw [mul_pure, smul_of_nonneg hxy, unordered_of_le (by linarith)]
    ext <;> simp <;> ring
  · rw [mul_pure, smul_of_nonpos hx0, unordered_of_le (by linarith)]
    ext <;> simp; ring
  · rw [mul_pure, smul_of_nonpos hx1, unordered_of_le (by linarith)]
    ext <;> simp; ring

/-- Quadrant 4 formula (`0 ≤ x 0`, `x 1 ≤ 0`) for `exampleFunc`. -/
theorem exampleFunc_eq_q4 {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : x 1 ≤ 0) :
    exampleFunc x =
      unordered (2 * x 0 ^ 2 + 3 * x 0 * x 1 + x 1 ^ 2 + x 0 - 3 * x 1)
        (4 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 + 2 * x 0 - x 1) := by
  have hxy : x 0 * x 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hx1
  refine exampleFunc_endpoints_helper x (a := 3 * x 0 * x 1) (b := 2 * x 0 * x 1)
    (c := x 0) (d := 2 * x 0) (e := 3 * x 1) (f := x 1) ?_ ?_ ?_
    (by linarith) (by linarith) (by linarith) (by ring) (by ring)
  · rw [mul_pure, smul_of_nonpos hxy, unordered_of_le (by linarith)]
    ext <;> simp <;> ring
  · rw [mul_pure, smul_of_nonneg hx0, unordered_of_le (by linarith)]
    ext <;> simp; ring
  · rw [mul_pure, smul_of_nonpos hx1, unordered_of_le (by linarith)]
    ext <;> simp; ring

private lemma quad2_hasFDerivAt (a b c d e : ℝ) :
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let g := fun x : EuclideanSpace ℝ (Fin 2) ↦
      a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2 + d * x 0 + e * x 1
    let dg := fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 * a * x 0 + b * x 1 + d) • p0 + (b * x 0 + 2 * c * x 1 + e) • p1
    (∀ x, HasFDerivAt g (dg x) x) ∧ Continuous dg := by
  intro p0 p1 g dg
  have hderiv : ∀ x, HasFDerivAt g (dg x) x := by
    intro x
    have hp0 := p0.hasFDerivAt (x := x)
    have hp1 := p1.hasFDerivAt (x := x)
    have h0sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 ^ 2)
        ((2 * a * x 0) • p0) x := by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
        have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) *
            (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)) = fun y ↦ y 0 ^ 2 := by
          ext y; simp [sq]
        have hdf : x 0 • p0 + x 0 • p0 = (2 * x 0) • p0 := by simp [two_mul, add_smul]
        exact hdf ▸ hprod ▸ hp0.mul hp0
      have hdf : a • ((2 * x 0) • p0) = (2 * a * x 0) • p0 := by
        rw [← smul_assoc, smul_eq_mul]; congr 1; ring
      exact hdf ▸ (hsq.const_smul a)
    have h01 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ b * y 0 * y 1)
        ((b * x 1) • p0 + (b * x 0) • p1) x := by
      have hm := (hp0.const_smul b).mul hp1
      have hfun : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ b * y 0) *
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ b * y 0 * y 1 := rfl
      have hdf : (b * x 0) • p1 + x 1 • (b • p0) = (b * x 1) • p0 + (b * x 0) • p1 := by
        ext v; simp [p0, p1]; ring
      exact hdf ▸ hfun ▸ hm
    have h1sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y 1 ^ 2)
        ((2 * c * x 1) • p1) x := by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
        have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) *
            (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)) = fun y ↦ y 1 ^ 2 := by
          ext y; simp [sq]
        have hdf : x 1 • p1 + x 1 • p1 = (2 * x 1) • p1 := by simp [two_mul, add_smul]
        exact hdf ▸ hprod ▸ hp1.mul hp1
      have hdf : c • ((2 * x 1) • p1) = (2 * c * x 1) • p1 := by
        rw [← smul_assoc, smul_eq_mul]; congr 1; ring
      exact hdf ▸ (hsq.const_smul c)
    have hl0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ d * y 0) (d • p0) x :=
      hp0.const_smul d
    have hl1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ e * y 1) (e • p1) x :=
      hp1.const_smul e
    have hdf : (((2 * a * x 0) • p0 + ((b * x 1) • p0 + (b * x 0) • p1)) +
        (2 * c * x 1) • p1) + d • p0 + e • p1 = dg x := by
      ext v; simp [dg, p0, p1]; ring
    exact hdf ▸ ((((h0sq.add h01).add h1sq).add hl0).add hl1)
  have hcont : Continuous dg := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * a * x 0 + b * x 1 + d) :=
      ((continuous_const.mul p0.continuous).add (continuous_const.mul p1.continuous)).add
        continuous_const
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ b * x 0 + 2 * c * x 1 + e) :=
      ((continuous_const.mul p0.continuous).add (continuous_const.mul p1.continuous)).add
        continuous_const
    exact (hc0.smul continuous_const).add (hc1.smul continuous_const)
  exact ⟨hderiv, hcont⟩

private lemma isEndpointC1On_of_eqOn_ball {F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {df₁ df₂ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    (hd1 : ∀ x, HasFDerivAt f₁ (df₁ x) x) (hc1 : Continuous df₁)
    (hd2 : ∀ x, HasFDerivAt f₂ (df₂ x) x) (hc2 : Continuous df₂)
    (heq : ∀ x ∈ Metric.ball x₀ r, F x = unordered (f₁ x) (f₂ x) ∧ f₁ x ≤ f₂ x) :
    IsEndpointC1On F (Metric.ball x₀ r) := by
  have heq_fst : ∀ x ∈ Metric.ball x₀ r, (F x).fst = f₁ x := fun x hx ↦ by
    rw [(heq x hx).1, fst_unordered, min_eq_left (heq x hx).2]
  have heq_snd : ∀ x ∈ Metric.ball x₀ r, (F x).snd = f₂ x := fun x hx ↦ by
    rw [(heq x hx).1, snd_unordered, max_eq_right (heq x hx).2]
  have hf1_at : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ (F y).fst) (df₁ x) x := by
    intro x hx
    refine (hd1 x).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact heq_fst y hy
  have hf2_at : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ (F y).snd) (df₂ x) x := by
    intro x hx
    refine (hd2 x).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact heq_snd y hy
  refine ⟨fun x hx ↦ ⟨(hf1_at x hx).differentiableAt, (hf2_at x hx).differentiableAt⟩, ?_, ?_⟩
  · exact hc1.continuousOn.congr fun x hx ↦ (hf1_at x hx).fderiv
  · exact hc2.continuousOn.congr fun x hx ↦ (hf2_at x hx).fderiv

private lemma ball_coord_bounds {x x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : x ∈ Metric.ball x₀ r) : |x 0 - x₀ 0| < r ∧ |x 1 - x₀ 1| < r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - x₀ 0| ≤ ‖x - x₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) 0
  have h1 : |x 1 - x₀ 1| ≤ ‖x - x₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) 1
  exact ⟨lt_of_le_of_lt h0 hx, lt_of_le_of_lt h1 hx⟩

private noncomputable def q4Lower (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 ^ 2 + 3 * x 0 * x 1 + 1 * x 1 ^ 2 + 1 * x 0 + (-3) * x 1

private noncomputable def q4Upper (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 + 2 * x 0 + (-1) * x 1

private lemma exampleFunc_eq_q4_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball !₂[(1 : ℝ), -1] (1 / 4)) :
    exampleFunc x = unordered (q4Lower x) (q4Upper x) ∧ q4Lower x ≤ q4Upper x := by
  have hb := ball_coord_bounds hx
  have h0_lo : (3 : ℝ) / 4 < x 0 := by
    have : !₂[(1 : ℝ), -1] 0 = 1 := rfl
    linarith [(abs_lt.mp hb.1).1]
  have h1_hi : x 1 < -(3 : ℝ) / 4 := by
    have : !₂[(1 : ℝ), -1] 1 = -1 := rfl
    linarith [(abs_lt.mp hb.2).2]
  have h1_lo : -(5 : ℝ) / 4 < x 1 := by
    have : !₂[(1 : ℝ), -1] 1 = -1 := rfl
    linarith [(abs_lt.mp hb.2).1]
  have hq4 := exampleFunc_eq_q4 (by linarith) (by linarith)
  constructor
  · convert hq4 using 2 <;> simp [q4Lower, q4Upper] <;> ring
  · dsimp [q4Lower, q4Upper]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `exampleFunc` is endpoint `C¹` on the open ball `Metric.ball (1, -1) (1 / 4)` in Quadrant 4. -/
theorem exampleFunc_isEndpointC1On_ball_q4 :
    IsEndpointC1On exampleFunc (Metric.ball !₂[(1 : ℝ), -1] (1 / 4)) := by
  have h1 := quad2_hasFDerivAt 2 3 1 1 (-3)
  have h2 := quad2_hasFDerivAt 4 2 2 2 (-1)
  exact isEndpointC1On_of_eqOn_ball h1.1 h1.2 h2.1 h2.2 fun x hx ↦ exampleFunc_eq_q4_ball hx

/-- At `(1, -1)`, `exampleFunc` has partial derivatives `∂₁ F(1, -1) = [2, 8]` and
`∂₂ F(1, -1) = [-3, -2]`. -/
theorem exampleFunc_grad_one_negOne :
    intervalPartialDeriv exampleFunc 0 !₂[(1 : ℝ), -1] = ⟨(2, 8), by norm_num⟩ ∧
    intervalPartialDeriv exampleFunc 1 !₂[(1 : ℝ), -1] = ⟨(-3, -2), by norm_num⟩ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
  have hball : x₀ ∈ Metric.ball x₀ (1 / 4) := Metric.mem_ball_self (by norm_num)
  have heq : ∀ x ∈ Metric.ball x₀ (1 / 4),
      (exampleFunc x).fst = q4Lower x ∧ (exampleFunc x).snd = q4Upper x := fun x hx ↦ by
    have hq := exampleFunc_eq_q4_ball hx
    exact ⟨by rw [hq.1, fst_unordered, min_eq_left hq.2],
      by rw [hq.1, snd_unordered, max_eq_right hq.2]⟩
  have h1 : HasFDerivAt q4Lower _ x₀ := (quad2_hasFDerivAt 2 3 1 1 (-3)).1 x₀
  have h2 : HasFDerivAt q4Upper _ x₀ := (quad2_hasFDerivAt 4 2 2 2 (-1)).1 x₀
  have hf1 : HasFDerivAt (fun y ↦ (exampleFunc y).fst) _ x₀ :=
    h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hball) fun y hy ↦ (heq y hy).1)
  have hf2 : HasFDerivAt (fun y ↦ (exampleFunc y).snd) _ x₀ :=
    h2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hball) fun y hy ↦ (heq y hy).2)
  have hdiff : IsEndpointDiffAt exampleFunc x₀ :=
    ⟨hf1.differentiableAt, hf2.differentiableAt⟩
  have hx00 : x₀ 0 = 1 := rfl
  have hx01 : x₀ 1 = -1 := rfl
  constructor
  · rw [hdiff.intervalPartialDeriv_eq 0, hf1.fderiv, hf2.fderiv]
    have ha : ((fun x ↦ (2 * 2 * x 0 + 3 * x 1 + 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 * x 0 + 2 * 1 * x 1 + -3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀)
        (EuclideanSpace.single 0 1) = 2 := by
      simp [hx00, hx01]; norm_num
    have hb : ((fun x ↦ (2 * 4 * x 0 + 2 * x 1 + 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 0 + 2 * 2 * x 1 + -1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀)
        (EuclideanSpace.single 0 1) = 8 := by
      simp [hx00, hx01]; norm_num
    rw [ha, hb, unordered_of_le (by norm_num)]
  · rw [hdiff.intervalPartialDeriv_eq 1, hf1.fderiv, hf2.fderiv]
    have ha : ((fun x ↦ (2 * 2 * x 0 + 3 * x 1 + 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 * x 0 + 2 * 1 * x 1 + -3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀)
        (EuclideanSpace.single 1 1) = -2 := by
      simp [hx00, hx01]
    have hb : ((fun x ↦ (2 * 4 * x 0 + 2 * x 1 + 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 0 + 2 * 2 * x 1 + -1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀)
        (EuclideanSpace.single 1 1) = -3 := by
      simp [hx00, hx01]; norm_num
    rw [ha, hb, unordered_of_ge (by norm_num)]

/-- `exampleFunc` itself is not metric Markov--Fr\'echet differentiable at `(1, -1)`, because along
`v = (1, 1)` its directional derivative is `[0, 5] ≠ [-1, 6] = ∑ i, vᵢ • ∂ᵢ F(1, -1)`. -/
theorem exampleFunc_not_hasMarkovFDerivAt_one_negOne :
    ¬ ∃ g, HasMarkovFDerivAt exampleFunc g !₂[(1 : ℝ), -1] := by
  rintro ⟨g, hg⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hC1 := exampleFunc_isEndpointC1On_ball_q4
  have hdiff := hC1.1 x₀ (Metric.mem_ball_self (by norm_num))
  have hline_end := hdiff.hasMarkovLineDerivAt v
  have hline_g := hg.hasMarkovLineDerivAt v
  rw [← hg.intervalGrad_eq] at hline_g
  have heq := hline_end.unique hline_g
  have hgrad := exampleFunc_grad_one_negOne
  have hsum : ∑ i : Fin 2, v i • intervalGrad exampleFunc x₀ i = ⟨(-1, 6), by norm_num⟩ := by
    rw [Fin.sum_univ_two, intervalGrad_apply, intervalGrad_apply, hgrad.1, hgrad.2]
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = 1 := rfl
    rw [hv0, hv1, one_smul, one_smul]
    ext <;> norm_num
  have hball : x₀ ∈ Metric.ball x₀ (1 / 4) := Metric.mem_ball_self (by norm_num)
  have hev_fst : (fun y ↦ (exampleFunc y).fst) =ᶠ[𝓝 x₀] q4Lower := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
    have hq := exampleFunc_eq_q4_ball hy
    rw [hq.1, fst_unordered, min_eq_left hq.2]
  have hev_snd : (fun y ↦ (exampleFunc y).snd) =ᶠ[𝓝 x₀] q4Upper := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
    have hq := exampleFunc_eq_q4_ball hy
    rw [hq.1, snd_unordered, max_eq_right hq.2]
  have h1 : HasFDerivAt q4Lower _ x₀ := (quad2_hasFDerivAt 2 3 1 1 (-3)).1 x₀
  have h2 : HasFDerivAt q4Upper _ x₀ := (quad2_hasFDerivAt 4 2 2 2 (-1)).1 x₀
  have hf1 : fderiv ℝ (fun y ↦ (exampleFunc y).fst) x₀ v = 0 := by
    rw [hev_fst.fderiv_eq, h1.fderiv]
    have hx00 : x₀ 0 = 1 := rfl
    have hx01 : x₀ 1 = -1 := rfl
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = 1 := rfl
    simp [hx00, hx01, hv0, hv1]; norm_num
  have hf2 : fderiv ℝ (fun y ↦ (exampleFunc y).snd) x₀ v = 5 := by
    rw [hev_snd.fderiv_eq, h2.fderiv]
    have hx00 : x₀ 0 = 1 := rfl
    have hx01 : x₀ 1 = -1 := rfl
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = 1 := rfl
    simp [hx00, hx01, hv0, hv1]; norm_num
  have hlhs : unordered (fderiv ℝ (fun y ↦ (exampleFunc y).fst) x₀ v)
      (fderiv ℝ (fun y ↦ (exampleFunc y).snd) x₀ v) = ⟨(0, 5), by norm_num⟩ := by
    rw [hf1, hf2, unordered_of_le (by norm_num)]
  rw [hlhs, hsum] at heq
  have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) heq
  norm_num at hfst

/-- At `(1, -1)`, evaluating `remark2Dir` at `t = (5 / 6, 0)` yields `d = (-3, 2)` with
`∑ i, dᵢ • ∂ᵢ F(1, -1) = [-30, -10] ≺ᵢ 0`, and `d` is a descent direction of `exampleFunc` at
`(1, -1)`. -/
theorem exampleFunc_descent_one_negOne :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
    let t : Fin 2 → ℝ := ![5 / 6, 0]
    let d := remark2Dir exampleFunc x₀ t
    d = !₂[(-3 : ℝ), 2] ∧
    (∑ i : Fin 2, d i • intervalPartialDeriv exampleFunc i x₀) = ⟨(-30, -10), by norm_num⟩ ∧
    IsDescentDirection exampleFunc x₀ d := by
  intro x₀ t d
  have hgrad := exampleFunc_grad_one_negOne
  have hd_eq : d = !₂[(-3 : ℝ), 2] := by
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hnot0 : (0 : ℝ) ∉ intervalPartialDeriv exampleFunc 0 x₀ := by
        rw [hgrad.1, mem_def]; norm_num
      rw [show d = remark2Dir exampleFunc x₀ t from rfl, remark2Dir_eq_of_notMem hnot0,
        hgrad.1]
      simp [t]; norm_num
    · have hnot1 : (0 : ℝ) ∉ intervalPartialDeriv exampleFunc 1 x₀ := by
        rw [hgrad.2, mem_def]; norm_num
      rw [show d = remark2Dir exampleFunc x₀ t from rfl, remark2Dir_eq_of_notMem hnot1,
        hgrad.2]
      simp [t]
  have hsum : ∑ i : Fin 2, d i • intervalPartialDeriv exampleFunc i x₀ =
      ⟨(-30, -10), by norm_num⟩ := by
    rw [Fin.sum_univ_two, hd_eq, hgrad.1, hgrad.2]
    have hd0 : (!₂[(-3 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) 0 = -3 := rfl
    have hd1 : (!₂[(-3 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) 1 = 2 := rfl
    rw [hd0, hd1, smul_of_nonpos (by norm_num), smul_of_nonneg (by norm_num)]
    ext <;> norm_num
  have hdesc : IsDescentDirection exampleFunc x₀ d := by
    refine isDescentDirection_of_isEndpointC1On Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num)) exampleFunc_isEndpointC1On_ball_q4 ?_
    rw [hsum, compLt_zero_iff]
    norm_num
  exact ⟨hd_eq, hsum, hdesc⟩

/-- First-quadrant polynomial branch `F_Q1` of `exampleFunc`. -/
@[expose] def exampleQ1Branch (x : EuclideanSpace ℝ (Fin 2)) : NonemptyInterval ℝ :=
  unordered (2 * x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2 + x 0 - x 1)
    (4 * x 0 ^ 2 + 3 * x 0 * x 1 + 2 * x 1 ^ 2 + 2 * x 0 - 3 * x 1)

/-- Rational test point `x⁰ = (1, 1)`. -/
@[expose] noncomputable def tabX0 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
/-- Rational test point `x¹ = (-0.39141, 0.57188)`. -/
@[expose] noncomputable def tabX1 : EuclideanSpace ℝ (Fin 2) :=
  !₂[(-39141 : ℝ) / 100000, 57188 / 100000]
/-- Rational test point `x² = (-0.61157, 1.28271)`. -/
@[expose] noncomputable def tabX2 : EuclideanSpace ℝ (Fin 2) :=
  !₂[(-61157 : ℝ) / 100000, 128271 / 100000]
/-- Rational test point `x³ = (-0.71409, 1.25136)`. -/
@[expose] noncomputable def tabX3 : EuclideanSpace ℝ (Fin 2) :=
  !₂[(-71409 : ℝ) / 100000, 125136 / 100000]
/-- Rational test point `x⁴ = (-0.71926, 1.25136)`. -/
@[expose] noncomputable def tabX4 : EuclideanSpace ℝ (Fin 2) :=
  !₂[(-71926 : ℝ) / 100000, 125136 / 100000]

/-- Exact verification of the strict ordering `F_Q1(x⁴) ⪯ᵢ F_Q1(x³) ⪯ᵢ F_Q1(x²) ⪯ᵢ
F_Q1(x¹) ⪯ᵢ F_Q1(x⁰)` when all five points are evaluated via the Q1 branch `exampleQ1Branch`. -/
theorem table1_q1_branch_strictly_decreasing :
    exampleQ1Branch tabX4 ⪯ᵢ exampleQ1Branch tabX3 ∧
    exampleQ1Branch tabX3 ⪯ᵢ exampleQ1Branch tabX2 ∧
    exampleQ1Branch tabX2 ⪯ᵢ exampleQ1Branch tabX1 ∧
    exampleQ1Branch tabX1 ⪯ᵢ exampleQ1Branch tabX0 := by
  have h0 : exampleQ1Branch tabX0 = ⟨(5, 8), by norm_num⟩ := by
    simp [exampleQ1Branch, tabX0]; norm_num
  have h1_lt : 4 * (tabX1 0) ^ 2 + 3 * tabX1 0 * tabX1 1 + 2 * (tabX1 1) ^ 2 +
      2 * tabX1 0 - 3 * tabX1 1 ≤
      2 * (tabX1 0) ^ 2 + 2 * tabX1 0 * tabX1 1 + (tabX1 1) ^ 2 + tabX1 0 - tabX1 1 := by
    simp [tabX1]; norm_num
  have h2_lt : 4 * (tabX2 0) ^ 2 + 3 * tabX2 0 * tabX2 1 + 2 * (tabX2 1) ^ 2 +
      2 * tabX2 0 - 3 * tabX2 1 ≤
      2 * (tabX2 0) ^ 2 + 2 * tabX2 0 * tabX2 1 + (tabX2 1) ^ 2 + tabX2 0 - tabX2 1 := by
    simp [tabX2]; norm_num
  have h3_lt : 4 * (tabX3 0) ^ 2 + 3 * tabX3 0 * tabX3 1 + 2 * (tabX3 1) ^ 2 +
      2 * tabX3 0 - 3 * tabX3 1 ≤
      2 * (tabX3 0) ^ 2 + 2 * tabX3 0 * tabX3 1 + (tabX3 1) ^ 2 + tabX3 0 - tabX3 1 := by
    simp [tabX3]; norm_num
  have h4_lt : 4 * (tabX4 0) ^ 2 + 3 * tabX4 0 * tabX4 1 + 2 * (tabX4 1) ^ 2 +
      2 * tabX4 0 - 3 * tabX4 1 ≤
      2 * (tabX4 0) ^ 2 + 2 * tabX4 0 * tabX4 1 + (tabX4 1) ^ 2 + tabX4 0 - tabX4 1 := by
    simp [tabX4]; norm_num
  have s43 : exampleQ1Branch tabX4 ≺ᵢ exampleQ1Branch tabX3 := by
    simp only [exampleQ1Branch, unordered_of_ge h4_lt, unordered_of_ge h3_lt, compLt_def]
    exact ⟨by simp [tabX4, tabX3]; norm_num, by simp [tabX4, tabX3]; norm_num⟩
  have s32 : exampleQ1Branch tabX3 ≺ᵢ exampleQ1Branch tabX2 := by
    simp only [exampleQ1Branch, unordered_of_ge h3_lt, unordered_of_ge h2_lt, compLt_def]
    exact ⟨by simp [tabX3, tabX2]; norm_num, by simp [tabX3, tabX2]; norm_num⟩
  have s21 : exampleQ1Branch tabX2 ≺ᵢ exampleQ1Branch tabX1 := by
    simp only [exampleQ1Branch, unordered_of_ge h2_lt, unordered_of_ge h1_lt, compLt_def]
    exact ⟨by simp [tabX2, tabX1]; norm_num, by simp [tabX2, tabX1]; norm_num⟩
  have s10 : exampleQ1Branch tabX1 ≺ᵢ exampleQ1Branch tabX0 := by
    rw [h0]
    simp only [exampleQ1Branch, unordered_of_ge h1_lt, compLt_def]
    exact ⟨by simp [tabX1]; norm_num, by simp [tabX1]; norm_num⟩
  exact ⟨s43.compStrictLe, s32.compStrictLe, s21.compStrictLe, s10.compStrictLe⟩

/-- Counterexample showing non-monotonicity of the piecewise objective `exampleFunc` across
`tabX3` and `tabX4`: both lie in Quadrant 2 (`x 0 < 0`, `0 < x 1`), where
`(exampleFunc tabX3).snd < (exampleFunc tabX4).snd`, so `exampleFunc tabX4 ⪯ᵢ exampleFunc tabX3`
fails. -/
theorem erratum4_table1_piecewise_not_le :
    (exampleFunc tabX3).snd < (exampleFunc tabX4).snd ∧
    ¬ compLe (exampleFunc tabX4) (exampleFunc tabX3) ∧
    ¬ (exampleFunc tabX4 ⪯ᵢ exampleFunc tabX3) := by
  have h3 := exampleFunc_eq_q2 (x := tabX3) (by simp [tabX3]; norm_num) (by simp [tabX3]; norm_num)
  have h4 := exampleFunc_eq_q2 (x := tabX4) (by simp [tabX4]; norm_num) (by simp [tabX4]; norm_num)
  have hsnd : (exampleFunc tabX3).snd < (exampleFunc tabX4).snd := by
    rw [h3, h4, snd_unordered, snd_unordered]
    have h3_le : 2 * (tabX3 0) ^ 2 + 3 * tabX3 0 * tabX3 1 + (tabX3 1) ^ 2 + 2 * tabX3 0 -
        tabX3 1 ≤
        4 * (tabX3 0) ^ 2 + 2 * tabX3 0 * tabX3 1 + 2 * (tabX3 1) ^ 2 + tabX3 0 -
        3 * tabX3 1 := by
      simp [tabX3]; norm_num
    have h4_le : 2 * (tabX4 0) ^ 2 + 3 * tabX4 0 * tabX4 1 + (tabX4 1) ^ 2 + 2 * tabX4 0 -
        tabX4 1 ≤
        4 * (tabX4 0) ^ 2 + 2 * tabX4 0 * tabX4 1 + 2 * (tabX4 1) ^ 2 + tabX4 0 -
        3 * tabX4 1 := by
      simp [tabX4]; norm_num
    rw [max_eq_right h3_le, max_eq_right h4_le]
    simp [tabX3, tabX4]; norm_num
  exact ⟨hsnd, fun h ↦ hsnd.not_ge h.2, fun h ↦ hsnd.not_ge h.2.1⟩

private noncomputable def q2Lower (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 ^ 2 + 3 * x 0 * x 1 + 1 * x 1 ^ 2 + 2 * x 0 + (-1) * x 1

private noncomputable def q2Upper (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 + 1 * x 0 + (-3) * x 1

private lemma exampleFunc_eq_q2_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball tabX4 (1 / 10)) :
    exampleFunc x = unordered (q2Lower x) (q2Upper x) ∧ q2Lower x ≤ q2Upper x := by
  have hb := ball_coord_bounds hx
  have hx0_hi : x 0 < -(6 : ℝ) / 10 := by
    have : tabX4 0 = (-71926 : ℝ) / 100000 := rfl
    linarith [(abs_lt.mp hb.1).2]
  have hx0_lo : -(9 : ℝ) / 10 < x 0 := by
    have : tabX4 0 = (-71926 : ℝ) / 100000 := rfl
    linarith [(abs_lt.mp hb.1).1]
  have hx1_lo : (11 : ℝ) / 10 < x 1 := by
    have : tabX4 1 = (125136 : ℝ) / 100000 := rfl
    linarith [(abs_lt.mp hb.2).1]
  have hx1_hi : x 1 < (14 : ℝ) / 10 := by
    have : tabX4 1 = (125136 : ℝ) / 100000 := rfl
    linarith [(abs_lt.mp hb.2).2]
  have hq2 := exampleFunc_eq_q2 (by linarith) (by linarith)
  constructor
  · convert hq2 using 2 <;> simp [q2Lower, q2Upper] <;> ring
  · dsimp [q2Lower, q2Upper]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `exampleFunc` is endpoint `C¹` on the open ball `Metric.ball tabX4 (1 / 10)` in Quadrant 2. -/
theorem exampleFunc_isEndpointC1On_ball_x4 :
    IsEndpointC1On exampleFunc (Metric.ball tabX4 (1 / 10)) := by
  have h1 := quad2_hasFDerivAt 2 3 1 2 (-1)
  have h2 := quad2_hasFDerivAt 4 2 2 1 (-3)
  exact isEndpointC1On_of_eqOn_ball h1.1 h1.2 h2.1 h2.2 fun x hx ↦ exampleFunc_eq_q2_ball hx

/-- At `tabX4 = (-0.71926, 1.25136)`, the Quadrant 2 interval gradient of `exampleFunc` is
`([-2.25136, 2.87704], [-0.65506, 0.56692])`. -/
theorem exampleFunc_grad_x4 :
    intervalPartialDeriv exampleFunc 0 tabX4 =
      ⟨((-225136 : ℝ) / 100000, 287704 / 100000), by norm_num⟩ ∧
    intervalPartialDeriv exampleFunc 1 tabX4 =
      ⟨((-65506 : ℝ) / 100000, 56692 / 100000), by norm_num⟩ := by
  have hball : tabX4 ∈ Metric.ball tabX4 (1 / 10) := Metric.mem_ball_self (by norm_num)
  have heq : ∀ x ∈ Metric.ball tabX4 (1 / 10),
      (exampleFunc x).fst = q2Lower x ∧ (exampleFunc x).snd = q2Upper x := fun x hx ↦ by
    have hq := exampleFunc_eq_q2_ball hx
    exact ⟨by rw [hq.1, fst_unordered, min_eq_left hq.2],
      by rw [hq.1, snd_unordered, max_eq_right hq.2]⟩
  have h1 := (quad2_hasFDerivAt 2 3 1 2 (-1)).1 tabX4
  have h2 := (quad2_hasFDerivAt 4 2 2 1 (-3)).1 tabX4
  have hf1 : HasFDerivAt (fun y ↦ (exampleFunc y).fst) _ tabX4 :=
    h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hball) fun y hy ↦ (heq y hy).1)
  have hf2 : HasFDerivAt (fun y ↦ (exampleFunc y).snd) _ tabX4 :=
    h2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hball) fun y hy ↦ (heq y hy).2)
  have hdiff : IsEndpointDiffAt exampleFunc tabX4 :=
    ⟨hf1.differentiableAt, hf2.differentiableAt⟩
  have hx0 : tabX4 0 = (-71926 : ℝ) / 100000 := rfl
  have hx1 : tabX4 1 = (125136 : ℝ) / 100000 := rfl
  constructor
  · rw [hdiff.intervalPartialDeriv_eq 0, hf1.fderiv, hf2.fderiv]
    have ha : ((fun x ↦ (2 * 2 * x 0 + 3 * x 1 + 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 * x 0 + 2 * 1 * x 1 + -1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) tabX4)
        (EuclideanSpace.single 0 1) = 287704 / 100000 := by
      simp [hx0, hx1]; norm_num
    have hb : ((fun x ↦ (2 * 4 * x 0 + 2 * x 1 + 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 0 + 2 * 2 * x 1 + -3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) tabX4)
        (EuclideanSpace.single 0 1) = -225136 / 100000 := by
      simp [hx0, hx1]; norm_num
    rw [ha, hb, unordered_of_ge (by norm_num)]
  · rw [hdiff.intervalPartialDeriv_eq 1, hf1.fderiv, hf2.fderiv]
    have ha : ((fun x ↦ (2 * 2 * x 0 + 3 * x 1 + 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 * x 0 + 2 * 1 * x 1 + -1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) tabX4)
        (EuclideanSpace.single 1 1) = -65506 / 100000 := by
      simp [hx0, hx1]; norm_num
    have hb : ((fun x ↦ (2 * 4 * x 0 + 2 * x 1 + 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 0 + 2 * 2 * x 1 + -3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) tabX4)
        (EuclideanSpace.single 1 1) = 56692 / 100000 := by
      simp [hx0, hx1]; norm_num
    rw [ha, hb, unordered_of_le (by norm_num)]

/-- `tabX4 = (-0.71926, 1.25136)` is a critical point of `exampleFunc`. -/
theorem exampleFunc_isCriticalPoint_x4 : IsCriticalPoint exampleFunc tabX4 := by
  rw [isCriticalPoint_iff_forall_zero_mem]
  have hgrad := exampleFunc_grad_x4
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [hgrad.1]; exact ⟨by norm_num, by norm_num⟩
  · rw [hgrad.2]; exact ⟨by norm_num, by norm_num⟩

end Papers.arxiv_1907_09940
