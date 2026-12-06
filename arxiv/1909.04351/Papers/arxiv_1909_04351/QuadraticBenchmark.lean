module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Licio Romao, Kostas Margellos, Giuseppe
   Notarstefano, Antonis Papachristodoulou, "Subgradient averaging for multi-agent optimisation
   with different constraint sets", arXiv:1909.04351v2, https://arxiv.org/abs/1909.04351. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1909_04351.ProblemDefs

/-!
# Two-Agent Quadratic Benchmark Problem

Concrete two-agent constrained quadratic optimization benchmark and optimality analysis with
distinct local constraint boxes `X₁ = [-1, 1]²` and `X₂ = [1/2, 5/2]²`.

## Main declarations

* **Problem data** (`ProblemData`): `QEx1`, `QEx1_def`, `q1Ex1`, `q2Ex1`, `r1Ex1`, `r2Ex1`,
  `fEx1`, `fEx1_def`, `fEx1_apply`, `XEx1`, `XEx1_def`, `XEx1_zero`, `XEx1_one`,
  `feasibleSet_XEx1_eq`, `xHat1Ex1`, `xHat1Ex1_def`, `xHat2Ex1`, `xHat2Ex1_def`, `xStarEx1`,
  `xStarEx1_def`, `avgMatrixTwo`, `avgMatrixTwo_apply`, `duchiStepSize`, `duchiStepSize_def`,
  `duchiStepSize_apply`.
* **Standing properties & optimality** (`Optimality`): `convexCompactProblem_ex1`, `gradEx1`,
  `gradEx1_def`, `gradEx1_apply`, `gradEx1_mem_hilbertSubdiff`,
  `eq_gradEx1_of_mem_hilbertSubdiff`, `xHat1Ex1_isMinOn`, `xHat2Ex1_isMinOn`,
  `xStarEx1_isMinimizer`, `eq_xStarEx1_of_isMinimizer`, `metricProj_box_eq`, `QEx1Inv`,
  `QEx1_inv_eq`, `metricProj_eq_410`.

## Source correspondence

Formalizes the two-agent quadratic benchmark (Equation (3)) from Section 2.2, the closed-form
projected global-minimizer formula (`metricProj_eq_410`, line 410 of `RMNP_19_round_1_arxiv.tex`)
from Section 5.1, and exact subgradients and optimality properties used in Appendix 7.3 of Romao,
Margellos, Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`).

## Formalization notes

Exact differentiation (`gradEx1_apply`) yields `[6.4, -1.2]^T` at `xHat1Ex1` and `[6.13, -2.06]^T`
at `xHat2Ex1`, differing from `[12, -4]^T` and `[13.68, -3.94]^T` stated in Appendix 7.3
(`gradEx1_xHat_exact_vs_app73` in `BenchmarkExamples.lean`); see `Counterexample.lean` for the
corresponding discrepancy checks and trajectory counterexamples.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1909_04351

/-! ### 1. Problem Data and Basic Coordinate Formulas -/

section ProblemData

/-- Common quadratic-form matrix `Q` in the two-agent benchmark problem. -/
@[expose] noncomputable def QEx1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 6 / 5 else 2 / 5) else (if j = 0 then 2 / 5 else 9 / 5)

/-- Definitional unfolding of `QEx1`. -/
theorem QEx1_def :
    QEx1 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 6 / 5 else 2 / 5) else (if j = 0 then 2 / 5 else 9 / 5) := rfl

/-- Linear-term vector `q₁ = [8, -4]ᵀ` for agent 1. -/
@[expose] def q1Ex1 : EuclideanSpace ℝ (Fin 2) := !₂[8, -4]

/-- Linear-term vector `q₂ = [2.93, -11.46]ᵀ` for agent 2. -/
@[expose] noncomputable def q2Ex1 : EuclideanSpace ℝ (Fin 2) := !₂[293 / 100, -1146 / 100]

/-- Constant offset `r₁ = 20` for agent 1. -/
@[expose] def r1Ex1 : ℝ := 20

/-- Constant offset `r₂ = 25` for agent 2. -/
@[expose] def r2Ex1 : ℝ := 25

/-- Local quadratic objective `f_i(x) = xᵀ Q x + q_iᵀ x + r_i` for agent `i : Fin 2`. -/
@[expose] noncomputable def fEx1 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (dotProduct (WithLp.equiv 2 _ x) (QEx1 *ᵥ WithLp.equiv 2 _ x)) +
    ⟪if i = 0 then q1Ex1 else q2Ex1, x⟫_ℝ + (if i = 0 then r1Ex1 else r2Ex1)

/-- Definitional unfolding of `fEx1`. -/
theorem fEx1_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    fEx1 i x = (dotProduct (WithLp.equiv 2 _ x) (QEx1 *ᵥ WithLp.equiv 2 _ x)) +
      ⟪if i = 0 then q1Ex1 else q2Ex1, x⟫_ℝ + (if i = 0 then r1Ex1 else r2Ex1) := rfl

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

/-- Coordinate evaluation formula for `fEx1`. -/
@[simp, grind =]
theorem fEx1_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    fEx1 i x =
      (6 / 5 : ℝ) * x 0 ^ 2 + (4 / 5 : ℝ) * x 0 * x 1 + (9 / 5 : ℝ) * x 1 ^ 2 +
        if i = 0 then 8 * x 0 - 4 * x 1 + 20
        else (293 / 100 : ℝ) * x 0 - (1146 / 100 : ℝ) * x 1 + 25 := by
  rw [fEx1_def, inner_fin2]
  rcases fin_two_cases i with rfl | rfl
  · simp only [↓reduceIte, dotProduct, Matrix.mulVec, Fin.sum_univ_two, WithLp.equiv_apply,
      QEx1, Matrix.of_apply, q1Ex1, r1Ex1]
    change x 0 * (6 / 5 * x 0 + 2 / 5 * x 1) + x 1 * (2 / 5 * x 0 + 9 / 5 * x 1) +
      (8 * x 0 + -4 * x 1) + 20 = _
    ring
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, dotProduct, Matrix.mulVec, Fin.sum_univ_two, WithLp.equiv_apply,
      QEx1, Matrix.of_apply, q2Ex1, r2Ex1]
    change x 0 * (6 / 5 * x 0 + 2 / 5 * x 1) + x 1 * (2 / 5 * x 0 + 9 / 5 * x 1) +
      (293 / 100 * x 0 + -1146 / 100 * x 1) + 25 = _
    ring

private lemma fEx1_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fEx1 0 x = (6 / 5 : ℝ) * x 0 ^ 2 + (4 / 5 : ℝ) * x 0 * x 1 + (9 / 5 : ℝ) * x 1 ^ 2 +
      (8 * x 0 - 4 * x 1 + 20) := by
  rw [fEx1_apply]; simp

private lemma fEx1_one (x : EuclideanSpace ℝ (Fin 2)) :
    fEx1 1 x = (6 / 5 : ℝ) * x 0 ^ 2 + (4 / 5 : ℝ) * x 0 * x 1 + (9 / 5 : ℝ) * x 1 ^ 2 +
      ((293 / 100 : ℝ) * x 0 - (1146 / 100 : ℝ) * x 1 + 25) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [fEx1_apply, ite_eq_right h10]

/-- Local constraint boxes: `[-1, 1]²` for agent 1 and `[1/2, 5/2]²` for agent 2. -/
@[expose] noncomputable def XEx1 (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if i = 0 then {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1}
  else {x | 1 / 2 ≤ x 0 ∧ x 0 ≤ 5 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 5 / 2}

/-- Definitional unfolding of `XEx1`. -/
theorem XEx1_def (i : Fin 2) :
    XEx1 i = if i = 0 then {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1}
      else {x | 1 / 2 ≤ x 0 ∧ x 0 ≤ 5 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 5 / 2} := rfl

/-- Agent 1 constraint box `[-1, 1]²`. -/
theorem XEx1_zero :
    XEx1 0 = {x : EuclideanSpace ℝ (Fin 2) | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1} := rfl

/-- Agent 2 constraint box `[1/2, 5/2]²`. -/
theorem XEx1_one :
    XEx1 1 =
      {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ x 0 ∧ x 0 ≤ 5 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 5 / 2} := rfl

/-- Explicit box description of the common feasible set `[1/2, 1]²`. -/
theorem feasibleSet_XEx1_eq :
    feasibleSet XEx1 =
      {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 / 2 ≤ x 1 ∧ x 1 ≤ 1} := by
  ext x
  simp only [mem_feasibleSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
  · have h0 := hx 0; have h1 := hx 1
    rw [XEx1_zero] at h0; rw [XEx1_one] at h1
    exact ⟨h1.1, h0.2.1, h1.2.2.1, h0.2.2.2⟩
  · rcases fin_two_cases i with rfl | rfl
    · rw [XEx1_zero]; exact ⟨by linarith [hx.1], hx.2.1, by linarith [hx.2.2.1], hx.2.2.2⟩
    · rw [XEx1_one]; exact ⟨hx.1, by linarith [hx.2.1], hx.2.2.1, by linarith [hx.2.2.2]⟩

/-- Local minimizer `[-1, 1]ᵀ` of `fEx1 0` on `XEx1 0`. -/
@[expose] def xHat1Ex1 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]

/-- Definitional unfolding of `xHat1Ex1`. -/
theorem xHat1Ex1_def : xHat1Ex1 = !₂[-1, 1] := rfl

/-- Local minimizer `[1/2, 5/2]ᵀ` of `fEx1 1` on `XEx1 1`. -/
@[expose] noncomputable def xHat2Ex1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 5 / 2]

/-- Definitional unfolding of `xHat2Ex1`. -/
theorem xHat2Ex1_def : xHat2Ex1 = !₂[1 / 2, 5 / 2] := rfl

/-- Global minimizer `[1/2, 1]ᵀ` of `fEx1 0 + fEx1 1` on `feasibleSet XEx1`. -/
@[expose] noncomputable def xStarEx1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1]

/-- Definitional unfolding of `xStarEx1`. -/
theorem xStarEx1_def : xStarEx1 = !₂[1 / 2, 1] := rfl

/-- Complete-graph two-agent averaging matrix with all entries equal to `1/2`. -/
@[expose] noncomputable def avgMatrixTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2

/-- Evaluation of `avgMatrixTwo`. -/
@[simp, grind =]
theorem avgMatrixTwo_apply (i j : Fin 2) : avgMatrixTwo i j = 1 / 2 := rfl

/-- Standard dual-averaging step size `1 / √(k + 1)`. -/
@[expose] noncomputable def duchiStepSize (k : ℕ) : ℝ := 1 / Real.sqrt ((k : ℝ) + 1)

/-- Definitional unfolding of `duchiStepSize`. -/
theorem duchiStepSize_def (k : ℕ) : duchiStepSize k = 1 / Real.sqrt ((k : ℝ) + 1) := rfl

/-- Evaluation of `duchiStepSize`. -/
@[simp, grind =]
theorem duchiStepSize_apply (k : ℕ) : duchiStepSize k = 1 / Real.sqrt ((k : ℝ) + 1) := rfl

end ProblemData

/-! ### 2. Standing Assumptions, Gradients, and Optimality -/

section Optimality

private lemma quadForm_nonneg (u v : ℝ) :
    0 ≤ (6 / 5 : ℝ) * u ^ 2 + (4 / 5 : ℝ) * u * v + (9 / 5 : ℝ) * v ^ 2 := by
  have hid :
      (6 / 5 : ℝ) * u ^ 2 + (4 / 5 : ℝ) * u * v + (9 / 5 : ℝ) * v ^ 2 =
        (6 / 5 : ℝ) * (u + v / 3) ^ 2 + (5 / 3 : ℝ) * v ^ 2 := by
    ring
  rw [hid]; positivity

private lemma quadForm_ge_sq_sum (u v : ℝ) :
    u ^ 2 + v ^ 2 ≤ (6 / 5 : ℝ) * u ^ 2 + (4 / 5 : ℝ) * u * v + (9 / 5 : ℝ) * v ^ 2 := by
  have hsq : 0 ≤ (1 / 5 : ℝ) * (u + 2 * v) ^ 2 := by positivity
  linarith

private lemma isClosed_box (a b c d : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} := by
  rw [show {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} =
      ({x | a ≤ x 0} ∩ {x | x 0 ≤ b}) ∩ ({x | c ≤ x 1} ∩ {x | x 1 ≤ d}) by
    ext x; simp [Set.mem_ofPred_eq, and_assoc]]
  have h0 := PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1
  exact ((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))

private lemma isCompact_box {a b c d : ℝ} (R : ℝ)
    (hR : ∀ x : EuclideanSpace ℝ (Fin 2),
      a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d → ‖x‖ ≤ R) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
    (isClosed_box a b c d) fun x hx ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx

private lemma convex_box (a b c d : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} := by
  intro x hx y hy s t hs ht hst
  have hc : ∀ {l u p q : ℝ}, l ≤ p → p ≤ u → l ≤ q → q ≤ u →
      l ≤ s * p + t * q ∧ s * p + t * q ≤ u := fun {l u _ _} hlp hpu hlq hqu ↦
    ⟨by linarith [mul_le_mul_of_nonneg_left hlp hs, mul_le_mul_of_nonneg_left hlq ht,
          show s * l + t * l = l by rw [← add_mul, hst, one_mul]],
     by linarith [mul_le_mul_of_nonneg_left hpu hs, mul_le_mul_of_nonneg_left hqu ht,
          show s * u + t * u = u by rw [← add_mul, hst, one_mul]]⟩
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨(hc hx.1 hx.2.1 hy.1 hy.2.1).1, (hc hx.1 hx.2.1 hy.1 hy.2.1).2,
    (hc hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2).1, (hc hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2).2⟩

/-- The two-agent quadratic benchmark satisfies `ConvexCompactProblem`. -/
theorem convexCompactProblem_ex1 : ConvexCompactProblem fEx1 XEx1 := by
  refine ⟨fun i ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun i ↦ ?_, ?_⟩
  · have hb_eq : b = 1 - a := by linarith
    have hdiff :
        a * fEx1 i x + b * fEx1 i y - fEx1 i (a • x + b • y) =
          a * b * ((6 / 5 : ℝ) * (x 0 - y 0) ^ 2 + (4 / 5 : ℝ) * (x 0 - y 0) * (x 1 - y 1) +
            (9 / 5 : ℝ) * (x 1 - y 1) ^ 2) := by
      rcases fin_two_cases i with rfl | rfl
      · simp only [fEx1_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
      · simp only [fEx1_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
    have hnn : 0 ≤ a * fEx1 i x + b * fEx1 i y - fEx1 i (a • x + b • y) := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg (x 0 - y 0) (x 1 - y 1))
    linarith [show a • fEx1 i x + b • fEx1 i y = a * fEx1 i x + b * fEx1 i y from rfl]
  · rcases fin_two_cases i with rfl | rfl
    · refine ⟨isCompact_box 2 fun x hx ↦ ?_, convex_box (-1) 1 (-1) 1⟩
      have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    · refine ⟨isCompact_box 4 fun x hx ↦ ?_, convex_box (1 / 2) (5 / 2) (1 / 2) (5 / 2)⟩
      have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  · refine ⟨!₂[3 / 4, 3 / 4], mem_interior.mpr ⟨Metric.ball !₂[3 / 4, 3 / 4] (1 / 4), ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : |y 0 - 3 / 4| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[3 / 4, 3 / 4]) 0).trans_lt hy
    have h1 : |y 1 - 3 / 4| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[3 / 4, 3 / 4]) 1).trans_lt hy
    rw [abs_sub_lt_iff] at h0 h1; rw [feasibleSet_XEx1_eq]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact gradient `2 Q x + q_i` of the local quadratic objective `fEx1 i` at `x`. -/
@[expose] noncomputable def gradEx1 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (QEx1 *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) x)) +
    if i = 0 then q1Ex1 else q2Ex1

/-- Definitional unfolding of `gradEx1`. -/
theorem gradEx1_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradEx1 i x =
      (2 : ℝ) • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (QEx1 *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) x)) +
        if i = 0 then q1Ex1 else q2Ex1 := rfl

/-- Coordinate representation of `gradEx1`. -/
@[simp, grind =]
theorem gradEx1_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradEx1 i x =
      !₂[(12 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1 + if i = 0 then 8 else 293 / 100,
        (4 / 5 : ℝ) * x 0 + (18 / 5 : ℝ) * x 1 + if i = 0 then -4 else -1146 / 100] := by
  ext j
  rcases fin_two_cases i with rfl | rfl <;> fin_cases j <;>
    simp [gradEx1_def, QEx1, q1Ex1, q2Ex1, Matrix.mulVec] <;> ring

private lemma gradEx1_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradEx1 0 x = !₂[(12 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1 + 8,
      (4 / 5 : ℝ) * x 0 + (18 / 5 : ℝ) * x 1 - 4] := by
  rw [gradEx1_apply]; ext j; fin_cases j; · simp
  · simp; ring

private lemma gradEx1_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradEx1 1 x = !₂[(12 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1 + 293 / 100,
      (4 / 5 : ℝ) * x 0 + (18 / 5 : ℝ) * x 1 - 1146 / 100] := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [gradEx1_apply, ite_eq_right h10, ite_eq_right h10]
  ext j; fin_cases j; · simp
  · simp; ring

private lemma fEx1_sub_eq_inner_add_quad (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    fEx1 i y - fEx1 i x =
      ⟪gradEx1 i x, y - x⟫_ℝ +
        ((6 / 5 : ℝ) * (y 0 - x 0) ^ 2 + (4 / 5 : ℝ) * (y 0 - x 0) * (y 1 - x 1) +
          (9 / 5 : ℝ) * (y 1 - x 1) ^ 2) := by
  rcases fin_two_cases i with rfl | rfl
  · rw [fEx1_zero, fEx1_zero, inner_fin2, gradEx1_zero]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [fEx1_one, fEx1_one, inner_fin2, gradEx1_one]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- `gradEx1 i x` belongs to the Hilbert subdifferential of `fEx1 i` at `x`. -/
theorem gradEx1_mem_hilbertSubdiff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradEx1 i x ∈ Optimization.hilbertSubdiff (fEx1 i) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  linarith [fEx1_sub_eq_inner_add_quad i x y, quadForm_nonneg (y 0 - x 0) (y 1 - x 1)]

/-- Uniqueness of the subgradient of `fEx1 i` at `x`: every subgradient equals `gradEx1 i x`. -/
theorem eq_gradEx1_of_mem_hilbertSubdiff {i : Fin 2} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Optimization.hilbertSubdiff (fEx1 i) x) : p = gradEx1 i x := by
  rw [Optimization.mem_hilbertSubdiff_iff] at hp
  let d : EuclideanSpace ℝ (Fin 2) := p - gradEx1 i x
  let y : EuclideanSpace ℝ (Fin 2) := x + (1 / 4 : ℝ) • d
  have hy := hp y; have hid := fEx1_sub_eq_inner_add_quad i x y
  have hyx : y - x = (1 / 4 : ℝ) • d := by dsimp only [y]; abel
  have hinner : ⟪p - gradEx1 i x, y - x⟫_ℝ = (1 / 4 : ℝ) * (d 0 ^ 2 + d 1 ^ 2) := by
    rw [hyx, real_inner_smul_right, inner_fin2]
    change (1 / 4 : ℝ) * (d 0 * d 0 + d 1 * d 1) = _; ring
  have h0 : y 0 - x 0 = (1 / 4 : ℝ) * d 0 := by simpa using congrArg (fun v ↦ v 0) hyx
  have h1 : y 1 - x 1 = (1 / 4 : ℝ) * d 1 := by simpa using congrArg (fun v ↦ v 1) hyx
  have hineq : (1 / 4 : ℝ) * (d 0 ^ 2 + d 1 ^ 2) ≤ (1 / 16 : ℝ) *
      ((6 / 5 : ℝ) * d 0 ^ 2 + (4 / 5 : ℝ) * d 0 * d 1 + (9 / 5 : ℝ) * d 1 ^ 2) := by
    rw [← hinner, inner_sub_left]; rw [h0, h1] at hid; linarith
  have hd0 : d 0 = 0 := by
    nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 0 - d 1 / 2)]
  have hd1 : d 1 = 0 := by
    nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 0 - d 1 / 2)]
  ext j; fin_cases j <;> exact sub_eq_zero.mp (by first | exact hd0 | exact hd1)

/-- Optimality of `xHat1Ex1 = [-1, 1]ᵀ` for `fEx1 0` over `XEx1 0`. -/
theorem xHat1Ex1_isMinOn : xHat1Ex1 ∈ XEx1 0 ∧ IsMinOn (fEx1 0) (XEx1 0) xHat1Ex1 := by
  refine ⟨by rw [XEx1_zero]; norm_num [xHat1Ex1], fun y hy ↦ ?_⟩
  rw [XEx1_zero] at hy
  have hid := fEx1_sub_eq_inner_add_quad 0 xHat1Ex1 y
  have hinner : 0 ≤ ⟪gradEx1 0 xHat1Ex1, y - xHat1Ex1⟫_ℝ := by
    rw [inner_fin2, gradEx1_zero]
    change 0 ≤ ((12 / 5 : ℝ) * (-1) + (4 / 5 : ℝ) * 1 + 8) * (y 0 - (-1)) +
      ((4 / 5 : ℝ) * (-1) + (18 / 5 : ℝ) * 1 - 4) * (y 1 - 1)
    nlinarith [hy.1, hy.2.2.2]
  change fEx1 0 xHat1Ex1 ≤ fEx1 0 y
  rw [← sub_nonneg, hid]; exact add_nonneg hinner (quadForm_nonneg _ _)

/-- Optimality of `xHat2Ex1 = [1/2, 5/2]ᵀ` for `fEx1 1` over `XEx1 1`. -/
theorem xHat2Ex1_isMinOn : xHat2Ex1 ∈ XEx1 1 ∧ IsMinOn (fEx1 1) (XEx1 1) xHat2Ex1 := by
  refine ⟨by rw [XEx1_one]; norm_num [xHat2Ex1], fun y hy ↦ ?_⟩
  rw [XEx1_one] at hy
  have hid := fEx1_sub_eq_inner_add_quad 1 xHat2Ex1 y
  have hinner : 0 ≤ ⟪gradEx1 1 xHat2Ex1, y - xHat2Ex1⟫_ℝ := by
    rw [inner_fin2, gradEx1_one]
    change 0 ≤ ((12 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * (5 / 2) + 293 / 100) * (y 0 - 1 / 2) +
      ((4 / 5 : ℝ) * (1 / 2) + (18 / 5 : ℝ) * (5 / 2) - 1146 / 100) * (y 1 - 5 / 2)
    nlinarith [hy.1, hy.2.2.2]
  change fEx1 1 xHat2Ex1 ≤ fEx1 1 y
  rw [← sub_nonneg, hid]; exact add_nonneg hinner (quadForm_nonneg _ _)

private lemma totalObj_fEx1_sub_xStarEx1 (y : EuclideanSpace ℝ (Fin 2)) :
    totalObj fEx1 y - totalObj fEx1 xStarEx1 =
      (1493 / 100 : ℝ) * (y 0 - 1 / 2) + (-373 / 50 : ℝ) * (y 1 - 1) +
        2 * ((6 / 5 : ℝ) * (y 0 - 1 / 2) ^ 2 + (4 / 5 : ℝ) * (y 0 - 1 / 2) * (y 1 - 1) +
          (9 / 5 : ℝ) * (y 1 - 1) ^ 2) := by
  have h0 := fEx1_sub_eq_inner_add_quad 0 xStarEx1 y
  have h1 := fEx1_sub_eq_inner_add_quad 1 xStarEx1 y
  rw [inner_fin2, gradEx1_zero] at h0; rw [inner_fin2, gradEx1_one] at h1
  have htot : totalObj fEx1 y - totalObj fEx1 xStarEx1 =
      (fEx1 0 y - fEx1 0 xStarEx1) + (fEx1 1 y - fEx1 1 xStarEx1) := by
    simp only [totalObj_apply, Fin.sum_univ_two]; ring
  rw [htot, h0, h1]
  change (((12 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * 1 + 8) * (y 0 - 1 / 2) +
    ((4 / 5 : ℝ) * (1 / 2) + (18 / 5 : ℝ) * 1 - 4) * (y 1 - 1) +
    ((6 / 5 : ℝ) * (y 0 - 1 / 2) ^ 2 + (4 / 5 : ℝ) * (y 0 - 1 / 2) * (y 1 - 1) +
      (9 / 5 : ℝ) * (y 1 - 1) ^ 2)) + (((12 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * 1 + 293 / 100) *
    (y 0 - 1 / 2) + ((4 / 5 : ℝ) * (1 / 2) + (18 / 5 : ℝ) * 1 - 1146 / 100) * (y 1 - 1) +
    ((6 / 5 : ℝ) * (y 0 - 1 / 2) ^ 2 + (4 / 5 : ℝ) * (y 0 - 1 / 2) * (y 1 - 1) +
      (9 / 5 : ℝ) * (y 1 - 1) ^ 2)) = _; ring

/-- Global optimality of `xStarEx1 = [1/2, 1]ᵀ` for `totalObj fEx1` over `feasibleSet XEx1`. -/
theorem xStarEx1_isMinimizer : IsMinimizer fEx1 XEx1 xStarEx1 := by
  refine ⟨by rw [feasibleSet_XEx1_eq]; norm_num [xStarEx1], fun y hy ↦ ?_⟩
  rw [feasibleSet_XEx1_eq] at hy
  have hid := totalObj_fEx1_sub_xStarEx1 y
  have hlin : 0 ≤ (1493 / 100 : ℝ) * (y 0 - 1 / 2) + (-373 / 50 : ℝ) * (y 1 - 1) := by
    nlinarith [hy.1, hy.2.2.2]
  change totalObj fEx1 xStarEx1 ≤ totalObj fEx1 y
  rw [← sub_nonneg, hid]; exact add_nonneg hlin (mul_nonneg (by norm_num) (quadForm_nonneg _ _))

/-- Uniqueness of the global minimizer `xStarEx1` for `fEx1` over `feasibleSet XEx1`. -/
theorem eq_xStarEx1_of_isMinimizer {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsMinimizer fEx1 XEx1 x) : x = xStarEx1 := by
  have hxmem := hx.mem; rw [feasibleSet_XEx1_eq] at hxmem
  have hle := hx.le xStarEx1_isMinimizer.mem; have hid := totalObj_fEx1_sub_xStarEx1 x
  have hq := quadForm_ge_sq_sum (x 0 - 1 / 2) (x 1 - 1)
  have hlin : 0 ≤ (1493 / 100 : ℝ) * (x 0 - 1 / 2) + (-373 / 50 : ℝ) * (x 1 - 1) := by
    nlinarith [hxmem.1, hxmem.2.2.2]
  have hsq : (x 0 - 1 / 2) ^ 2 + (x 1 - 1) ^ 2 ≤ 0 := by linarith
  have hx0 : x 0 = 1 / 2 := by nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1)]
  have hx1 : x 1 = 1 := by nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1)]
  ext i; fin_cases i <;> assumption

private lemma box_coord_proj_ineq {a b u y : ℝ} (hy : a ≤ y ∧ y ≤ b) :
    (u - min b (max a u)) * (y - min b (max a u)) ≤ 0 := by
  rcases le_total u a with hua | hau
  · rw [max_eq_left hua, min_eq_right (hy.1.trans hy.2)]; nlinarith [hy.1]
  · rcases le_total u b with hub | hbu
    · rw [max_eq_right hau, min_eq_right hub]; ring_nf; exact le_rfl
    · rw [max_eq_right hau, min_eq_left hbu]; nlinarith [hy.2]

/-- Closed-form coordinatewise metric projection onto a nonempty closed rectangle `[a, b] × [c, d]`
in `EuclideanSpace ℝ (Fin 2)`. -/
theorem metricProj_box_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj
        {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} v =
      !₂[min b (max a (v 0)), min d (max c (v 1))] := by
  have hne : {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d}.Nonempty :=
    ⟨!₂[a, c], by simp [hab, hcd]⟩
  symm; rw [Optimization.eq_metricProj_iff hne (isClosed_box a b c d) (convex_box a b c d)]
  refine ⟨⟨le_min hab (le_max_left _ _), min_le_left _ _,
    le_min hcd (le_max_left _ _), min_le_left _ _⟩, fun y hy ↦ ?_⟩
  rw [inner_fin2]
  exact add_nonpos (box_coord_proj_ineq ⟨hy.1, hy.2.1⟩) (box_coord_proj_ineq ⟨hy.2.2.1, hy.2.2.2⟩)

/-- Explicit inverse matrix of `QEx1`. -/
@[expose] noncomputable def QEx1Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 9 / 10 else -(1 / 5))
    else (if j = 0 then -(1 / 5) else 3 / 5)

/-- Verification that `QEx1⁻¹ = QEx1Inv`. -/
theorem QEx1_inv_eq : QEx1⁻¹ = QEx1Inv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QEx1, QEx1Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Closed-form projected vector characterizing the global minimizer `xStarEx1` on
`feasibleSet XEx1`. -/
theorem metricProj_eq_410 :
    Optimization.metricProj (feasibleSet XEx1)
        (-(1 / 8 : ℝ) • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
          (QEx1⁻¹ *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (q1Ex1 + q2Ex1)))) =
      xStarEx1 := by
  rw [feasibleSet_XEx1_eq, QEx1_inv_eq]
  have hw :
      -(1 / 8 : ℝ) • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (QEx1Inv *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (q1Ex1 + q2Ex1))) =
        !₂[-12929 / 8000, 5731 / 4000] := by
    ext j; rcases fin_two_cases j with rfl | rfl
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change -(1 / 8 : ℝ) * (QEx1Inv *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (q1Ex1 + q2Ex1)) 0 =
        -12929 / 8000
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; dsimp [QEx1Inv, q1Ex1, q2Ex1]; norm_num
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change -(1 / 8 : ℝ) * (QEx1Inv *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (q1Ex1 + q2Ex1)) 1 = 5731 / 4000
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; dsimp [QEx1Inv, q1Ex1, q2Ex1]; norm_num
  rw [hw, metricProj_box_eq (by norm_num) (by norm_num)]
  ext i; rcases fin_two_cases i with rfl | rfl <;> (simp [xStarEx1]; norm_num)

end Optimality

end Papers.arxiv_1909_04351
