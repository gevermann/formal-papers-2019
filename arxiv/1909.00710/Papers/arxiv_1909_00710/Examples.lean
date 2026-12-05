module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poonam Kesarwani and Joydeep Dutta,
   "Charnes-Cooper Scalarization and Convex Vector Optimization", arXiv:1909.00710 (v1),
   https://arxiv.org/abs/1909.00710. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_00710.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: Convex Bi-Objective Test Problems (Schaffer, Jahn, Binh, and Nonsmooth)

This module formalizes all four convex bi-objective test problems from Section 4 of Poonam
Kesarwani and Joydeep Dutta, *Charnes-Cooper Scalarization and Convex Vector Optimization*
(`arXiv:1909.00710v1`, `CC_Saclar.tex`):

- **Example 4.1 (Schaffer problem)**: `f_1(x) = x^2`, `f_2(x) = (x - 2)^2` on
  `X = [-10, 10] ⊆ ℝ`. We prove convexity, compactness, exact Pareto set characterization
  `[0, 2]`, and a concrete one-step Algorithm CC1 convergence witness from `x₀ = 5` to `x₁ = 1`.
- **Example 4.2 (Jahn problem)**: `f_1(x_1, x_2) = x_1`, `f_2(x_1, x_2) = x_2` on
  the Euclidean unit disk `X = {x ∈ ℝ² | x_1^2 + x_2^2 ≤ 1}`. We prove convexity, compactness,
  exact Pareto set characterization `{x | x_1^2 + x_2^2 = 1 ∧ x_1 ≤ 0 ∧ x_2 ≤ 0}`, and separation
  of Pareto efficiency from Geoffrion proper efficiency at `(-1, 0)`.
- **Example 4.3 (Binh problem)**: `f_1(x_1, x_2) = 4 x_1^2 + 4 x_2^2`,
  `f_2(x_1, x_2) = (x_1 - 5)^2 + (x_2 - 5)^2` on `X = [-5, 10]^2 ⊆ ℝ²`. We prove convexity,
  compactness, exact Pareto set characterization `{(t, t) | t ∈ [0, 5]}`, and a concrete Algorithm
  CC1 step from `(10, 10)` to `(1, 1)`.
- **Example 4.4 (nonsmooth bi-objective problem)**:
  `f_1(x_1, x_2) = max(x_1, x_2)`, `f_2(x_1, x_2) = |x_1| + |x_2|` on `X = [-2, 2]^2 ⊆ ℝ²`. We
  prove convexity, compactness, exact Pareto set characterization `{(t, t) | t ∈ [-2, 0]}`,
  and genuine non-differentiability of `f_1` at `(0, 0)`.

## Main declarations

- `Papers.arxiv_1909_00710.schafferObj`, `Papers.arxiv_1909_00710.schafferSet`,
  `Papers.arxiv_1909_00710.isCompact_schafferSet`, `Papers.arxiv_1909_00710.convex_schafferSet`,
  `Papers.arxiv_1909_00710.convexOn_schafferObj`,
  `Papers.arxiv_1909_00710.isEfficient_schaffer_iff`,
  `Papers.arxiv_1909_00710.schaffer_cc1_step_witness`.
- `Papers.arxiv_1909_00710.jahnObj`, `Papers.arxiv_1909_00710.jahnSet`,
  `Papers.arxiv_1909_00710.isCompact_jahnSet`, `Papers.arxiv_1909_00710.convex_jahnSet`,
  `Papers.arxiv_1909_00710.convexOn_jahnObj`, `Papers.arxiv_1909_00710.isEfficient_jahn_iff`,
  `Papers.arxiv_1909_00710.jahn_negOne_zero_isEfficient_not_geoffrion`.
- `Papers.arxiv_1909_00710.binhObj`, `Papers.arxiv_1909_00710.binhSet`,
  `Papers.arxiv_1909_00710.isCompact_binhSet`, `Papers.arxiv_1909_00710.convex_binhSet`,
  `Papers.arxiv_1909_00710.convexOn_binhObj`, `Papers.arxiv_1909_00710.isEfficient_binh_iff`,
  `Papers.arxiv_1909_00710.binh_cc1_step_witness`.
- `Papers.arxiv_1909_00710.nonsmoothObj`, `Papers.arxiv_1909_00710.nonsmoothBoxSet`,
  `Papers.arxiv_1909_00710.isCompact_nonsmoothBoxSet`,
  `Papers.arxiv_1909_00710.convex_nonsmoothBoxSet`,
  `Papers.arxiv_1909_00710.convexOn_nonsmoothObj`,
  `Papers.arxiv_1909_00710.isEfficient_nonsmooth_iff`,
  `Papers.arxiv_1909_00710.not_differentiableAt_nonsmoothObj_zero`.

## Source correspondence

Anchored to `CC_Saclar.tex` (`arXiv:1909.00710v1`, Section 4, lines 253–300):

- Example 4.1 (lines 259–267): `schafferObj`, `schafferSet`, `isCompact_schafferSet`,
  `convex_schafferSet`, `convexOn_schafferObj`, `isEfficient_schaffer_iff`,
  `schaffer_cc1_step_witness`.
- Example 4.2 (lines 268–276): `jahnObj`, `jahnSet`, `isCompact_jahnSet`, `convex_jahnSet`,
  `convexOn_jahnObj`, `isEfficient_jahn_iff`, `jahn_negOne_zero_isEfficient_not_geoffrion`.
- Example 4.3 (lines 277–287): `binhObj`, `binhSet`, `isCompact_binhSet`, `convex_binhSet`,
  `convexOn_binhObj`, `isEfficient_binh_iff`, `binh_cc1_step_witness`.
- Example 4.4 (lines 289–299): `nonsmoothObj`, `nonsmoothBoxSet`, `isCompact_nonsmoothBoxSet`,
  `convex_nonsmoothBoxSet`, `convexOn_nonsmoothObj`, `isEfficient_nonsmooth_iff`,
  `not_differentiableAt_nonsmoothObj_zero`.

## Formalization Notes

No statement adjustments were needed in Section 4.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1909_00710

/-! ### Helper for 2D Euclidean Boxes -/

/-- Construct a vector `(a, b) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def mkE2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

@[simp, grind =]
theorem mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl

@[simp, grind =]
theorem mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

private lemma isCompact_boxE2 (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ a ≤ x 1 ∧ x 1 ≤ b} := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ a ≤ x 1 ∧ x 1 ≤ b} =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc a b) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_univ_pi, mem_Icc, Fin.forall_fin_two]
    constructor
    · rintro ⟨h0l, h0u, h1l, h1u⟩
      exact ⟨WithLp.equiv 2 (Fin 2 → ℝ) x, ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, by simp⟩
    · rintro ⟨y, ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, rfl⟩
      exact ⟨h0l, h0u, h1l, h1u⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.continuous_of_finiteDimensional

private lemma convex_boxE2 (a b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ a ≤ x 1 ∧ x 1 ≤ b} := by
  rintro x ⟨hx0l, hx0u, hx1l, hx1u⟩ y ⟨hy0l, hy0u, hy1l, hy1u⟩ u v hu hv huv
  have hc : ∀ k : Fin 2, (u • x + v • y) k = u * x k + v * y k := fun k ↦ by
    simp [PiLp.add_apply, PiLp.smul_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc 0]
    have h1 := mul_le_mul_of_nonneg_left hx0l hu
    have h2 := mul_le_mul_of_nonneg_left hy0l hv
    linarith [show u * a + v * a = a by rw [← add_mul, huv, one_mul]]
  · rw [hc 0]
    have h1 := mul_le_mul_of_nonneg_left hx0u hu
    have h2 := mul_le_mul_of_nonneg_left hy0u hv
    linarith [show u * b + v * b = b by rw [← add_mul, huv, one_mul]]
  · rw [hc 1]
    have h1 := mul_le_mul_of_nonneg_left hx1l hu
    have h2 := mul_le_mul_of_nonneg_left hy1l hv
    linarith [show u * a + v * a = a by rw [← add_mul, huv, one_mul]]
  · rw [hc 1]
    have h1 := mul_le_mul_of_nonneg_left hx1u hu
    have h2 := mul_le_mul_of_nonneg_left hy1u hv
    linarith [show u * b + v * b = b by rw [← add_mul, huv, one_mul]]

/-! ### Example 4.1: Schaffer Problem -/

section Schaffer

/-- Objectives of Example 4.1 (Schaffer problem): `f_1(x) = x^2`, `f_2(x) = (x - 2)^2`. -/
def schafferObj (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then x ^ 2 else (x - 2) ^ 2

/-- Definitional unfolding of `schafferObj`. -/
theorem schafferObj_def (i : Fin 2) (x : ℝ) :
    schafferObj i x = if i = 0 then x ^ 2 else (x - 2) ^ 2 := rfl

@[simp]
private lemma schafferObj_zero (x : ℝ) : schafferObj 0 x = x ^ 2 := rfl

@[simp]
private lemma schafferObj_one (x : ℝ) : schafferObj 1 x = (x - 2) ^ 2 := rfl

/-- Feasible set of Example 4.1 (Schaffer problem): `X = [-10, 10] ⊆ ℝ`. -/
def schafferSet : Set ℝ :=
  Set.Icc (-10 : ℝ) 10

/-- Definitional unfolding of `schafferSet`. -/
theorem schafferSet_def : schafferSet = Set.Icc (-10 : ℝ) 10 := rfl

/-- `schafferSet` is compact. -/
theorem isCompact_schafferSet : IsCompact schafferSet := isCompact_Icc

/-- `schafferSet` is convex. -/
theorem convex_schafferSet : Convex ℝ schafferSet := convex_Icc (-10) 10

/-- Both objectives of the Schaffer problem are convex on `ℝ`. -/
theorem convexOn_schafferObj (i : Fin 2) : ConvexOn ℝ Set.univ (schafferObj i) := by
  fin_cases i
  · exact (Even.convexOn_pow (by decide : Even 2) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2))
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change (a * x + b * y - 2) ^ 2 ≤ a * (x - 2) ^ 2 + b * (y - 2) ^ 2
    have hb' : b = 1 - a := by linarith
    have hdiff : a * (x - 2) ^ 2 + b * (y - 2) ^ 2 - (a * x + b * y - 2) ^ 2 =
        a * b * (x - y) ^ 2 := by subst hb'; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

/-- Exact Pareto set of Example 4.1 (Schaffer problem): `x` is a Pareto minimizer if and only if
`x ∈ [0, 2]`. -/
theorem isEfficient_schaffer_iff {x : ℝ} :
    Multiobjective.IsEfficient schafferSet (fun z i ↦ schafferObj i z) x ↔
      x ∈ Set.Icc (0 : ℝ) 2 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨hx, hpareto⟩
    constructor
    · by_contra hlt
      push Not at hlt
      refine hpareto 0 ⟨by norm_num, by norm_num⟩ (fun i ↦ ?_) 0 ?_
      · fin_cases i
        · change (0 : ℝ) ^ 2 ≤ x ^ 2; nlinarith
        · change (0 - 2 : ℝ) ^ 2 ≤ (x - 2) ^ 2; nlinarith
      · change (0 : ℝ) ^ 2 < x ^ 2; nlinarith
    · by_contra hgt
      push Not at hgt
      refine hpareto 2 ⟨by norm_num, by norm_num⟩ (fun i ↦ ?_) 1 ?_
      · fin_cases i
        · change (2 : ℝ) ^ 2 ≤ x ^ 2; nlinarith
        · change (2 - 2 : ℝ) ^ 2 ≤ (x - 2) ^ 2; nlinarith
      · change (2 - 2 : ℝ) ^ 2 < (x - 2) ^ 2; nlinarith
  · rintro ⟨hx0, hx2⟩
    refine ⟨⟨by linarith, by linarith⟩, fun y _ hle r hr ↦ ?_⟩
    have h0 : y ^ 2 ≤ x ^ 2 := hle 0
    have h1 : (y - 2) ^ 2 ≤ (x - 2) ^ 2 := hle 1
    have hyeq : y = x := by nlinarith
    subst hyeq
    exact lt_irrefl _ hr

/-- Explicit Algorithm CC1 step witness for Example 4.1: starting from `x₀ = 5`, `y = 1` solves
the Charnes–Cooper subproblem `P(f, X, 5)` and is Pareto efficient. -/
theorem schaffer_cc1_step_witness :
    (1 : ℝ) ∈ ccSolSet schafferObj schafferSet 5 ∧
      Multiobjective.IsEfficient schafferSet (fun z i ↦ schafferObj i z) 1 := by
  refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩, fun y _ ↦ ?_⟩,
    isEfficient_schaffer_iff.2 ⟨by norm_num, by norm_num⟩⟩
  · fin_cases i
    · change (1 : ℝ) ^ 2 ≤ 5 ^ 2; norm_num
    · change (1 - 2 : ℝ) ^ 2 ≤ (5 - 2) ^ 2; norm_num
  · change ccObj schafferObj 1 ≤ ccObj schafferObj y
    simp only [ccObj_apply, Fin.sum_univ_two, schafferObj_zero, schafferObj_one]
    nlinarith [sq_nonneg (y - 1)]

end Schaffer

/-! ### Example 4.2: Jahn Problem -/

section Jahn

/-- Objectives of Example 4.2 (Jahn problem): `f_1(x_1, x_2) = x_1`, `f_2(x_1, x_2) = x_2`. -/
def jahnObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x i

/-- Definitional unfolding of `jahnObj`. -/
theorem jahnObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    jahnObj i x = x i := rfl

/-- Feasible set of Example 4.2 (Jahn problem): closed unit disk `{x ∈ ℝ² | x_0^2 + x_1^2 ≤ 1}`.
-/
def jahnSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1}

/-- Definitional unfolding of `jahnSet`. -/
theorem jahnSet_def : jahnSet = {x : EuclideanSpace ℝ (Fin 2) | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1} := rfl

private lemma jahnSet_eq_closedBall :
    jahnSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  rw [jahnSet_def, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    have : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg x]
  · intro h
    have : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) h
    linarith

/-- `jahnSet` is compact. -/
theorem isCompact_jahnSet : IsCompact jahnSet :=
  jahnSet_eq_closedBall ▸ isCompact_closedBall 0 1

/-- `jahnSet` is convex. -/
theorem convex_jahnSet : Convex ℝ jahnSet :=
  jahnSet_eq_closedBall ▸ convex_closedBall 0 1

/-- Both objectives of the Jahn problem are convex on `ℝ²`. -/
theorem convexOn_jahnObj (i : Fin 2) : ConvexOn ℝ Set.univ (jahnObj i) :=
  (EuclideanSpace.proj i).toLinearMap.convexOn convex_univ

/-- Exact Pareto set of Example 4.2 (Jahn problem): `x` is a Pareto minimizer if and only if `x`
lies on the lower-left quarter-circle `x_0^2 + x_1^2 = 1 ∧ x_0 ≤ 0 ∧ x_1 ≤ 0`. -/
theorem isEfficient_jahn_iff {x : EuclideanSpace ℝ (Fin 2)} :
    Multiobjective.IsEfficient jahnSet (fun z i ↦ jahnObj i z) x ↔
      (x 0) ^ 2 + (x 1) ^ 2 = 1 ∧ x 0 ≤ 0 ∧ x 1 ≤ 0 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨hx, hpareto⟩
    have hx_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := hx
    have hx0_le : x 0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let y : EuclideanSpace ℝ (Fin 2) := mkE2 0 (x 1)
      have hy : y ∈ jahnSet := by
        change (y 0) ^ 2 + (y 1) ^ 2 ≤ 1
        rw [mkE2_zero, mkE2_one]; nlinarith
      exact hpareto y hy (fun i ↦ by fin_cases i <;> simp [jahnObj, y, hpos.le])
        0 (by simp [jahnObj, y, hpos])
    have hx1_le : x 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let y : EuclideanSpace ℝ (Fin 2) := mkE2 (x 0) 0
      have hy : y ∈ jahnSet := by
        change (y 0) ^ 2 + (y 1) ^ 2 ≤ 1
        rw [mkE2_zero, mkE2_one]; nlinarith
      exact hpareto y hy (fun i ↦ by fin_cases i <;> simp [jahnObj, y, hpos.le])
        1 (by simp [jahnObj, y, hpos])
    have hnorm1 : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      refine le_antisymm hx_le ?_
      by_contra hlt
      push Not at hlt
      set s : ℝ := Real.sqrt (1 - (x 1) ^ 2)
      have h1sub : (x 0) ^ 2 < 1 - (x 1) ^ 2 := by linarith
      have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (x 0)])
      have hneg_s_lt : -s < x 0 := by
        have hsq : (-x 0) ^ 2 < s ^ 2 := by
          rw [neg_sq, Real.sq_sqrt (by nlinarith [sq_nonneg (x 0)])]; exact h1sub
        nlinarith
      let y : EuclideanSpace ℝ (Fin 2) := mkE2 (-s) (x 1)
      have hy : y ∈ jahnSet := by
        change (y 0) ^ 2 + (y 1) ^ 2 ≤ 1
        rw [mkE2_zero, mkE2_one, neg_sq, Real.sq_sqrt (by nlinarith [sq_nonneg (x 0)])]
        linarith
      exact hpareto y hy
        (fun i ↦ by fin_cases i <;> simp [jahnObj, y, hneg_s_lt.le])
        0 (by simp [jahnObj, y, hneg_s_lt])
    exact ⟨hnorm1, hx0_le, hx1_le⟩
  · rintro ⟨h1, hx0, hx1⟩
    refine ⟨by change (x 0) ^ 2 + (x 1) ^ 2 ≤ 1; linarith, fun y hy hle r hr ↦ ?_⟩
    have hy_le : (y 0) ^ 2 + (y 1) ^ 2 ≤ 1 := hy
    have h0 : y 0 ≤ x 0 := hle 0
    have h1' : y 1 ≤ x 1 := hle 1
    have hy0_eq : y 0 = x 0 := by nlinarith
    have hy1_eq : y 1 = x 1 := by nlinarith
    fin_cases r
    · change y 0 < x 0 at hr; linarith
    · change y 1 < x 1 at hr; linarith

/-- Separation witness on Example 4.2 (Section 1, line 105 / Ehrgott Example 2.48): `(-1, 0)` is
a Pareto minimizer of the Jahn problem that is NOT a Geoffrion proper minimizer. -/
theorem jahn_negOne_zero_isEfficient_not_geoffrion :
    Multiobjective.IsEfficient jahnSet (fun z i ↦ jahnObj i z) (mkE2 (-1) 0) ∧
      ¬ Multiobjective.IsGeoffrionProperlyEfficient jahnSet (fun z i ↦ jahnObj i z)
        (mkE2 (-1) 0) := by
  refine ⟨isEfficient_jahn_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨_, M, hM, hbound⟩
  let k : ℝ := 1 / (M + 1)
  have hk : 0 < k := by positivity
  have hden : 0 < 1 + k ^ 2 := by positivity
  let y : EuclideanSpace ℝ (Fin 2) := mkE2 (-(1 - k ^ 2) / (1 + k ^ 2)) (-2 * k / (1 + k ^ 2))
  have hy_mem : y ∈ jahnSet := by
    change (y 0) ^ 2 + (y 1) ^ 2 ≤ 1
    rw [mkE2_zero, mkE2_one]
    have h1 : (-(1 - k ^ 2) / (1 + k ^ 2)) ^ 2 + (-2 * k / (1 + k ^ 2)) ^ 2 = 1 := by
      field_simp [hden.ne']; ring
    linarith
  have hy1_lt : jahnObj 1 y < jahnObj 1 (mkE2 (-1) 0) := by
    simp only [jahnObj, y, mkE2_one]
    exact div_neg_of_neg_of_pos (by linarith) hden
  obtain ⟨j, hj_lt, hratio⟩ := hbound y hy_mem 1 hy1_lt
  fin_cases j
  · have hratio' : (mkE2 (-1) 0) 1 - y 1 ≤ M * (y 0 - (mkE2 (-1) 0) 0) := hratio
    simp only [y, mkE2_zero, mkE2_one] at hratio'
    have hdiff0 : -(1 - k ^ 2) / (1 + k ^ 2) - -1 = 2 * k ^ 2 / (1 + k ^ 2) := by
      field_simp [hden.ne']; ring
    have hdiff1 : 0 - -2 * k / (1 + k ^ 2) = 2 * k / (1 + k ^ 2) := by
      field_simp [hden.ne']; ring
    rw [hdiff0, hdiff1, ← mul_div_assoc M, div_le_div_iff_of_pos_right hden] at hratio'
    have hle : 1 ≤ M * k := by nlinarith
    have hMk : M * k = M / (M + 1) := by dsimp [k]; ring
    rw [hMk, le_div_iff₀ (by linarith : 0 < M + 1)] at hle
    linarith
  · change jahnObj 1 (mkE2 (-1) 0) < jahnObj 1 y at hj_lt
    linarith

end Jahn

/-! ### Example 4.3: Binh Problem -/

section Binh

/-- Objectives of Example 4.3 (Binh problem): `f_1(x_1, x_2) = 4 x_1^2 + 4 x_2^2`,
`f_2(x_1, x_2) = (x_1 - 5)^2 + (x_2 - 5)^2`. -/
def binhObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 else (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2

/-- Definitional unfolding of `binhObj`. -/
theorem binhObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    binhObj i x =
      if i = 0 then 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 else (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2 := rfl

@[simp]
private lemma binhObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    binhObj 0 x = 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 := rfl

@[simp]
private lemma binhObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    binhObj 1 x = (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2 := rfl

/-- Feasible set of Example 4.3 (Binh problem): `[-5, 10]^2 ⊆ ℝ²`. -/
def binhSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -5 ≤ x 0 ∧ x 0 ≤ 10 ∧ -5 ≤ x 1 ∧ x 1 ≤ 10}

/-- Definitional unfolding of `binhSet`. -/
theorem binhSet_def :
    binhSet = {x : EuclideanSpace ℝ (Fin 2) | -5 ≤ x 0 ∧ x 0 ≤ 10 ∧ -5 ≤ x 1 ∧ x 1 ≤ 10} := rfl

/-- `binhSet` is compact. -/
theorem isCompact_binhSet : IsCompact binhSet := isCompact_boxE2 (-5) 10

/-- `binhSet` is convex. -/
theorem convex_binhSet : Convex ℝ binhSet := convex_boxE2 (-5) 10

/-- Both objectives of the Binh problem are convex on `ℝ²`. -/
theorem convexOn_binhObj (i : Fin 2) : ConvexOn ℝ Set.univ (binhObj i) := by
  fin_cases i
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change 4 * ((a • x + b • y) 0) ^ 2 + 4 * ((a • x + b • y) 1) ^ 2 ≤
      a * (4 * (x 0) ^ 2 + 4 * (x 1) ^ 2) + b * (4 * (y 0) ^ 2 + 4 * (y 1) ^ 2)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hdiff : a * (4 * (x 0) ^ 2 + 4 * (x 1) ^ 2) + b * (4 * (y 0) ^ 2 + 4 * (y 1) ^ 2) -
        (4 * (a * x 0 + b * y 0) ^ 2 + 4 * (a * x 1 + b * y 1) ^ 2) =
        4 * a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by subst hb'; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change ((a • x + b • y) 0 - 5) ^ 2 + ((a • x + b • y) 1 - 5) ^ 2 ≤
      a * ((x 0 - 5) ^ 2 + (x 1 - 5) ^ 2) + b * ((y 0 - 5) ^ 2 + (y 1 - 5) ^ 2)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hdiff : a * ((x 0 - 5) ^ 2 + (x 1 - 5) ^ 2) + b * ((y 0 - 5) ^ 2 + (y 1 - 5) ^ 2) -
        ((a * x 0 + b * y 0 - 5) ^ 2 + (a * x 1 + b * y 1 - 5) ^ 2) =
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by subst hb'; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- Exact Pareto set of Example 4.3 (Binh problem): `x` is a Pareto minimizer if and only if
`x_0 = x_1` and `x_0 ∈ [0, 5]`. -/
theorem isEfficient_binh_iff {x : EuclideanSpace ℝ (Fin 2)} :
    Multiobjective.IsEfficient binhSet (fun z i ↦ binhObj i z) x ↔
      x 0 = x 1 ∧ x 0 ∈ Set.Icc (0 : ℝ) 5 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨⟨hx0l, hx0u, hx1l, hx1u⟩, hpareto⟩
    have heq : x 0 = x 1 := by
      by_contra hne
      let m : ℝ := (x 0 + x 1) / 2
      let y : EuclideanSpace ℝ (Fin 2) := mkE2 m m
      have hy : y ∈ binhSet := by
        refine ⟨by dsimp [y, m]; linarith, by dsimp [y, m]; linarith,
          by dsimp [y, m]; linarith, by dsimp [y, m]; linarith⟩
      have hsq_pos : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      have h0_lt : binhObj 0 y < binhObj 0 x := by
        simp only [binhObj_zero, y, mkE2_zero, mkE2_one, m]
        nlinarith
      have h1_lt : binhObj 1 y < binhObj 1 x := by
        simp only [binhObj_one, y, mkE2_zero, mkE2_one, m]
        nlinarith
      exact hpareto y hy (fun i ↦ by fin_cases i <;> [exact h0_lt.le; exact h1_lt.le]) 0 h0_lt
    refine ⟨heq, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      refine hpareto (mkE2 0 0) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
        (fun i ↦ ?_) 0 ?_
      · fin_cases i
        · change 4 * (0 : ℝ) ^ 2 + 4 * 0 ^ 2 ≤ 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2; nlinarith
        · change (0 - 5 : ℝ) ^ 2 + (0 - 5) ^ 2 ≤ (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2; nlinarith
      · change 4 * (0 : ℝ) ^ 2 + 4 * 0 ^ 2 < 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2; nlinarith
    · by_contra hgt
      push Not at hgt
      refine hpareto (mkE2 5 5) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
        (fun i ↦ ?_) 1 ?_
      · fin_cases i
        · change 4 * (5 : ℝ) ^ 2 + 4 * 5 ^ 2 ≤ 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2; nlinarith
        · change (5 - 5 : ℝ) ^ 2 + (5 - 5) ^ 2 ≤ (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2; nlinarith
      · change (5 - 5 : ℝ) ^ 2 + (5 - 5) ^ 2 < (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2; nlinarith
  · rintro ⟨heq, hx0, hx5⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun y _ hle r hr ↦ ?_⟩
    have h0 : 4 * (y 0) ^ 2 + 4 * (y 1) ^ 2 ≤ 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 := hle 0
    have h1 : (y 0 - 5) ^ 2 + (y 1 - 5) ^ 2 ≤ (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2 := hle 1
    set t : ℝ := x 0
    have h0' : (y 0) ^ 2 + (y 1) ^ 2 ≤ t ^ 2 + t ^ 2 := by rw [← heq] at h0; dsimp [t]; linarith
    have h1' : (y 0 - 5) ^ 2 + (y 1 - 5) ^ 2 ≤ (t - 5) ^ 2 + (t - 5) ^ 2 := by
      rw [← heq] at h1; exact h1
    have h5sub : 0 ≤ 5 - t := by linarith
    have hm0 := mul_le_mul_of_nonneg_left h0' h5sub
    have hm1 := mul_le_mul_of_nonneg_left h1' hx0
    have hadd := add_le_add hm0 hm1
    have hsum : 5 * ((y 0 - t) ^ 2 + (y 1 - t) ^ 2) =
        ((5 - t) * ((y 0) ^ 2 + (y 1) ^ 2) + t * ((y 0 - 5) ^ 2 + (y 1 - 5) ^ 2)) -
        ((5 - t) * (t ^ 2 + t ^ 2) + t * ((t - 5) ^ 2 + (t - 5) ^ 2)) := by ring
    have hsq_nonpos : 5 * ((y 0 - t) ^ 2 + (y 1 - t) ^ 2) ≤ 0 := by
      rw [hsum]; exact sub_nonpos.2 hadd
    have hsq_sum0 : (y 0 - t) ^ 2 + (y 1 - t) ^ 2 = 0 :=
      le_antisymm (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hy0 : y 0 = t := sub_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (by linarith [sq_nonneg (y 1 - t)]) (sq_nonneg _)))
    have hy1 : y 1 = t := sub_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (by linarith [sq_nonneg (y 0 - t)]) (sq_nonneg _)))
    fin_cases r
    · change 4 * (y 0) ^ 2 + 4 * (y 1) ^ 2 < 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 at hr
      rw [hy0, hy1, ← heq] at hr; exact lt_irrefl _ hr
    · change (y 0 - 5) ^ 2 + (y 1 - 5) ^ 2 < (x 0 - 5) ^ 2 + (x 1 - 5) ^ 2 at hr
      rw [hy0, hy1, ← heq] at hr; exact lt_irrefl _ hr

/-- Explicit Algorithm CC1 step witness for Example 4.3: starting from `x₀ = (10, 10)`, `y = (1, 1)`
solves `P(f, X, (10, 10))` and is Pareto efficient. -/
theorem binh_cc1_step_witness :
    mkE2 1 1 ∈ ccSolSet binhObj binhSet (mkE2 10 10) ∧
      Multiobjective.IsEfficient binhSet (fun z i ↦ binhObj i z) (mkE2 1 1) := by
  refine ⟨⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun i ↦ ?_⟩,
    fun y _ ↦ ?_⟩, isEfficient_binh_iff.2 ⟨rfl, by norm_num, by norm_num⟩⟩
  · fin_cases i
    · change 4 * (1 : ℝ) ^ 2 + 4 * 1 ^ 2 ≤ 4 * 10 ^ 2 + 4 * 10 ^ 2; norm_num
    · change (1 - 5 : ℝ) ^ 2 + (1 - 5) ^ 2 ≤ (10 - 5) ^ 2 + (10 - 5) ^ 2; norm_num
  · change ccObj binhObj (mkE2 1 1) ≤ ccObj binhObj y
    simp only [ccObj_apply, Fin.sum_univ_two, binhObj_zero, binhObj_one, mkE2_zero, mkE2_one]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1)]

end Binh

/-! ### Example 4.4: Nonsmooth Bi-Objective Problem -/

section NonsmoothExample

/-- Objectives of Example 4.4 (nonsmooth problem): `f_1(x_1, x_2) = max(x_1, x_2)`,
`f_2(x_1, x_2) = |x_1| + |x_2|`. -/
def nonsmoothObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then max (x 0) (x 1) else |x 0| + |x 1|

/-- Definitional unfolding of `nonsmoothObj`. -/
theorem nonsmoothObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    nonsmoothObj i x = if i = 0 then max (x 0) (x 1) else |x 0| + |x 1| := rfl

@[simp]
private lemma nonsmoothObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonsmoothObj 0 x = max (x 0) (x 1) := rfl

@[simp]
private lemma nonsmoothObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonsmoothObj 1 x = |x 0| + |x 1| := rfl

/-- Feasible set of Example 4.4: `[-2, 2]^2 ⊆ ℝ²`. -/
def nonsmoothBoxSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -2 ≤ x 0 ∧ x 0 ≤ 2 ∧ -2 ≤ x 1 ∧ x 1 ≤ 2}

/-- Definitional unfolding of `nonsmoothBoxSet`. -/
theorem nonsmoothBoxSet_def :
    nonsmoothBoxSet = {x : EuclideanSpace ℝ (Fin 2) | -2 ≤ x 0 ∧ x 0 ≤ 2 ∧ -2 ≤ x 1 ∧ x 1 ≤ 2} :=
  rfl

/-- `nonsmoothBoxSet` is compact. -/
theorem isCompact_nonsmoothBoxSet : IsCompact nonsmoothBoxSet := isCompact_boxE2 (-2) 2

/-- `nonsmoothBoxSet` is convex. -/
theorem convex_nonsmoothBoxSet : Convex ℝ nonsmoothBoxSet := convex_boxE2 (-2) 2

/-- Both objectives of Example 4.4 are convex on `ℝ²`. -/
theorem convexOn_nonsmoothObj (i : Fin 2) : ConvexOn ℝ Set.univ (nonsmoothObj i) := by
  fin_cases i
  · refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    change max ((a • x + b • y) 0) ((a • x + b • y) 1) ≤
      a * max (x 0) (x 1) + b * max (y 0) (y 1)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  · refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    change |(a • x + b • y) 0| + |(a • x + b • y) 1| ≤
      a * (|x 0| + |x 1|) + b * (|y 0| + |y 1|)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| := by
      calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
      calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith

/-- Exact Pareto set of Example 4.4 (nonsmooth problem): `x` is a Pareto minimizer if and only if
`x_0 = x_1` and `x_0 ∈ [-2, 0]`. -/
theorem isEfficient_nonsmooth_iff {x : EuclideanSpace ℝ (Fin 2)} :
    Multiobjective.IsEfficient nonsmoothBoxSet (fun z i ↦ nonsmoothObj i z) x ↔
      x 0 = x 1 ∧ x 0 ∈ Set.Icc (-2 : ℝ) 0 := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨⟨hx0l, hx0u, hx1l, hx1u⟩, hpareto⟩
    have hx0_le : x 0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let y : EuclideanSpace ℝ (Fin 2) := mkE2 0 (x 1)
      have hy : y ∈ nonsmoothBoxSet := ⟨by norm_num [y], by norm_num [y],
        by simpa [y] using hx1l, by simpa [y] using hx1u⟩
      have h0 : nonsmoothObj 0 y ≤ nonsmoothObj 0 x := by
        simp only [nonsmoothObj_zero, y, mkE2_zero, mkE2_one]
        exact max_le_max hpos.le le_rfl
      have h1 : nonsmoothObj 1 y < nonsmoothObj 1 x := by
        simp only [nonsmoothObj_one, y, mkE2_zero, mkE2_one, abs_zero, zero_add]
        have : 0 < |x 0| := abs_pos.2 hpos.ne'
        linarith
      exact hpareto y hy (fun i ↦ by fin_cases i <;> [exact h0; exact h1.le]) 1 h1
    have hx1_le : x 1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let y : EuclideanSpace ℝ (Fin 2) := mkE2 (x 0) 0
      have hy : y ∈ nonsmoothBoxSet := ⟨by simpa [y] using hx0l,
        by simpa [y] using hx0u, by norm_num [y], by norm_num [y]⟩
      have h0 : nonsmoothObj 0 y ≤ nonsmoothObj 0 x := by
        simp only [nonsmoothObj_zero, y, mkE2_zero, mkE2_one]
        exact max_le_max le_rfl hpos.le
      have h1 : nonsmoothObj 1 y < nonsmoothObj 1 x := by
        simp only [nonsmoothObj_one, y, mkE2_zero, mkE2_one, abs_zero, add_zero]
        have : 0 < |x 1| := abs_pos.2 hpos.ne'
        linarith
      exact hpareto y hy (fun i ↦ by fin_cases i <;> [exact h0; exact h1.le]) 1 h1
    have heq : x 0 = x 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let y : EuclideanSpace ℝ (Fin 2) := mkE2 (x 1) (x 1)
        have hy : y ∈ nonsmoothBoxSet := ⟨by simpa [y] using hx1l,
          by simpa [y] using hx1u, by simpa [y] using hx1l, by simpa [y] using hx1u⟩
        have h0 : nonsmoothObj 0 y ≤ nonsmoothObj 0 x := by
          simp only [nonsmoothObj_zero, y, mkE2_zero, mkE2_one, max_self, le_max_right]
        have h1 : nonsmoothObj 1 y < nonsmoothObj 1 x := by
          simp only [nonsmoothObj_one, y, mkE2_zero, mkE2_one, abs_of_nonpos hx0_le,
            abs_of_nonpos hx1_le]
          linarith
        exact hpareto y hy (fun i ↦ by fin_cases i <;> [exact h0; exact h1.le]) 1 h1
      · let y : EuclideanSpace ℝ (Fin 2) := mkE2 (x 0) (x 0)
        have hy : y ∈ nonsmoothBoxSet := ⟨by simpa [y] using hx0l,
          by simpa [y] using hx0u, by simpa [y] using hx0l, by simpa [y] using hx0u⟩
        have h0 : nonsmoothObj 0 y ≤ nonsmoothObj 0 x := by
          simp only [nonsmoothObj_zero, y, mkE2_zero, mkE2_one, max_self, le_max_left]
        have h1 : nonsmoothObj 1 y < nonsmoothObj 1 x := by
          simp only [nonsmoothObj_one, y, mkE2_zero, mkE2_one, abs_of_nonpos hx0_le,
            abs_of_nonpos hx1_le]
          linarith
        exact hpareto y hy (fun i ↦ by fin_cases i <;> [exact h0; exact h1.le]) 1 h1
    exact ⟨heq, hx0l, hx0_le⟩
  · rintro ⟨heq, hx0l, hx0u⟩
    refine ⟨⟨hx0l, by linarith, by linarith, by linarith⟩, fun y _ hle r hr ↦ ?_⟩
    have h0 : max (y 0) (y 1) ≤ max (x 0) (x 1) := hle 0
    have h1 : |y 0| + |y 1| ≤ |x 0| + |x 1| := hle 1
    rw [← heq, max_self] at h0
    have hy0_le : y 0 ≤ x 0 := (le_max_left _ _).trans h0
    have hy1_le : y 1 ≤ x 0 := (le_max_right _ _).trans h0
    have hy0_np : y 0 ≤ 0 := hy0_le.trans hx0u
    have hy1_np : y 1 ≤ 0 := hy1_le.trans hx0u
    rw [← heq, abs_of_nonpos hy0_np, abs_of_nonpos hy1_np, abs_of_nonpos hx0u] at h1
    have hy0_eq : y 0 = x 0 := by linarith
    have hy1_eq : y 1 = x 0 := by linarith
    fin_cases r
    · change max (y 0) (y 1) < max (x 0) (x 1) at hr
      rw [hy0_eq, hy1_eq, ← heq] at hr; exact lt_irrefl _ hr
    · change |y 0| + |y 1| < |x 0| + |x 1| at hr
      rw [hy0_eq, hy1_eq, ← heq] at hr; exact lt_irrefl _ hr

/-- Witness of genuine non-smoothness in Example 4.4: `f_1(x_1, x_2) = max(x_1, x_2)` is not
differentiable at `0`. -/
theorem not_differentiableAt_nonsmoothObj_zero :
    ¬ DifferentiableAt ℝ (nonsmoothObj 0) (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro hd
  have h1 : HasLineDerivAt ℝ (nonsmoothObj 0) (fderiv ℝ (nonsmoothObj 0) 0 (mkE2 1 0)) 0
      (mkE2 1 0) := hd.hasFDerivAt.hasLineDerivAt (mkE2 1 0)
  have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
    (convexOn_nonsmoothObj 0) (by simp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Set.univ) h1
  have hr : TauCeti.rightDirDeriv (nonsmoothObj 0) 0 (mkE2 1 0) = 1 := by
    rw [TauCeti.rightDirDeriv_def]
    have hset : ((fun t : ℝ ↦ (nonsmoothObj 0 (0 + t • mkE2 1 0) - nonsmoothObj 0 0) / t) ''
        Ioi (0 : ℝ)) = {1} := by
      ext r
      simp only [zero_add, mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hv : nonsmoothObj 0 (t • mkE2 1 0) = t := by
          simp [nonsmoothObj_zero, PiLp.smul_apply, max_eq_left ht.le]
        have hv0 : nonsmoothObj 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
          simp [nonsmoothObj_zero]
        rw [hv, hv0, sub_zero, div_self ht.ne']
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        simp [nonsmoothObj_zero]
    rw [hset, csInf_singleton]
  have hl : TauCeti.leftDirDeriv (nonsmoothObj 0) 0 (mkE2 1 0) = 0 := by
    rw [TauCeti.leftDirDeriv_def]
    have hset : ((fun t : ℝ ↦ (nonsmoothObj 0 0 - nonsmoothObj 0 (0 - t • mkE2 1 0)) / t) ''
        Ioi (0 : ℝ)) = {0} := by
      ext r
      simp only [zero_sub, mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hv : nonsmoothObj 0 (-(t • mkE2 1 0)) = 0 := by
          simp [nonsmoothObj_zero, PiLp.neg_apply, PiLp.smul_apply,
            max_eq_right (neg_nonpos.2 ht.le)]
        have hv0 : nonsmoothObj 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
          simp [nonsmoothObj_zero]
        rw [hv, hv0, sub_self, zero_div]
      · rintro rfl
        refine ⟨1, zero_lt_one, ?_⟩
        simp [nonsmoothObj_zero]
    rw [hset, csSup_singleton]
  simp only [TauCeti.leftDirDerivOn_univ, TauCeti.rightDirDerivOn_univ, hl, hr] at hdir
  linarith

end NonsmoothExample

end Papers.arxiv_1909_00710
