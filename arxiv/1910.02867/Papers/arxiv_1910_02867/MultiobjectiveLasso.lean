module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Hamada and Shunsuke Ichiki,
   "Characterization of the equality of weak efficiency and efficiency on convex free disposal
   hulls", arXiv:1910.02867 (arXiv math.OC, submitted 2019-10-07, updated 2021-03-05; staged
   TeX main.tex), https://arxiv.org/abs/1910.02867. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Papers.arxiv_1910_02867.Applications
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Objective LASSO with Mild Modification

This module formalizes Section 7 of `main.tex` (`arXiv:1910.02867`, submitted 2019-10-07,
updated 2021-03-05), establishing that all weakly efficient solutions to the modified bi-objective
LASSO problem (Equation (7.2)) coincide with its efficient solutions (Theorem 7.1 and Lemma 7.2):

- **OLS, unmodified, and modified LASSO objectives (Equations (7.1)–(7.2))**: `olsObj`,
  `olsObj_def`, `olsObj_eq_sum`, `olsObj_eq_lassoObjective_zero`, `convexOn_olsObj`,
  `convexOn_vecL1Norm`, `lassoUnmodifiedObj`, `lassoModifiedObj`,
  `lassoModifiedObj_zero_eq_lassoObjective`,
  `isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero`, and `convexOn_lassoModifiedObj`.
- **Failure of equality for unmodified LASSO at `X = 0` and non-regularity of `lassoModifiedObj`**:
  `weakParetoSet_lassoUnmodifiedObj_zero`, `paretoSet_lassoUnmodifiedObj_zero`,
  `weakParetoSet_ne_paretoSet_lassoUnmodifiedObj_zero`,
  `not_differentiableAt_zero_lassoModifiedObj`,
  `not_differentiableAt_zero_lassoModifiedObj_zero`,
  `not_differentiableAt_zero_lassoModifiedObj_one`, and
  `not_isStronglyConvexMap_lassoModifiedObj`.
- **Residual and $\ell_1$-norm invariance (Lemma 7.2) and main theorem (Theorem 7.1)**:
  `paretoSet_subproblemObj_lassoModifiedObj_one`,
  `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero`,
  `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_isLassoMinimizer`, and
  `weakParetoSet_eq_paretoSet_lassoModifiedObj`.

## Main declarations

- `Papers.arxiv_1910_02867.olsObj`, `Papers.arxiv_1910_02867.lassoUnmodifiedObj`,
  `Papers.arxiv_1910_02867.lassoModifiedObj`.
- `Papers.arxiv_1910_02867.isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero`,
  `Papers.arxiv_1910_02867.weakParetoSet_ne_paretoSet_lassoUnmodifiedObj_zero`.
- `Papers.arxiv_1910_02867.not_differentiableAt_zero_lassoModifiedObj`,
  `Papers.arxiv_1910_02867.not_isStronglyConvexMap_lassoModifiedObj`.
- `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero`
  and `weakParetoSet_eq_paretoSet_lassoModifiedObj` (in `Papers.arxiv_1910_02867`).

## Source correspondence

Anchored to `main.tex` (`arXiv:1910.02867`, submitted 2019-10-07, updated 2021-03-05),
Section 7:

- Equation (7.1) and unmodified LASSO (`f₁, f₂`): `olsObj`, `lassoUnmodifiedObj`,
  `olsObj_eq_lassoObjective_zero`.
- Counterexample at `X = 0`: `weakParetoSet_lassoUnmodifiedObj_zero`,
  `paretoSet_lassoUnmodifiedObj_zero`, `weakParetoSet_ne_paretoSet_lassoUnmodifiedObj_zero`.
- Modified multi-objective LASSO (Equation (7.2)): `lassoModifiedObj`,
  `lassoModifiedObj_zero_eq_lassoObjective`,
  `isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero`, `convexOn_lassoModifiedObj`,
  `not_differentiableAt_zero_lassoModifiedObj`, `not_isStronglyConvexMap_lassoModifiedObj`.
- Lemma 7.2:
  `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero`,
  `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_isLassoMinimizer`.
- Theorem 7.1: `weakParetoSet_eq_paretoSet_lassoModifiedObj`.
-/

public section

namespace Papers.arxiv_1910_02867

open Multiobjective PaperLib
open scoped Topology

/-! ### OLS, unmodified LASSO, and modified LASSO objective mappings -/

section ObjectivesAndConvexity

/-- Ordinary least-squares objective `θ ↦ (1 / (2 * m)) * ‖X θ - y‖₂ ^ 2` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def olsObj {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * (m : ℝ))) * ‖WithLp.toLp 2 (X.mulVec θ - y)‖ ^ 2

/-- Definitional equality for `olsObj`. -/
theorem olsObj_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    olsObj X y θ = (1 / (2 * (m : ℝ))) * ‖WithLp.toLp 2 (X.mulVec θ - y)‖ ^ 2 := rfl

/-- Coordinate sum representation of `olsObj`. -/
theorem olsObj_eq_sum {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    olsObj X y θ = (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (X.mulVec θ j - y j) ^ 2 := by
  rw [olsObj_def, EuclideanSpace.real_norm_sq_eq]
  simp only [Pi.sub_apply]

/-- Bridge identifying `olsObj X y θ` with `Matrix.lassoObjective` at penalty `0`. -/
theorem olsObj_eq_lassoObjective_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    olsObj X y θ = X.lassoObjective y 0 ⇑θ := by
  rw [olsObj_eq_sum, Matrix.lassoObjective_zero_lam, Fintype.card_fin]
  refine congrArg ((1 / (2 * (m : ℝ))) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- `olsObj X y θ` is nonnegative everywhere. -/
theorem olsObj_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ olsObj X y θ := by
  rw [olsObj_def]
  positivity

/-- Evaluation of `olsObj` at the zero design matrix `X = 0`. -/
@[simp, grind =]
theorem olsObj_zero_matrix {m n : ℕ} (y : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    olsObj (0 : Matrix (Fin m) (Fin n) ℝ) y θ = (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (y j) ^ 2 := by
  rw [olsObj_eq_sum]
  simp only [_root_.Matrix.zero_mulVec, Pi.zero_apply, zero_sub, even_two.neg_pow]

/-- `olsObj X y` is convex on `Set.univ` for every design matrix `X` and response vector `y`. -/
theorem convexOn_olsObj {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (olsObj X y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [olsObj_eq_sum, smul_eq_mul]
  have hfac : a * ((1 / (2 * (m : ℝ))) * ∑ j : Fin m, (X.mulVec ⇑θ₁ j - y j) ^ 2) +
        b * ((1 / (2 * (m : ℝ))) * ∑ j : Fin m, (X.mulVec ⇑θ₂ j - y j) ^ 2) =
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m,
        (a * (X.mulVec ⇑θ₁ j - y j) ^ 2 + b * (X.mulVec ⇑θ₂ j - y j) ^ 2) := by
    rw [← mul_assoc a, mul_comm a (1 / (2 * (m : ℝ))), mul_assoc,
      ← mul_assoc b, mul_comm b (1 / (2 * (m : ℝ))), mul_assoc, ← mul_add,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hfac]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  let u : ℝ := X.mulVec ⇑θ₁ j - y j
  let v : ℝ := X.mulVec ⇑θ₂ j - y j
  have hlin : X.mulVec (⇑(a • θ₁ + b • θ₂)) j - y j = a * u + b * v := by
    change X.mulVec (a • ⇑θ₁ + b • ⇑θ₂) j - y j = _
    rw [_root_.Matrix.mulVec_add, _root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc a * X.mulVec ⇑θ₁ j + b * X.mulVec ⇑θ₂ j - y j
      _ = a * X.mulVec ⇑θ₁ j + b * X.mulVec ⇑θ₂ j - (a + b) * y j := by rw [hab, one_mul]
      _ = a * u + b * v := by dsimp [u, v]; ring
  rw [hlin]
  have hsq : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hquad : (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 = (a + b) * (a * u ^ 2 + b * v ^ 2) := by
    ring
  rw [hab, one_mul] at hquad
  linarith

/-- The $\ell_1$-norm `θ ↦ Matrix.vecL1Norm ⇑θ` is convex on `Set.univ` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_vecL1Norm (n : ℕ) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin n) ↦ Matrix.vecL1Norm ⇑θ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb _ ↦ ?_⟩
  simp only [Matrix.vecL1Norm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(a • θ₁ + b • θ₂) i|
    _ = |a * θ₁ i + b * θ₂ i| := by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    _ ≤ |a * θ₁ i| + |b * θ₂ i| := abs_add_le _ _
    _ = a * |θ₁ i| + b * |θ₂ i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Unmodified bi-objective LASSO mapping `θ ↦ (olsObj X y θ, Matrix.vecL1Norm ⇑θ)`. -/
@[expose] noncomputable def lassoUnmodifiedObj {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![olsObj X y θ, Matrix.vecL1Norm ⇑θ]

/-- Definitional equality for `lassoUnmodifiedObj`. -/
theorem lassoUnmodifiedObj_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    lassoUnmodifiedObj X y θ = ![olsObj X y θ, Matrix.vecL1Norm ⇑θ] := rfl

/-- First coordinate of `lassoUnmodifiedObj`. -/
@[simp, grind =]
theorem lassoUnmodifiedObj_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    lassoUnmodifiedObj X y θ 0 = olsObj X y θ := rfl

/-- Second coordinate of `lassoUnmodifiedObj`. -/
@[simp, grind =]
theorem lassoUnmodifiedObj_one {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    lassoUnmodifiedObj X y θ 1 = Matrix.vecL1Norm ⇑θ := rfl

/-- Modified bi-objective LASSO mapping with perturbation `ε`:
`θ ↦ (olsObj X y θ + ε * ‖θ‖₁, ‖θ‖₁ + ε * ‖θ‖₁)`. -/
@[expose] noncomputable def lassoModifiedObj {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : Fin 2 → ℝ :=
  ![olsObj X y θ + ε * Matrix.vecL1Norm ⇑θ, Matrix.vecL1Norm ⇑θ + ε * Matrix.vecL1Norm ⇑θ]

/-- Definitional equality for `lassoModifiedObj`. -/
theorem lassoModifiedObj_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    lassoModifiedObj X y ε θ =
      ![olsObj X y θ + ε * Matrix.vecL1Norm ⇑θ, Matrix.vecL1Norm ⇑θ + ε * Matrix.vecL1Norm ⇑θ] :=
  rfl

/-- First coordinate of `lassoModifiedObj`. -/
@[simp, grind =]
theorem lassoModifiedObj_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    lassoModifiedObj X y ε θ 0 = olsObj X y θ + ε * Matrix.vecL1Norm ⇑θ := rfl

/-- Second coordinate of `lassoModifiedObj`. -/
@[simp, grind =]
theorem lassoModifiedObj_one {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    lassoModifiedObj X y ε θ 1 = Matrix.vecL1Norm ⇑θ + ε * Matrix.vecL1Norm ⇑θ := rfl

/-- Bridge identifying the first coordinate `lassoModifiedObj X y ε θ 0` with
`Matrix.lassoObjective` at penalty `ε`. -/
theorem lassoModifiedObj_zero_eq_lassoObjective {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    lassoModifiedObj X y ε θ 0 = X.lassoObjective y ε ⇑θ := by
  rw [lassoModifiedObj_zero, olsObj_eq_sum, Matrix.lassoObjective_def, Fintype.card_fin]
  refine congrArg (· + ε * Matrix.vecL1Norm ⇑θ) ?_
  refine congrArg ((1 / (2 * (m : ℝ))) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- Characterization of `Matrix.IsLassoMinimizer X y ε ⇑θ` as membership in the first-objective
subproblem Pareto set `paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {0})`. -/
theorem isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    X.IsLassoMinimizer y ε ⇑θ ↔
      θ ∈ paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {0}) := by
  rw [Matrix.isLassoMinimizer_iff, mem_paretoSet_subproblemObj_iff]
  simp only [Set.mem_univ, true_and, Finset.mem_singleton, forall_eq, exists_eq_left]
  constructor
  · intro h θ' _ ⟨hle, hlt⟩
    have hle' := h ⇑θ'
    rw [← lassoModifiedObj_zero_eq_lassoObjective,
      ← lassoModifiedObj_zero_eq_lassoObjective] at hle'
    linarith
  · intro h θ'
    have hnot := h (WithLp.toLp 2 θ' : EuclideanSpace ℝ (Fin n)) trivial
    have hle : lassoModifiedObj X y ε θ 0 ≤ lassoModifiedObj X y ε (WithLp.toLp 2 θ') 0 := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨hlt.le, hlt⟩
    rwa [lassoModifiedObj_zero_eq_lassoObjective, lassoModifiedObj_zero_eq_lassoObjective] at hle

/-- Every coordinate of `lassoModifiedObj X y ε` is convex on `Set.univ` when `0 ≤ ε`. -/
theorem convexOn_lassoModifiedObj {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (i : Fin 2) :
    ConvexOn ℝ Set.univ (fun θ ↦ lassoModifiedObj X y ε θ i) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_olsObj X y).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ha hb hab
  have h2 := (convexOn_vecL1Norm n).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ha hb hab
  dsimp only at h2
  simp only [smul_eq_mul] at h1 h2
  have h3 : ε * Matrix.vecL1Norm ⇑(a • θ₁ + b • θ₂) ≤
      ε * (a * Matrix.vecL1Norm ⇑θ₁ + b * Matrix.vecL1Norm ⇑θ₂) :=
    mul_le_mul_of_nonneg_left h2 hε
  fin_cases i
  · simp only [Fin.zero_eta, lassoModifiedObj_zero, smul_eq_mul]
    linarith
  · simp only [Fin.mk_one, lassoModifiedObj_one, smul_eq_mul]
    linarith

end ObjectivesAndConvexity

/-! ### Unmodified LASSO counterexample and non-regularity of `lassoModifiedObj` -/

section CounterexampleAndRegularity

/-- When `X = 0`, every parameter vector is weakly efficient for `lassoUnmodifiedObj 0 y`. -/
theorem weakParetoSet_lassoUnmodifiedObj_zero {m n : ℕ} (y : Fin m → ℝ) :
    weakParetoSet Set.univ (lassoUnmodifiedObj (0 : Matrix (Fin m) (Fin n) ℝ) y) = Set.univ := by
  ext θ
  simp only [mem_weakParetoSet_iff, isWeaklyEfficient_univ_iff, Set.mem_univ, iff_true]
  intro θ' hdom
  have h0 := hdom 0
  simp only [lassoUnmodifiedObj_zero, olsObj_zero_matrix, lt_self_iff_false] at h0

/-- When `X = 0`, the efficient set of `lassoUnmodifiedObj 0 y` is `{0}`. -/
theorem paretoSet_lassoUnmodifiedObj_zero {m n : ℕ} (y : Fin m → ℝ) :
    paretoSet Set.univ (lassoUnmodifiedObj (0 : Matrix (Fin m) (Fin n) ℝ) y) = {0} := by
  ext θ
  rw [mem_paretoSet_iff, isEfficient_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hnd
    by_contra hne
    refine hnd 0 ?_
    refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, lassoUnmodifiedObj_zero, olsObj_zero_matrix, le_rfl]
      · simp only [Fin.mk_one, lassoUnmodifiedObj_one, WithLp.ofLp_zero, Matrix.vecL1Norm_zero]
        exact Matrix.vecL1Norm_nonneg _
    · simp only [lassoUnmodifiedObj_one, WithLp.ofLp_zero, Matrix.vecL1Norm_zero]
      refine lt_of_le_of_ne (Matrix.vecL1Norm_nonneg _) fun h0 ↦ hne ?_
      have hcoe : (⇑θ : Fin n → ℝ) = 0 := Matrix.vecL1Norm_eq_zero_iff.mp h0.symm
      ext i
      exact congrFun hcoe i
  · rintro rfl θ' hlt
    have h1 := hlt.le 1
    simp only [lassoUnmodifiedObj_one, WithLp.ofLp_zero, Matrix.vecL1Norm_zero] at h1
    have h0 : Matrix.vecL1Norm ⇑θ' = 0 := le_antisymm h1 (Matrix.vecL1Norm_nonneg _)
    have hcoe : (⇑θ' : Fin n → ℝ) = 0 := Matrix.vecL1Norm_eq_zero_iff.mp h0
    have hθ'0 : θ' = 0 := by ext i; exact congrFun hcoe i
    subst hθ'0
    exact lt_irrefl _ hlt

/-- When `X = 0` and `[NeZero n]`, weak efficiency and efficiency disagree for
`lassoUnmodifiedObj 0 y`. -/
theorem weakParetoSet_ne_paretoSet_lassoUnmodifiedObj_zero {m n : ℕ} [NeZero n] (y : Fin m → ℝ) :
    weakParetoSet Set.univ (lassoUnmodifiedObj (0 : Matrix (Fin m) (Fin n) ℝ) y) ≠
      paretoSet Set.univ (lassoUnmodifiedObj (0 : Matrix (Fin m) (Fin n) ℝ) y) := by
  rw [weakParetoSet_lassoUnmodifiedObj_zero, paretoSet_lassoUnmodifiedObj_zero]
  intro heq
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (0 : Fin n) (1 : ℝ)
  have hmem : e₀ ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))) := heq ▸ Set.mem_univ e₀
  rw [Set.mem_singleton_iff] at hmem
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) hmem
  simp only [e₀, PiLp.single_eq_same, PiLp.zero_apply, one_ne_zero] at hcoord

private lemma not_differentiableAt_zero_add_mul_abs {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    {c : ℝ} (hc : c ≠ 0) : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ g t + c * |t|) 0 := by
  intro hdiff
  have hsub : DifferentiableAt ℝ (fun t : ℝ ↦ (g t + c * |t|) - g t) 0 := hdiff.sub hg
  have habs : DifferentiableAt ℝ (fun t : ℝ ↦ c * |t|) 0 := by
    simpa only [add_sub_cancel_left] using hsub
  have hd : HasDerivAt (fun t : ℝ ↦ c * |t|) (deriv (fun t : ℝ ↦ c * |t|) 0) 0 :=
    habs.hasDerivAt
  let d : ℝ := deriv (fun t : ℝ ↦ c * |t|) 0
  have hright : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (c * |t| - c * |(0 : ℝ)|)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [smul_eq_mul, zero_add] using hd.tendsto_slope_zero_right
  have hleft : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (c * |t| - c * |(0 : ℝ)|)) (𝓝[<] 0) (𝓝 d) := by
    simpa only [smul_eq_mul, zero_add] using hd.tendsto_slope_zero_left
  have hr_eq : Filter.Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 d) := by
    refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [abs_zero, mul_zero, sub_zero, abs_of_pos ht_pos]
    field_simp [ht_pos.ne']
  have hl_eq : Filter.Tendsto (fun _ : ℝ ↦ -c) (𝓝[<] 0) (𝓝 d) := by
    refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_neg : t < 0 := ht
    rw [abs_zero, mul_zero, sub_zero, abs_of_neg ht_neg]
    field_simp [ht_neg.ne]
  have hd_pos : d = c := tendsto_nhds_unique hr_eq tendsto_const_nhds
  have hd_neg : d = -c := tendsto_nhds_unique hl_eq tendsto_const_nhds
  apply hc
  linarith

private lemma single_zero_vecL1Norm {n : ℕ} [NeZero n] (t : ℝ) :
    Matrix.vecL1Norm ⇑(t • (PiLp.single 2 (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) =
      |t| := by
  rw [Matrix.vecL1Norm_def]
  have h0 : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have hhead :
      |(t • (PiLp.single 2 (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) 0| = |t| := by
    simp [PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same]
  have htail : ∑ i ∈ Finset.univ.erase (0 : Fin n),
      |(t • (PiLp.single 2 (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) i| = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [PiLp.smul_apply, hne]
  linarith

private lemma differentiableAt_zero_olsObj_ray {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ olsObj X y (t • v)) 0 := by
  have hcoord : ∀ j : Fin m, DifferentiableAt ℝ
      (fun t : ℝ ↦ (t * X.mulVec ⇑v j - y j) ^ 2) 0 := fun j ↦
    (((differentiableAt_id.mul (differentiableAt_const _)).sub
      (differentiableAt_const _)).pow 2)
  have hsum : DifferentiableAt ℝ
      (fun t : ℝ ↦ (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (t * X.mulVec ⇑v j - y j) ^ 2) 0 :=
    (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun j _ ↦ hcoord j)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp_rw [olsObj_eq_sum]
  refine congrArg ((1 / (2 * (m : ℝ))) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hmv : X.mulVec ⇑(t • v) j = t * X.mulVec ⇑v j := by
    change X.mulVec (t • ⇑v) j = _
    rw [_root_.Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hmv]

/-- For `[NeZero n]` and `ε ≠ 0`, the first coordinate of `lassoModifiedObj X y ε` is not
differentiable at `0`. -/
theorem not_differentiableAt_zero_lassoModifiedObj_zero {m n : ℕ} [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ¬ DifferentiableAt ℝ (fun θ ↦ lassoModifiedObj X y ε θ 0) 0 := by
  intro hdiff
  let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (0 : Fin n) (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ lassoModifiedObj X y ε θ 0
  have hray_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t • v) 0 :=
    differentiableAt_id.smul_const v
  have hdiff' : DifferentiableAt ℝ φ ((0 : ℝ) • v) := by simpa only [zero_smul] using hdiff
  have hcomp : DifferentiableAt ℝ (φ ∘ fun t : ℝ ↦ t • v) 0 := hdiff'.comp (0 : ℝ) hray_diff
  have heq : (φ ∘ fun t : ℝ ↦ t • v) = fun t : ℝ ↦ olsObj X y (t • v) + ε * |t| := by
    ext t
    simp only [Function.comp_apply, φ, v, lassoModifiedObj_zero, single_zero_vecL1Norm]
  rw [heq] at hcomp
  exact not_differentiableAt_zero_add_mul_abs (differentiableAt_zero_olsObj_ray X y v) hε hcomp

/-- For `[NeZero n]` and `ε ≠ -1`, the second coordinate of `lassoModifiedObj X y ε` is not
differentiable at `0`. -/
theorem not_differentiableAt_zero_lassoModifiedObj_one {m n : ℕ} [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) {ε : ℝ} (hε : ε ≠ -1) :
    ¬ DifferentiableAt ℝ (fun θ ↦ lassoModifiedObj X y ε θ 1) 0 := by
  intro hdiff
  let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (0 : Fin n) (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ lassoModifiedObj X y ε θ 1
  have hray_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t • v) 0 :=
    differentiableAt_id.smul_const v
  have hdiff' : DifferentiableAt ℝ φ ((0 : ℝ) • v) := by simpa only [zero_smul] using hdiff
  have hcomp : DifferentiableAt ℝ (φ ∘ fun t : ℝ ↦ t • v) 0 := hdiff'.comp (0 : ℝ) hray_diff
  have heq : (φ ∘ fun t : ℝ ↦ t • v) = fun t : ℝ ↦ (0 : ℝ) + (1 + ε) * |t| := by
    ext t
    simp only [Function.comp_apply, φ, v, lassoModifiedObj_one, single_zero_vecL1Norm]
    ring
  rw [heq] at hcomp
  have hc : 1 + ε ≠ 0 := by intro h0; apply hε; linarith
  exact not_differentiableAt_zero_add_mul_abs (differentiableAt_const (0 : ℝ)) hc hcomp

/-- For `[NeZero n]` and every `ε : ℝ`, `lassoModifiedObj X y ε` is not differentiable at `0`. -/
theorem not_differentiableAt_zero_lassoModifiedObj {m n : ℕ} [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ε : ℝ) :
    ¬ DifferentiableAt ℝ (lassoModifiedObj X y ε) 0 := by
  intro hdiff
  by_cases hε : ε = -1
  · subst hε
    exact not_differentiableAt_zero_lassoModifiedObj_zero X y (by norm_num)
      ((differentiableAt_pi.mp hdiff) 0)
  · exact not_differentiableAt_zero_lassoModifiedObj_one X y hε
      ((differentiableAt_pi.mp hdiff) 1)

/-- For `[NeZero n]`, `lassoModifiedObj X y ε` is never strongly convex on `Set.univ`. -/
theorem not_isStronglyConvexMap_lassoModifiedObj {m n : ℕ} [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ε : ℝ) :
    ¬ IsStronglyConvexMap Set.univ (lassoModifiedObj X y ε) := by
  intro hsc
  obtain ⟨α, hα, hsc1⟩ := (isStronglyConvexMap_iff.mp hsc) 1
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (0 : Fin n) (1 : ℝ)
  have hineq := hsc1.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ e₀)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin n)) - e₀‖ ^ 2 = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq]
    have h0 : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hhead : (e₀ 0) ^ 2 = 1 := by simp [e₀, PiLp.single_eq_same]
    have htail : ∑ i ∈ Finset.univ.erase (0 : Fin n), (e₀ i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [e₀, hne]
    linarith
  have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • e₀ = (1 / 2 : ℝ) • e₀ :=
    by rw [smul_zero, zero_add]
  have he₀_l1 : Matrix.vecL1Norm ⇑e₀ = 1 := by
    simpa only [one_smul, abs_one] using single_zero_vecL1Norm (n := n) 1
  have hhalf_l1 : Matrix.vecL1Norm ⇑((1 / 2 : ℝ) • e₀) = 1 / 2 := by
    simpa only [abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2)] using
      single_zero_vecL1Norm (n := n) (1 / 2)
  dsimp only at hineq
  simp only [smul_eq_mul] at hineq
  rw [hmid, lassoModifiedObj_one, lassoModifiedObj_one, lassoModifiedObj_one, hhalf_l1,
    WithLp.ofLp_zero, Matrix.vecL1Norm_zero, he₀_l1, hnorm] at hineq
  linarith

end CounterexampleAndRegularity

/-! ### Invariance lemma and equality of weak efficiency and efficiency -/

section MainLassoTheorem

/-- When `-1 < ε`, the second coordinate subproblem `subproblemObj (lassoModifiedObj X y ε) {1}`
has unique efficient solution `0`. -/
theorem paretoSet_subproblemObj_lassoModifiedObj_one {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) {ε : ℝ} (hε : -1 < ε) :
    paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {1}) = {0} := by
  ext θ
  rw [mem_paretoSet_subproblemObj_iff, Set.mem_singleton_iff]
  simp only [Set.mem_univ, true_and, Finset.mem_singleton, forall_eq, exists_eq_left,
    lassoModifiedObj_one]
  have hpos : 0 < 1 + ε := by linarith
  constructor
  · intro hnd
    by_contra hne
    refine hnd 0 trivial ?_
    have hl1_pos : 0 < Matrix.vecL1Norm ⇑θ := by
      refine lt_of_le_of_ne (Matrix.vecL1Norm_nonneg _) fun h0 ↦ hne ?_
      have hcoe : (⇑θ : Fin n → ℝ) = 0 := Matrix.vecL1Norm_eq_zero_iff.mp h0.symm
      ext i
      exact congrFun hcoe i
    simp only [WithLp.ofLp_zero, Matrix.vecL1Norm_zero, mul_zero, add_zero]
    have hlt : 0 < Matrix.vecL1Norm ⇑θ + ε * Matrix.vecL1Norm ⇑θ := by
      have heq :
          Matrix.vecL1Norm ⇑θ + ε * Matrix.vecL1Norm ⇑θ = (1 + ε) * Matrix.vecL1Norm ⇑θ := by
        ring
      rw [heq]
      exact mul_pos hpos hl1_pos
    exact ⟨hlt.le, hlt⟩
  · rintro rfl θ' - ⟨_, hlt⟩
    simp only [WithLp.ofLp_zero, Matrix.vecL1Norm_zero, mul_zero, add_zero] at hlt
    have heq :
        Matrix.vecL1Norm ⇑θ' + ε * Matrix.vecL1Norm ⇑θ' = (1 + ε) * Matrix.vecL1Norm ⇑θ' := by
      ring
    rw [heq] at hlt
    have hneg : Matrix.vecL1Norm ⇑θ' < 0 := by nlinarith
    linarith [Matrix.vecL1Norm_nonneg ⇑θ']

private lemma mem_paretoSet_subproblemObj_zero_iff_isMinOn {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {0}) ↔
      ∀ θ' : EuclideanSpace ℝ (Fin n),
        lassoModifiedObj X y ε θ 0 ≤ lassoModifiedObj X y ε θ' 0 := by
  rw [← isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero, Matrix.isLassoMinimizer_iff]
  constructor
  · intro h θ'
    simpa only [lassoModifiedObj_zero_eq_lassoObjective] using h ⇑θ'
  · intro h θ'
    simpa only [lassoModifiedObj_zero_eq_lassoObjective] using h (WithLp.toLp 2 θ')

private lemma second_deriv_eq_zero_of_const_on_Ioo {A B C K t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hconst : ∀ t ∈ Set.Ioo t₁ t₂, A * t ^ 2 + B * t + C = K) : A = 0 := by
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Set.Ioo t₁ t₂ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hderiv1 : ∀ t ∈ Set.Ioo t₁ t₂, 2 * A * t + B = 0 := fun t hmem ↦ by
    have hev_t : ∀ᶠ s in 𝓝 t, A * s ^ 2 + B * s + C = K :=
      Filter.eventually_of_mem (Ioo_mem_nhds hmem.1 hmem.2) hconst
    have h1 : HasDerivAt (fun s : ℝ ↦ A * s ^ 2) (A * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul A
    have h2 : HasDerivAt (fun s : ℝ ↦ B * s) (B * 1) t :=
      (hasDerivAt_id' t).const_mul B
    have hhas : HasDerivAt (fun s : ℝ ↦ A * s ^ 2 + B * s + C) (2 * A * t + B) t := by
      refine ((h1.add h2).add_const C).congr_deriv ?_
      norm_num
      ring
    have hhas0 : HasDerivAt (fun s : ℝ ↦ A * s ^ 2 + B * s + C) 0 t :=
      (hasDerivAt_const t K).congr_of_eventuallyEq hev_t
    exact hhas.unique hhas0
  have hev_d1 : ∀ᶠ t in 𝓝 t₀, 2 * A * t + B = 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) hderiv1
  have hhas2 : HasDerivAt (fun t : ℝ ↦ 2 * A * t + B) (2 * A) t₀ := by
    refine (((hasDerivAt_id' t₀).const_mul (2 * A)).add_const B).congr_deriv ?_
    ring
  have hhas2_0 : HasDerivAt (fun t : ℝ ↦ 2 * A * t + B) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev_d1
  have h2A : 2 * A = 0 := hhas2.unique hhas2_0
  linarith

private lemma exists_const_sign_interval_affine {n : ℕ} (a b : Fin n → ℝ) :
    ∃ (t₂ : ℝ) (q : Fin n → ℝ), 0 < t₂ ∧ t₂ ≤ 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) t₂, ∀ i : Fin n, |a i * t + b i| = q i * (a i * t + b i) := by
  classical
  let c : ℝ → Fin n → ℝ := fun t i ↦ a i * t + b i
  let R : Finset ℝ :=
    insert 1 ((Finset.univ.filter fun i : Fin n ↦ a i ≠ 0 ∧ 0 < -b i / a i).image
      fun i ↦ -b i / a i)
  have hR_ne : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let t₂ : ℝ := R.min' hR_ne
  have ht₂_pos : 0 < t₂ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr_img
      exact (Finset.mem_filter.mp hi).2.2
  have ht₂_le : t₂ ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  let t₀ : ℝ := t₂ / 2
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) t₂ := ⟨half_pos ht₂_pos, half_lt_self ht₂_pos⟩
  have hc_ne_zero : ∀ u ∈ Set.Ioo (0 : ℝ) t₂, ∀ i : Fin n, a i ≠ 0 ∨ b i ≠ 0 → c u i ≠ 0 := by
    intro u hu i hnz hzero
    dsimp only [c] at hzero
    rcases hnz with ha | hb
    · have hu_eq : u = -b i / a i := eq_div_of_mul_eq ha (by linarith)
      have hu_mem : -b i / a i ∈ R := by
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha, hu_eq ▸ hu.1⟩
      have hle := Finset.min'_le R _ hu_mem
      linarith [hu.2, hu_eq]
    · have ha0 : a i = 0 := by
        by_contra ha_ne
        have hu_eq : u = -b i / a i := eq_div_of_mul_eq ha_ne (by linarith)
        have hu_mem : -b i / a i ∈ R := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, ?_, rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha_ne, hu_eq ▸ hu.1⟩
        have hle := Finset.min'_le R _ hu_mem
        linarith [hu.2, hu_eq]
      rw [ha0, zero_mul, zero_add] at hzero
      exact hb hzero
  let q : Fin n → ℝ := fun i ↦ if 0 < c t₀ i then 1 else if c t₀ i < 0 then -1 else 0
  refine ⟨t₂, q, ht₂_pos, ht₂_le, fun t ht i ↦ ?_⟩
  by_cases hnz : a i = 0 ∧ b i = 0
  · simp only [hnz.1, hnz.2, zero_mul, add_zero, abs_zero, mul_zero]
  · have hnz' : a i ≠ 0 ∨ b i ≠ 0 := not_and_or.mp hnz
    have ht₀_ne : c t₀ i ≠ 0 := hc_ne_zero t₀ ht₀_mem i hnz'
    have ht_ne : c t i ≠ 0 := hc_ne_zero t ht i hnz'
    rcases lt_or_gt_of_ne ht₀_ne with ht₀_neg | ht₀_pos
    · have hq : q i = -1 := by
        simp only [q, not_lt.mpr ht₀_neg.le, ↓reduceIte, ht₀_neg]
      have ht_neg : c t i < 0 := by
        by_contra ht_nonneg
        push Not at ht_nonneg
        have ht_pos : 0 < c t i := lt_of_le_of_ne ht_nonneg (Ne.symm ht_ne)
        let den : ℝ := c t i - c t₀ i
        have hden : 0 < den := by dsimp [den]; linarith
        let u : ℝ := (c t i * t₀ - c t₀ i * t) / den
        have hu_mem : u ∈ Set.Ioo (0 : ℝ) t₂ := by
          refine ⟨div_pos (by nlinarith [ht₀_mem.1, ht.1]) hden, (div_lt_iff₀ hden).mpr ?_⟩
          dsimp [den]; nlinarith [ht₀_mem.2, ht.2]
        have hu_zero : c u i = 0 := by
          dsimp only [c]
          have hnum : a i * (c t i * t₀ - c t₀ i * t) + b i * den = 0 := by
            dsimp only [den, c]; ring
          dsimp only [u]
          rw [mul_div_assoc', div_add' _ _ _ hden.ne', hnum, zero_div]
        exact hc_ne_zero u hu_mem i hnz' hu_zero
      rw [hq]; dsimp only [c] at ht_neg ⊢
      rw [abs_of_neg ht_neg, neg_one_mul]
    · have hq : q i = 1 := by simp only [q, ht₀_pos, ↓reduceIte]
      have ht_pos : 0 < c t i := by
        by_contra ht_nonpos
        push Not at ht_nonpos
        have ht_neg : c t i < 0 := lt_of_le_of_ne ht_nonpos ht_ne
        let den : ℝ := c t₀ i - c t i
        have hden : 0 < den := by dsimp [den]; linarith
        let u : ℝ := (c t₀ i * t - c t i * t₀) / den
        have hu_mem : u ∈ Set.Ioo (0 : ℝ) t₂ := by
          refine ⟨div_pos (by nlinarith [ht₀_mem.1, ht.1]) hden, (div_lt_iff₀ hden).mpr ?_⟩
          dsimp [den]; nlinarith [ht₀_mem.2, ht.2]
        have hu_zero : c u i = 0 := by
          dsimp only [c]
          have hnum : a i * (c t₀ i * t - c t i * t₀) + b i * den = 0 := by
            dsimp only [den, c]; ring
          dsimp only [u]
          rw [mul_div_assoc', div_add' _ _ _ hden.ne', hnum, zero_div]
        exact hc_ne_zero u hu_mem i hnz' hu_zero
      rw [hq]; dsimp only [c] at ht_pos ⊢
      rw [abs_of_pos ht_pos, one_mul]

/-- **Residual and $\ell_1$-norm invariance**: for `[NeZero m]` and `0 < ε`, if `θ₁, θ₂` are
efficient for the first objective `subproblemObj (lassoModifiedObj X y ε) {0}`, then
`‖X θ₁ - y‖₂ ^ 2 = ‖X θ₂ - y‖₂ ^ 2` and `Matrix.vecL1Norm ⇑θ₁ = Matrix.vecL1Norm ⇑θ₂`. -/
theorem norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero
    {m n : ℕ} [NeZero m] {X : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {ε : ℝ} (hε : 0 < ε) {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (hθ₁ : θ₁ ∈ paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {0}))
    (hθ₂ : θ₂ ∈ paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {0})) :
    ‖WithLp.toLp 2 (X.mulVec θ₁ - y)‖ ^ 2 = ‖WithLp.toLp 2 (X.mulVec θ₂ - y)‖ ^ 2 ∧
      Matrix.vecL1Norm ⇑θ₁ = Matrix.vecL1Norm ⇑θ₂ := by
  classical
  have hmin₁ := (mem_paretoSet_subproblemObj_zero_iff_isMinOn X y ε θ₁).mp hθ₁
  have hmin₂ := (mem_paretoSet_subproblemObj_zero_iff_isMinOn X y ε θ₂).mp hθ₂
  have hval_eq : lassoModifiedObj X y ε θ₁ 0 = lassoModifiedObj X y ε θ₂ 0 :=
    le_antisymm (hmin₁ θ₂) (hmin₂ θ₁)
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • θ₁ + t • θ₂
  have hconst_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lassoModifiedObj X y ε (c t) 0 = lassoModifiedObj X y ε θ₁ 0 := by
    intro t ht
    refine le_antisymm ?_ (hmin₁ (c t))
    have hconv := (convexOn_lassoModifiedObj X y hε.le 0).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    dsimp only at hconv
    simp only [smul_eq_mul] at hconv
    rw [← hval_eq, ← add_mul, sub_add_cancel, one_mul] at hconv
    exact hconv
  let a : Fin n → ℝ := fun i ↦ θ₂ i - θ₁ i
  let b : Fin n → ℝ := fun i ↦ θ₁ i
  have hc_coord : ∀ t i, c t i = a i * t + b i := fun t i ↦ by
    simp only [c, a, b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨t₂, q, ht₂_pos, ht₂_le, habs_aff⟩ := exists_const_sign_interval_affine a b
  let α : Fin m → ℝ := fun j ↦ ∑ i : Fin n, X j i * a i
  let β : Fin m → ℝ := fun j ↦ ∑ i : Fin n, X j i * b i - y j
  let A : ℝ := (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (α j) ^ 2
  let B : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, α j * β j + ε * ∑ i : Fin n, q i * a i
  let C : ℝ := (1 / (2 * (m : ℝ))) * ∑ j : Fin m, (β j) ^ 2 + ε * ∑ i : Fin n, q i * b i
  have hquad_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) t₂,
      A * t ^ 2 + B * t + C = lassoModifiedObj X y ε θ₁ 0 := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₂_le⟩
    rw [← hconst_Icc t ht_Icc, lassoModifiedObj_zero, olsObj_eq_sum, Matrix.vecL1Norm_def]
    have hmul : ∀ j : Fin m, X.mulVec ⇑(c t) j - y j = α j * t + β j := fun j ↦ by
      simp only [_root_.Matrix.mulVec, dotProduct, hc_coord, α, β, mul_add, ← mul_assoc,
        Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hl1 : ∑ i : Fin n, |c t i| =
        (∑ i : Fin n, q i * a i) * t + ∑ i : Fin n, q i * b i := by
      have hterm : ∀ i : Fin n, |c t i| = q i * a i * t + q i * b i := fun i ↦ by
        rw [hc_coord, habs_aff t ht i]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp_rw [hmul, hl1]
    have hsq : ∑ j : Fin m, (α j * t + β j) ^ 2 =
        (∑ j : Fin m, (α j) ^ 2) * t ^ 2 + 2 * (∑ j : Fin m, α j * β j) * t +
          ∑ j : Fin m, (β j) ^ 2 := by
      have hterm : ∀ j : Fin m, (α j * t + β j) ^ 2 =
          (α j) ^ 2 * t ^ 2 + 2 * (α j * β j) * t + (β j) ^ 2 := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsq]
    dsimp [A, B, C]
    ring
  have hA0 : A = 0 := second_deriv_eq_zero_of_const_on_Ioo ht₂_pos hquad_Ioo
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hinv_ne : (1 / (2 * (m : ℝ))) ≠ 0 := by positivity
  have hsum_alpha : ∑ j : Fin m, (α j) ^ 2 = 0 := (mul_eq_zero.mp hA0).resolve_left hinv_ne
  have halpha0 : ∀ j : Fin m, α j = 0 := fun j ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (α k)).mp hsum_alpha j (Finset.mem_univ j)
  have hmul_eq : ∀ j : Fin m, X.mulVec ⇑θ₁ j - y j = X.mulVec ⇑θ₂ j - y j := fun j ↦ by
    have hb_eq : X.mulVec ⇑θ₁ j - y j = β j := by
      simp only [_root_.Matrix.mulVec, dotProduct, β, b]
    have h1_eq : X.mulVec ⇑θ₂ j - y j = α j + β j := by
      have hdiff : X.mulVec ⇑θ₂ j = α j + ∑ i : Fin n, X j i * b i := by
        simp only [_root_.Matrix.mulVec, dotProduct, α, a, b, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdiff]
      dsimp [β]
      ring
    rw [hb_eq, h1_eq, halpha0 j, zero_add]
  have hnorm_sq : ‖WithLp.toLp 2 (X.mulVec ⇑θ₁ - y)‖ ^ 2 =
      ‖WithLp.toLp 2 (X.mulVec ⇑θ₂ - y)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, hmul_eq j]
  refine ⟨hnorm_sq, ?_⟩
  have hols_eq : olsObj X y θ₁ = olsObj X y θ₂ := by
    rw [olsObj_def, olsObj_def, hnorm_sq]
  rw [lassoModifiedObj_zero, lassoModifiedObj_zero, hols_eq] at hval_eq
  exact mul_left_cancel₀ hε.ne' (add_left_cancel hval_eq)

/-- `Matrix.IsLassoMinimizer` form of residual and $\ell_1$-norm invariance: for `[NeZero m]` and
`0 < ε`, any two Lasso minimizers `θ₁, θ₂` of `(X, y, ε)` share the same residual squared Euclidean
norm and the same $\ell_1$ norm. -/
theorem norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_isLassoMinimizer
    {m n : ℕ} [NeZero m] {X : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {ε : ℝ} (hε : 0 < ε) {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (hθ₁ : X.IsLassoMinimizer y ε ⇑θ₁) (hθ₂ : X.IsLassoMinimizer y ε ⇑θ₂) :
    ‖WithLp.toLp 2 (X.mulVec θ₁ - y)‖ ^ 2 = ‖WithLp.toLp 2 (X.mulVec θ₂ - y)‖ ^ 2 ∧
      Matrix.vecL1Norm ⇑θ₁ = Matrix.vecL1Norm ⇑θ₂ :=
  norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero hε
    ((isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero X y ε θ₁).mp hθ₁)
    ((isLassoMinimizer_iff_mem_paretoSet_subproblemObj_zero X y ε θ₂).mp hθ₂)

/-- **Equality of weak efficiency and efficiency for modified multi-objective LASSO**: for
`[NeZero m]` and `0 < ε`, the weakly efficient set and the efficient set of
`lassoModifiedObj X y ε` coincide on `Set.univ`. -/
theorem weakParetoSet_eq_paretoSet_lassoModifiedObj
    {m n : ℕ} [NeZero m] (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    weakParetoSet Set.univ (lassoModifiedObj X y ε) =
      paretoSet Set.univ (lassoModifiedObj X y ε) := by
  rw [weakParetoSet_eq_paretoSet_iff_of_convexOn convex_univ (convexOn_lassoModifiedObj X y hε.le)]
  intro θ hθ
  simp only [Set.mem_iUnion, exists_prop] at hθ
  obtain ⟨I, hI, hθI⟩ := hθ
  have hI_cases : I = {0} ∨ I = {1} ∨ I = Finset.univ := by
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · exfalso
      obtain ⟨i, hi⟩ := hI
      fin_cases i <;> contradiction
  rcases hI_cases with rfl | rfl | rfl
  · rw [mem_paretoSet_iff, isEfficient_univ_iff]
    intro θ' hlt
    have hle0 : lassoModifiedObj X y ε θ' 0 ≤ lassoModifiedObj X y ε θ 0 := hlt.le 0
    have hθ'_mem : θ' ∈ paretoSet Set.univ (subproblemObj (lassoModifiedObj X y ε) {0}) := by
      rw [mem_paretoSet_subproblemObj_zero_iff_isMinOn]
      intro θ''
      exact hle0.trans ((mem_paretoSet_subproblemObj_zero_iff_isMinOn X y ε θ).mp hθI θ'')
    obtain ⟨hnorm_sq, hl1⟩ :=
      norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero hε hθI hθ'_mem
    have hols_eq : olsObj X y θ' = olsObj X y θ := by
      rw [olsObj_def, olsObj_def, hnorm_sq]
    have hobj_eq : lassoModifiedObj X y ε θ' = lassoModifiedObj X y ε θ := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, lassoModifiedObj_zero, hols_eq, hl1]
      · simp only [Fin.mk_one, lassoModifiedObj_one, hl1]
    exact lt_irrefl _ (hobj_eq ▸ hlt)
  · rw [paretoSet_subproblemObj_lassoModifiedObj_one X y (by linarith), Set.mem_singleton_iff]
      at hθI
    subst hθI
    rw [mem_paretoSet_iff, isEfficient_univ_iff]
    intro θ' hlt
    have hle1 := hlt.le 1
    simp only [lassoModifiedObj_one, WithLp.ofLp_zero, Matrix.vecL1Norm_zero, mul_zero,
      add_zero] at hle1
    have heq :
        Matrix.vecL1Norm ⇑θ' + ε * Matrix.vecL1Norm ⇑θ' = (1 + ε) * Matrix.vecL1Norm ⇑θ' := by
      ring
    rw [heq] at hle1
    have h1_nonpos : Matrix.vecL1Norm ⇑θ' ≤ 0 := by nlinarith
    have h1_zero : Matrix.vecL1Norm ⇑θ' = 0 := le_antisymm h1_nonpos (Matrix.vecL1Norm_nonneg _)
    have hcoe : (⇑θ' : Fin n → ℝ) = 0 := Matrix.vecL1Norm_eq_zero_iff.mp h1_zero
    have hθ'0 : θ' = 0 := by ext i; exact congrFun hcoe i
    subst hθ'0
    exact lt_irrefl _ hlt
  · simpa only [paretoSet_subproblemObj_univ] using hθI

end MainLassoTheorem

end Papers.arxiv_1910_02867
