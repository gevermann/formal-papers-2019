module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herb Kunze, Davide La Torre, Simone
   Marsiglio, "A Multicriteria Macroeconomic Model with Intertemporal Equity and Spatial
   Spillovers", arXiv:1911.08247 (v1), https://arxiv.org/abs/1911.08247. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.Multiobjective.EpsilonConstraint
public import Mathlib.Analysis.Convex.Function

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Multiple Objective Optimization

This module formalizes Section 2 (`\label{basic}`) of Kunze, La Torre, and Marsiglio
(`arXiv:1911.08247v1`), bridging maximization-sense Pareto optimality, linear scalarization
(Sawaragi--Nakayama--Tanino 1985), the $\epsilon$-constraint method, and weighted goal
programming onto the canonical `Multiobjective` carriers in `PaperLib`.

## Main declarations

* `Papers.arxiv_1911_08247.IsParetoOptimal`,
  `Papers.arxiv_1911_08247.IsWeaklyParetoOptimal`: maximization-sense Pareto efficiency and
  weak Pareto efficiency over a feasible set $D \subseteq U$ for $J : U \to \iota \to \alpha$.
* `Papers.arxiv_1911_08247.linearScalarizedObj`: weighted linear scalarization functional
  $\sum_{i} \beta_i J_i(x)$.
* `Papers.arxiv_1911_08247.isParetoOptimal_of_isMaxOn_linearScalarizedObj`: sufficiency of
  strictly positive weights $\beta \in \mathrm{int}(\mathbb{R}^p_+)$ for Pareto optimality.
* `Papers.arxiv_1911_08247.exists_nonneg_weights_isMaxOn_linearScalarizedObj`: Proposition 1
  (Sawaragi--Nakayama--Tanino): for convex $D$ and concave $J_i$, every Pareto optimal solution
  admits nonzero nonnegative weights $\beta \in \mathbb{R}^p_+$ maximizing the scalarized
  objective on $D$.
* `Papers.arxiv_1911_08247.epsilonConstraintFeasible`,
  `Papers.arxiv_1911_08247.isWeaklyParetoOptimal_of_isMaxOn_epsilonConstraintFeasible`,
  `Papers.arxiv_1911_08247.isParetoOptimal_of_unique_isMaxOn_epsilonConstraintFeasible`:
  $\epsilon$-constraint method formulations and efficiency guarantees.
* `Papers.arxiv_1911_08247.GoalProgramSlack`,
  `Papers.arxiv_1911_08247.isGoalProgramFeasible`,
  `Papers.arxiv_1911_08247.goalProgramObjective`,
  `Papers.arxiv_1911_08247.weightedL1GoalDeviation`,
  `Papers.arxiv_1911_08247.weightedL1GoalDeviation_le_goalProgramObjective`,
  `Papers.arxiv_1911_08247.canonicalGoalSlack_feasible_and_eq`,
  `Papers.arxiv_1911_08247.exists_goalProgram_optimal_not_isParetoOptimal`: weighted goal
  programming, equivalence with weighted $L^1$ goal-deviation minimization, and counterexample
  demonstrating that goal-programming optima need not be Pareto efficient.

## Source correspondence

Corresponds to `MOPGP_Kunze_LaTorre_Marsiglio_19_11_2019_Final.tex`:
* Section 2 (Eq. (1), L115--122) — `IsParetoOptimal`, `IsWeaklyParetoOptimal`,
  `isParetoOptimal_iff_image_inter_cone`.
* Section 2.1 (Eq. (2), Proposition 1 / Eq. (3), L123--142) — `linearScalarizedObj`,
  `concaveOn_linearScalarizedObj`, `isParetoOptimal_of_isMaxOn_linearScalarizedObj`,
  `exists_nonneg_weights_isMaxOn_linearScalarizedObj`.
* Section 2.1.1 (Eqs. (4)--(5), L146--167) — `epsilonConstraintFeasible`,
  `isWeaklyParetoOptimal_of_isMaxOn_epsilonConstraintFeasible`,
  `isParetoOptimal_of_unique_isMaxOn_epsilonConstraintFeasible`.
* Section 2.2 (Eq. (6), L169--188) — `GoalProgramSlack`, `isGoalProgramFeasible`,
  `goalProgramObjective`, `weightedL1GoalDeviation`,
  `weightedL1GoalDeviation_le_goalProgramObjective`, `canonicalGoalSlack_feasible_and_eq`,
  `exists_goalProgram_optimal_not_isParetoOptimal`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1911_08247

section ParetoDefinitions

variable {U ι α : Type*}

/-- Maximization-sense Pareto optimality (efficiency) of `xStar ∈ D` for `J : U → ι → α`:
`xStar ∈ D` and no `x ∈ D` dominates `J xStar` in the product order (`J xStar < J x`). -/
def IsParetoOptimal [Preorder α] (D : Set U) (J : U → ι → α) (xStar : U) : Prop :=
  Multiobjective.IsEfficient D (fun x i ↦ OrderDual.toDual (J x i)) xStar

/-- Definitional equality for `IsParetoOptimal`. -/
theorem isParetoOptimal_def [Preorder α] (D : Set U) (J : U → ι → α) (xStar : U) :
    IsParetoOptimal D J xStar =
      Multiobjective.IsEfficient D (fun x i ↦ OrderDual.toDual (J x i)) xStar := by
  unfold IsParetoOptimal; rfl

/-- Componentwise characterization of maximization-sense `IsParetoOptimal`: `xStar ∈ D`, and any
`x ∈ D` with `J xStar i ≤ J x i` for all `i` satisfies `J x i = J xStar i` for all `i`. -/
@[simp, grind =]
theorem isParetoOptimal_iff [PartialOrder α] {D : Set U} {J : U → ι → α} {xStar : U} :
    IsParetoOptimal D J xStar ↔
      xStar ∈ D ∧ ∀ x ∈ D, (∀ i, J xStar i ≤ J x i) → ∀ i, J x i = J xStar i := by
  simp only [isParetoOptimal_def, Multiobjective.isEfficient_iff_forall_lt,
    OrderDual.toDual_le_toDual, OrderDual.toDual_lt_toDual]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall_congr' fun hle ↦ ?_
  exact ⟨fun h i ↦ (((hle i).lt_or_eq).resolve_left (h i)).symm,
    fun h i ↦ by rw [h i]; exact lt_irrefl _⟩

/-- Cone-intersection characterization `(J xStar + ℝ^ι_+) ∩ J '' D = {J xStar}` for
`IsParetoOptimal` on `ι → ℝ`. -/
theorem isParetoOptimal_iff_image_inter_cone {D : Set U} {J : U → ι → ℝ} {xStar : U} :
    IsParetoOptimal D J xStar ↔
      xStar ∈ D ∧
        ({y : ι → ℝ | ∀ i, J xStar i ≤ y i} ∩ (J '' D) = {J xStar}) := by
  rw [isParetoOptimal_iff]
  refine and_congr_right fun hxStar ↦ ?_
  constructor
  · intro h
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hy, x, hxD, rfl⟩
      funext i
      exact h x hxD hy i
    · rintro rfl
      exact ⟨fun _ ↦ le_rfl, xStar, hxStar, rfl⟩
  · intro h x hxD hle
    have hmem : J x ∈ {y : ι → ℝ | ∀ i, J xStar i ≤ y i} ∩ (J '' D) :=
      ⟨hle, x, hxD, rfl⟩
    rw [h, Set.mem_singleton_iff] at hmem
    exact congrFun hmem

/-- Maximization-sense weak Pareto optimality of `xStar ∈ D` for `J : U → ι → α`:
`xStar ∈ D` and no `x ∈ D` strictly improves all criteria (`∀ i, J xStar i < J x i`). -/
def IsWeaklyParetoOptimal [LT α] (D : Set U) (J : U → ι → α) (xStar : U) : Prop :=
  Multiobjective.IsWeaklyEfficient D (fun x i ↦ OrderDual.toDual (J x i)) xStar

/-- Definitional equality for `IsWeaklyParetoOptimal`. -/
theorem isWeaklyParetoOptimal_def [LT α] (D : Set U) (J : U → ι → α) (xStar : U) :
    IsWeaklyParetoOptimal D J xStar =
      Multiobjective.IsWeaklyEfficient D (fun x i ↦ OrderDual.toDual (J x i)) xStar := by
  unfold IsWeaklyParetoOptimal; rfl

/-- Componentwise characterization of maximization-sense `IsWeaklyParetoOptimal`. -/
@[simp, grind =]
theorem isWeaklyParetoOptimal_iff [LT α] {D : Set U} {J : U → ι → α} {xStar : U} :
    IsWeaklyParetoOptimal D J xStar ↔
      xStar ∈ D ∧ ∀ x ∈ D, ¬ ∀ i, J xStar i < J x i := by
  simp only [isWeaklyParetoOptimal_def, Multiobjective.isWeaklyEfficient_iff,
    Multiobjective.stronglyDominates_iff, OrderDual.toDual_lt_toDual]

/-- On `[Nonempty ι]`, every Pareto optimal point is weakly Pareto optimal. -/
theorem IsParetoOptimal.isWeaklyParetoOptimal [Preorder α] [Nonempty ι] {D : Set U}
    {J : U → ι → α} {xStar : U} (h : IsParetoOptimal D J xStar) :
    IsWeaklyParetoOptimal D J xStar :=
  Multiobjective.IsEfficient.isWeaklyEfficient h

end ParetoDefinitions

section LinearScalarization

variable {U ι : Type*} [Fintype ι]

/-- Linear scalarization objective $\sum_{i} \beta_i J_i(x)$ for weights
$\beta : \iota \to \mathbb{R}$ and vector objective $J : U \to \iota \to \mathbb{R}$. -/
def linearScalarizedObj (β : ι → ℝ) (J : U → ι → ℝ) (x : U) : ℝ :=
  ∑ i, β i * J x i

/-- Definitional equality for `linearScalarizedObj`. -/
theorem linearScalarizedObj_def (β : ι → ℝ) (J : U → ι → ℝ) (x : U) :
    linearScalarizedObj β J x = ∑ i, β i * J x i := by
  unfold linearScalarizedObj; rfl

/-- Pointwise evaluation of `linearScalarizedObj`. -/
@[simp, grind =]
theorem linearScalarizedObj_apply (β : ι → ℝ) (J : U → ι → ℝ) (x : U) :
    linearScalarizedObj β J x = ∑ i, β i * J x i := by
  unfold linearScalarizedObj; rfl

/-- Relation between `linearScalarizedObj` and `Multiobjective.weightedObj` on `-J`. -/
theorem linearScalarizedObj_eq_neg_weightedObj (β : ι → ℝ) (J : U → ι → ℝ) (x : U) :
    linearScalarizedObj β J x = -Multiobjective.weightedObj β (fun u i ↦ -J u i) x := by
  simp [linearScalarizedObj_apply, Multiobjective.weightedObj_apply, Finset.sum_neg_distrib]

/-- If `D` is convex, `β i ≥ 0` for all `i`, and each `J · i` is concave on `D`, then
`linearScalarizedObj β J` is concave on `D`. -/
theorem concaveOn_linearScalarizedObj {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {β : ι → ℝ} {J : E → ι → ℝ}
    (hD : Convex ℝ D) (hβ : ∀ i, 0 ≤ β i) (hJ : ∀ i, ConcaveOn ℝ D (fun x ↦ J x i)) :
    ConcaveOn ℝ D (linearScalarizedObj β J) := by
  classical
  have hsum : ∀ s : Finset ι, ConcaveOn ℝ D (fun x ↦ ∑ i ∈ s, β i * J x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using concaveOn_const (0 : ℝ) hD
    | @insert a s ha ih =>
      have hterm : ConcaveOn ℝ D (fun x ↦ β a * J x a) := (hJ a).smul (hβ a)
      convert hterm.add ih using 1
      ext x
      simp [Finset.sum_insert ha]
  convert hsum Finset.univ using 1
  ext x
  exact (linearScalarizedObj_apply β J x).symm

/-- Sufficiency of strictly positive weights $\beta \in \mathrm{int}(\mathbb{R}^\iota_+)$:
any maximizer of `linearScalarizedObj β J` on `D` is Pareto optimal. -/
theorem isParetoOptimal_of_isMaxOn_linearScalarizedObj {D : Set U} {J : U → ι → ℝ}
    {β : ι → ℝ} {xStar : U} (hxStar : xStar ∈ D) (hβ : ∀ i, 0 < β i)
    (hmax : IsMaxOn (linearScalarizedObj β J) D xStar) :
    IsParetoOptimal D J xStar := by
  have hmin : IsMinOn (Multiobjective.weightedObj β (fun u i ↦ -J u i)) D xStar := by
    intro x hx
    have hle : linearScalarizedObj β J x ≤ linearScalarizedObj β J xStar := hmax hx
    rw [linearScalarizedObj_eq_neg_weightedObj, linearScalarizedObj_eq_neg_weightedObj] at hle
    exact neg_le_neg_iff.mp hle
  have heff := Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar hβ hmin
  rw [isParetoOptimal_iff]
  refine ⟨hxStar, fun x hxD hle ↦ ?_⟩
  rw [Multiobjective.isEfficient_iff_forall_lt] at heff
  have hneg : ∀ i, -J x i ≤ -J xStar i := fun i ↦ neg_le_neg (hle i)
  intro i
  have hnotlt : ¬ -J x i < -J xStar i := heff.2 x hxD hneg i
  linarith [hle i]

/-- **Proposition 1 (`\label{basic}`, Sawaragi--Nakayama--Tanino 1985)**:
Suppose $D$ is convex and $J_i$ are concave on $D$ for all $i$. Then for every Pareto optimal
(indeed, weakly Pareto optimal) solution $\bar{x} \in D$, there exists a nonzero nonnegative
weight vector $\beta \in \mathbb{R}^\iota_+$ (normalized with $\sum_i \beta_i = 1$) such that
$\bar{x} \in \mathrm{argmax}_{x \in D} \sum_i \beta_i J_i(x)$. -/
theorem exists_nonneg_weights_isMaxOn_linearScalarizedObj {E : Type*}
    [AddCommMonoid E] [Module ℝ E] [Nonempty ι]
    {D : Set E} {J : E → ι → ℝ} {xStar : E}
    (hD : Convex ℝ D) (hJ : ∀ i, ConcaveOn ℝ D (fun x ↦ J x i))
    (hpareto : IsParetoOptimal D J xStar) :
    ∃ β : ι → ℝ, (∀ i, 0 ≤ β i) ∧ ∑ i, β i = 1 ∧
      IsMaxOn (linearScalarizedObj β J) D xStar := by
  have hweak : Multiobjective.IsWeaklyEfficient D (fun u i ↦ -J u i) xStar := by
    have hw := hpareto.isWeaklyParetoOptimal
    rw [isWeaklyParetoOptimal_iff] at hw
    rw [Multiobjective.isWeaklyEfficient_iff]
    refine ⟨hw.1, fun u hu hdom ↦ hw.2 u hu fun i ↦ ?_⟩
    have hi : -J u i < -J xStar i := hdom i
    linarith
  have hconv : ∀ i, ConvexOn ℝ D (fun x ↦ -J x i) := fun i ↦ (hJ i).neg
  obtain ⟨_, β, hβ_nn, hβ_sum, hmin⟩ :=
    (Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hD hconv).mp hweak
  refine ⟨β, hβ_nn, hβ_sum, ?_⟩
  intro x hx
  have hle : Multiobjective.weightedObj β (fun u i ↦ -J u i) xStar ≤
      Multiobjective.weightedObj β (fun u i ↦ -J u i) x := hmin hx
  change linearScalarizedObj β J x ≤ linearScalarizedObj β J xStar
  rw [linearScalarizedObj_eq_neg_weightedObj, linearScalarizedObj_eq_neg_weightedObj]
  exact neg_le_neg hle

end LinearScalarization

section EpsilonConstraint

variable {U ι α : Type*}

/-- Feasible set for the $\epsilon$-constraint maximization problem optimizing criterion `k`
subject to `ε i ≤ J x i` for all `i ≠ k`. -/
def epsilonConstraintFeasible [LE α] (D : Set U) (J : U → ι → α) (k : ι) (ε : ι → α) : Set U :=
  {x ∈ D | ∀ i, i ≠ k → ε i ≤ J x i}

/-- Characterization of membership in `epsilonConstraintFeasible`. -/
@[simp, grind =]
theorem mem_epsilonConstraintFeasible_iff [LE α] {D : Set U} {J : U → ι → α} {k : ι}
    {ε : ι → α} {x : U} :
    x ∈ epsilonConstraintFeasible D J k ε ↔ x ∈ D ∧ ∀ i, i ≠ k → ε i ≤ J x i := by
  unfold epsilonConstraintFeasible; rfl

/-- Any optimal solution of the $\epsilon$-constraint maximization problem is weakly Pareto
optimal on `D`. -/
theorem isWeaklyParetoOptimal_of_isMaxOn_epsilonConstraintFeasible [Preorder α]
    {D : Set U} {J : U → ι → α} {k : ι} {ε : ι → α} {xStar : U}
    (hxStar : xStar ∈ epsilonConstraintFeasible D J k ε)
    (hmax : IsMaxOn (fun x ↦ J x k) (epsilonConstraintFeasible D J k ε) xStar) :
    IsWeaklyParetoOptimal D J xStar := by
  rw [isWeaklyParetoOptimal_iff]
  refine ⟨hxStar.1, fun x hxD hlt ↦ ?_⟩
  have hx_eps : x ∈ epsilonConstraintFeasible D J k ε :=
    ⟨hxD, fun i hik ↦ (hxStar.2 i hik).trans (hlt i).le⟩
  exact not_lt_of_ge (hmax hx_eps) (hlt k)

/-- If `xStar` is the unique maximizer of `J · k` on `epsilonConstraintFeasible D J k ε`, then
`xStar` is Pareto optimal on `D`. -/
theorem isParetoOptimal_of_unique_isMaxOn_epsilonConstraintFeasible [PartialOrder α]
    {D : Set U} {J : U → ι → α} {k : ι} {ε : ι → α} {xStar : U}
    (hxStar : xStar ∈ epsilonConstraintFeasible D J k ε)
    (hmax : IsMaxOn (fun x ↦ J x k) (epsilonConstraintFeasible D J k ε) xStar)
    (huniq : ∀ x ∈ epsilonConstraintFeasible D J k ε,
      IsMaxOn (fun y ↦ J y k) (epsilonConstraintFeasible D J k ε) x → x = xStar) :
    IsParetoOptimal D J xStar := by
  rw [isParetoOptimal_iff]
  refine ⟨hxStar.1, fun x hxD hle ↦ ?_⟩
  have hx_eps : x ∈ epsilonConstraintFeasible D J k ε :=
    ⟨hxD, fun i hik ↦ (hxStar.2 i hik).trans (hle i)⟩
  have hxmax : IsMaxOn (fun y ↦ J y k) (epsilonConstraintFeasible D J k ε) x := by
    intro y hy
    exact (hmax hy).trans (hle k)
  obtain rfl := huniq x hx_eps hxmax
  intro i; rfl

end EpsilonConstraint

section GoalProgramming

variable {U ι : Type*}

/-- Positive and negative slack variables $(\delta^+, \delta^-)$ in Weighted Goal Programming
(`\label{GPsystem}`, eq. `\eqref{GPsystem}`). -/
@[ext]
structure GoalProgramSlack (ι : Type*) where
  /-- Positive deviation variables $\delta^+_i \ge 0$. -/
  pos : ι → ℝ
  /-- Negative deviation variables $\delta^-_i \ge 0$. -/
  neg : ι → ℝ

/-- Feasibility predicate for Weighted Goal Programming (`\label{GPsystem}`):
`x ∈ D`, `0 ≤ δ.pos i`, `0 ≤ δ.neg i`, and `J x i + δ.neg i - δ.pos i = g i` for all `i`. -/
def isGoalProgramFeasible (D : Set U) (J : U → ι → ℝ) (g : ι → ℝ)
    (x : U) (δ : GoalProgramSlack ι) : Prop :=
  x ∈ D ∧ (∀ i, 0 ≤ δ.pos i) ∧ (∀ i, 0 ≤ δ.neg i) ∧
    ∀ i, J x i + δ.neg i - δ.pos i = g i

/-- Definitional equality for `isGoalProgramFeasible`. -/
theorem isGoalProgramFeasible_def (D : Set U) (J : U → ι → ℝ) (g : ι → ℝ)
    (x : U) (δ : GoalProgramSlack ι) :
    isGoalProgramFeasible D J g x δ =
      (x ∈ D ∧ (∀ i, 0 ≤ δ.pos i) ∧ (∀ i, 0 ≤ δ.neg i) ∧
        ∀ i, J x i + δ.neg i - δ.pos i = g i) := by
  unfold isGoalProgramFeasible; rfl

/-- Weighted Goal Programming objective $\sum_i (\theta^+_i \delta^+_i + \theta^-_i \delta^-_i)$. -/
def goalProgramObjective [Fintype ι] (θPos θNeg : ι → ℝ) (δ : GoalProgramSlack ι) : ℝ :=
  ∑ i, (θPos i * δ.pos i + θNeg i * δ.neg i)

/-- Definitional equality for `goalProgramObjective`. -/
theorem goalProgramObjective_def [Fintype ι] (θPos θNeg : ι → ℝ) (δ : GoalProgramSlack ι) :
    goalProgramObjective θPos θNeg δ = ∑ i, (θPos i * δ.pos i + θNeg i * δ.neg i) := by
  unfold goalProgramObjective; rfl

/-- Weighted $L^1$ goal-deviation objective
$\sum_i (\theta^+_i \max(J_i(x) - g_i, 0) + \theta^-_i \max(g_i - J_i(x), 0))$. -/
def weightedL1GoalDeviation [Fintype ι] (θPos θNeg : ι → ℝ) (J : U → ι → ℝ)
    (g : ι → ℝ) (x : U) : ℝ :=
  ∑ i, (θPos i * max (J x i - g i) 0 + θNeg i * max (g i - J x i) 0)

/-- Pointwise evaluation of `weightedL1GoalDeviation`. -/
@[simp, grind =]
theorem weightedL1GoalDeviation_apply [Fintype ι] (θPos θNeg : ι → ℝ) (J : U → ι → ℝ)
    (g : ι → ℝ) (x : U) :
    weightedL1GoalDeviation θPos θNeg J g x =
      ∑ i, (θPos i * max (J x i - g i) 0 + θNeg i * max (g i - J x i) 0) := by
  unfold weightedL1GoalDeviation; rfl

/-- For nonnegative weights `θPos, θNeg ≥ 0`, every feasible GP slack pair `(x, δ)` has objective
at least `weightedL1GoalDeviation θPos θNeg J g x`, with equality at the canonical slack choice
$\delta^+_i = \max(J_i(x) - g_i, 0)$, $\delta^-_i = \max(g_i - J_i(x), 0)$. -/
theorem weightedL1GoalDeviation_le_goalProgramObjective [Fintype ι]
    {D : Set U} {J : U → ι → ℝ} {g θPos θNeg : ι → ℝ}
    (hθPos : ∀ i, 0 ≤ θPos i) (hθNeg : ∀ i, 0 ≤ θNeg i)
    {x : U} {δ : GoalProgramSlack ι} (hfeas : isGoalProgramFeasible D J g x δ) :
    weightedL1GoalDeviation θPos θNeg J g x ≤ goalProgramObjective θPos θNeg δ := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases hfeas with ⟨_, hpos, hneg, heq⟩
  have hi := heq i
  have h1 : max (J x i - g i) 0 ≤ δ.pos i := by
    refine max_le ?_ (hpos i)
    linarith [hneg i]
  have h2 : max (g i - J x i) 0 ≤ δ.neg i := by
    refine max_le ?_ (hneg i)
    linarith [hpos i]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (hθPos i))
    (mul_le_mul_of_nonneg_left h2 (hθNeg i))

/-- Canonical slack attainment: for any `x ∈ D`, the canonical slack
$\delta^+_i = \max(J_i(x) - g_i, 0)$, $\delta^-_i = \max(g_i - J_i(x), 0)$ is feasible and
attains `weightedL1GoalDeviation θPos θNeg J g x`. -/
theorem canonicalGoalSlack_feasible_and_eq [Fintype ι]
    {D : Set U} (J : U → ι → ℝ) (g θPos θNeg : ι → ℝ) {x : U} (hx : x ∈ D) :
    let δ : GoalProgramSlack ι :=
      ⟨fun i ↦ max (J x i - g i) 0, fun i ↦ max (g i - J x i) 0⟩
    isGoalProgramFeasible D J g x δ ∧
      goalProgramObjective θPos θNeg δ = weightedL1GoalDeviation θPos θNeg J g x := by
  dsimp only
  refine ⟨⟨hx, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩, rfl⟩
  rcases le_total (J x i) (g i) with h | h
  · simp only [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · simp only [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring

/-- **Non-efficiency of Goal Programming (Section 2.2, L188)**:
When the aspiration goal $g = (1, 1)$ is dominated by feasible points in $D = \{0, 1\}$ with
$J(0) = (1, 1)$ and $J(1) = (2, 2)$, $(x = 0, \delta = 0)$ achieves the global minimum GP
objective $0$ while $x = 0$ is strictly dominated by $x = 1$ and hence not Pareto optimal. -/
theorem exists_goalProgram_optimal_not_isParetoOptimal :
    ∃ (D : Set (Fin 2)) (J : Fin 2 → Fin 2 → ℝ) (g θPos θNeg : Fin 2 → ℝ)
      (xStar : Fin 2) (δStar : GoalProgramSlack (Fin 2)),
      (∀ i, 0 < θPos i) ∧ (∀ i, 0 < θNeg i) ∧
      isGoalProgramFeasible D J g xStar δStar ∧
      (∀ x δ, isGoalProgramFeasible D J g x δ →
        goalProgramObjective θPos θNeg δStar ≤ goalProgramObjective θPos θNeg δ) ∧
      ¬ IsParetoOptimal D J xStar := by
  refine ⟨Set.univ, fun x _ ↦ if x = 0 then 1 else 2, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, 0, ⟨0, 0⟩, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · refine ⟨Set.mem_univ 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ ?_⟩
    simp
  · intro x δ ⟨_, hpos, hneg, _⟩
    simp only [goalProgramObjective, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero,
      one_mul]
    exact Finset.sum_nonneg fun i _ ↦ add_nonneg (hpos i) (hneg i)
  · rw [isParetoOptimal_iff]
    rintro ⟨_, h⟩
    have h01 := h 1 (Set.mem_univ 1) (fun i ↦ by simp) 0
    norm_num at h01

end GoalProgramming

end Papers.arxiv_1911_08247
