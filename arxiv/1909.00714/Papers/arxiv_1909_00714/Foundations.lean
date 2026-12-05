module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poonam Kesarwani, Pradyuman K. Shukla,
   Joydeep Dutta, and Kalyanmoy Deb, "Approximations for Pareto and Proper Pareto solutions and
   their KKT conditions", arXiv:1909.00714 (v1), https://arxiv.org/abs/1909.00714. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Analysis.Variational.Ekeland
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Convex.Continuous

/-!
# Preliminaries and Nonsmooth Variational Tools for Approximate Multiobjective Optimization

This module formalizes Section 2 ("Preliminaries and basic tools") of Kesarwani, Shukla, Dutta,
and Deb, `arXiv:1909.00714v1`:

- **Cones, inequality-constrained feasible sets, and constant-direction vectors**:
  `ineqFeasibleSet` ($X = \{x : g_r(x) \le 0\}$) with closedness and convexity, `constVec`
  ($\varepsilon e$), pointedness of the nonnegative orthant cone, and reuse of
  `VariationalAnalysis.convexNormalCone` ($N_A(x_0)$).
- **Loridan $\epsilon$-Pareto, weak $\epsilon$-Pareto, and local Pareto optimality**:
  `IsEpsEfficient`, `IsWeakEpsEfficient`, `epsParetoSet` ($S_\epsilon(f, X)$), `weakEpsParetoSet`
  ($S_{w,\epsilon}(f, X)$), exactness at $\epsilon = 0$, tolerance monotonicity, feasible-subset
  restriction, approximate weighted-sum sufficiency, and open-ball / closed-ball characterizations
  of `Multiobjective.IsLocallyEfficient` and `Multiobjective.IsLocallyWeaklyEfficient`.
- **Approximate and preset-bound Geoffrion proper efficiency**:
  `IsEpsGeoffrionProper`, `IsPresetEpsGeoffrionProper`, `presetEpsGeoffrionSet`
  ($\mathcal{G}_{\hat M, \epsilon}(f, X)$), and `presetGeoffrionSet` ($\mathcal{G}_{\hat M}(f, X)$),
  with division-free equivalences, exact collapse to `Multiobjective.IsGeoffrionProperlyEfficient`
  at $\epsilon = 0$, and trade-off bound monotonicity.
- **Vector lower semicontinuity, Tammer's vector Ekeland principle, and counterexample**:
  `IsOrthantBddBelow`, `IsVecLowerSemicontinuous`, `IsShiftVecLowerSemicontinuousAt`, the repaired
  vector Ekeland variational principle `vector_ekeland_of_isShiftVecLowerSemicontinuousAt` (together
  with closed lower-semicontinuous and compact continuous corollaries), and the standing-assumption
  counterexample `not_vector_ekeland_of_isVecLowerSemicontinuous` demonstrating that unshifted
  $(c_0, \mathbb{R}^m_+)$-lower semicontinuity does not suffice.
- **Convex subdifferentials, $\varepsilon$-subdifferentials, and Clarke subdifferentials**:
  `convexGradSubdiff` ($\partial f(x)$) and `epsGradSubdiff` ($\partial_\varepsilon f(x)$),
  bridges to `TauCeti.subdifferential`, `Optimization.approxSubdifferential`,
  `TauCeti.rightDirDeriv`, and `VariationalAnalysis.clarkeGradSubdiff` ($\partial^\circ f(x)$),
  finite-dimensional nonemptiness and compactness, the exact convex sum rule, global
  exact/approximate minimizer criteria, and Clarke subdifferential calculus.

## Main declarations

- `ineqFeasibleSet`, `constVec`, `isClosed_ineqFeasibleSet`, `convex_ineqFeasibleSet`.
- `IsEpsEfficient`, `IsWeakEpsEfficient`, `epsParetoSet`, `weakEpsParetoSet`,
  `isLocallyEfficient_iff_exists_closedBall_pos`,
  `isLocallyWeaklyEfficient_iff_exists_closedBall_pos`.
- `IsEpsGeoffrionProper`, `IsPresetEpsGeoffrionProper`, `presetEpsGeoffrionSet`,
  `presetGeoffrionSet`.
- `IsOrthantBddBelow`, `IsVecLowerSemicontinuous`, `IsShiftVecLowerSemicontinuousAt`,
  `vector_ekeland_of_isShiftVecLowerSemicontinuousAt`,
  `vector_ekeland_of_isClosed_lowerSemicontinuousOn`,
  `vector_ekeland_of_isCompact_continuousOn`, `not_vector_ekeland_of_isVecLowerSemicontinuous`.
- `convexGradSubdiff`, `epsGradSubdiff`, `convexGradSubdiff_add`, `nonempty_convexGradSubdiff`,
  `isCompact_convexGradSubdiff`, `nonempty_epsGradSubdiff`,
  `clarkeGradSubdiff_eq_convexGradSubdiff`.

## Source correspondence

Anchored to Section 2 of `main.tex` (`arXiv:1909.00714v1`, lines 74–151):

- Lines 75–83 & 96 (orthant cone, normal cone, feasible set $X$, and $\varepsilon e$):
  `nonnegOrthant_pointed`, `ineqFeasibleSet`, `isClosed_ineqFeasibleSet`,
  `convex_ineqFeasibleSet`, `constVec`, and `VariationalAnalysis.convexNormalCone`.
- Definition 2.1 ($\epsilon$-Pareto and weak $\epsilon$-Pareto optimality) & line 96:
  `IsEpsEfficient`, `isEpsEfficient_zero_iff`, `IsWeakEpsEfficient`, `isWeakEpsEfficient_zero_iff`,
  `IsEpsEfficient.isWeakEpsEfficient`, `epsParetoSet`, `weakEpsParetoSet`.
- Definition 2.2 (local Pareto and local weak Pareto optimality):
  `Multiobjective.IsLocallyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient`,
  `Multiobjective.isLocallyEfficient_iff_exists_ball_pos`,
  `Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos`,
  `isLocallyEfficient_iff_exists_openBall_pos`, `isLocallyWeaklyEfficient_iff_exists_openBall_pos`,
  `isLocallyEfficient_iff_exists_closedBall_pos`,
  `isLocallyWeaklyEfficient_iff_exists_closedBall_pos`.
- Definition 2.3 ($\epsilon$-Geoffrion proper efficiency):
  `IsEpsGeoffrionProper`, `isEpsGeoffrionProper_iff_mul`, `isEpsGeoffrionProper_zero_iff`.
- Definition 2.4 ($(\hat M, \epsilon)$-Geoffrion proper efficiency):
  `IsPresetEpsGeoffrionProper`, `isPresetEpsGeoffrionProper_iff_mul`,
  `IsPresetEpsGeoffrionProper.isEpsGeoffrionProper`, `presetEpsGeoffrionSet`, `presetGeoffrionSet`.
- Definition 2.5 ($\mathbb{R}^m_+$-boundedness below and $(c, \mathbb{R}^m_+)$-lower
  semicontinuity): `IsOrthantBddBelow`, `IsVecLowerSemicontinuous`,
  `IsShiftVecLowerSemicontinuousAt`.
- Theorem 2.6 & Eq. (2.1) (vector Ekeland variational principle):
  `vector_ekeland_of_isShiftVecLowerSemicontinuousAt`,
  `vector_ekeland_of_isClosed_lowerSemicontinuousOn`, `vector_ekeland_of_isCompact_continuousOn`,
  `not_vector_ekeland_of_isVecLowerSemicontinuous`.
- Lines 131–139 & Eq. (2.2) (convex subdifferential, directional derivative, sum rule, and
  global optimality): `convexGradSubdiff`, `tendsto_rightDirDeriv`,
  `mem_convexGradSubdiff_iff_forall_inner_le_rightDirDeriv`, `nonempty_convexGradSubdiff`,
  `isCompact_convexGradSubdiff`, `convexGradSubdiff_add`,
  `zero_mem_convexGradSubdiff_iff_isMinOn_univ`.
- Definition 2.7 ($\varepsilon$-subdifferential and $\varepsilon$-minimizers):
  `epsGradSubdiff`, `epsGradSubdiff_zero`, `epsGradSubdiff_eq_approxSubdifferential`,
  `nonempty_epsGradSubdiff`, `zero_mem_epsGradSubdiff_iff`.
- Lines 146–151 (Clarke directional derivative and Clarke subdifferential):
  `mem_clarkeGradSubdiff_iff_forall_inner_le_toReal`,
  `exists_ball_norm_le_of_mem_clarkeGradSubdiff`,
  `nonempty_clarkeGradSubdiff_of_locallyLipschitz`,
  `isCompact_clarkeGradSubdiff_of_isLocallyLipschitzAt`,
  `isCompact_clarkeGradSubdiff_of_locallyLipschitz`, `clarkeGradSubdiff_eq_convexGradSubdiff`,
  `clarkeGradSubdiff_add_subset_of_locallyLipschitz`.

## Formalization notes

- **Statement discrepancy in Theorem 2.6 vs Definition 2.5 (`arXiv:1909.00714v1`, lines 115–129)**:
  First, line 119 writes $U \subseteq \mathbb{R}^m$ where the decision space is $\mathbb{R}^n$
  (matching line 116 and the application in Section 3, line 276; similarly, lines 76, 100, and 108
  contain minor symbol typos $x \in U$ for $x \in A$ and $\epsilon \in \mathbb{R}^n_+$ for
  $\epsilon \in \mathbb{R}^m_+$). Second, unshifted $(c_0, \mathbb{R}^m_+)$-lower semicontinuity
  from Definition 2.5 (closedness of $\{x \in U : t c_0 - f(x) \in \mathbb{R}^m_+\}$ for all
  $t \in \mathbb{R}$) only controls sublevel sets of the unshifted Gerstewitz functional
  $x \mapsto \max_i f_i(x) / c_{0,i}$, whereas the Tammer scalarization centered at $f(x_0)$
  requires closedness of the shifted sublevel sets
  $\{x \in U : f(x_0) + t c_0 - f(x) \in \mathbb{R}^m_+\}$ (`IsShiftVecLowerSemicontinuousAt`,
  which holds automatically whenever $U$ is closed and each component $f_i$ is lower semicontinuous
  on $U$). In `not_vector_ekeland_of_isVecLowerSemicontinuous`, we exhibit a concrete map
  $f : \mathbb{R}^1 \to \mathbb{R}^2$ on $U = \mathbb{R}^1$ with $c_0 = (1, 1)$, $\rho = 1/4$, and
  $x_0 = 1/10$ satisfying all standing and stated assumptions of Theorem 2.6 under Definition 2.5
  for which no $\bar x_0$ with $\|\bar x_0 - x_0\| \le \sqrt{\rho}$ satisfies conclusion (2). We
  prove the repaired principle under `IsShiftVecLowerSemicontinuousAt` in
  `vector_ekeland_of_isShiftVecLowerSemicontinuousAt`.
-/

@[expose] public section

namespace Papers.arxiv_1909_00714

open Multiobjective
open Filter Set Topology
open scoped InnerProductSpace Pointwise

/-! ### Cones, inequality-constrained feasible sets, and constant vectors -/

section FeasibleSetAndCones

/-- Pointedness of the nonnegative orthant cone
$\{y : \iota \to \mathbb{R} \mid \forall i, 0 \le y_i\}$ (its intersection with its negation is
$\{0\}$). -/
theorem nonnegOrthant_pointed (ι : Type*) :
    {y : ι → ℝ | ∀ i, 0 ≤ y i} ∩ -{y : ι → ℝ | ∀ i, 0 ≤ y i} = {0} := by
  ext y
  simp only [mem_inter_iff, Set.mem_ofPred_eq, Set.mem_neg, Pi.neg_apply, mem_singleton_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ funext fun i ↦ le_antisymm (neg_nonneg.mp (h₂ i)) (h₁ i),
    fun hy ↦ by subst hy; simp⟩

/-- The inequality-constrained feasible set $X = \{x \in U : \forall r, g_r(x) \le 0\}$ for a family
of constraint functions $g : \kappa \to U \to \mathbb{R}$. -/
def ineqFeasibleSet {U κ : Type*} (g : κ → U → ℝ) : Set U := {x | ∀ r, g r x ≤ 0}

theorem ineqFeasibleSet_def {U κ : Type*} (g : κ → U → ℝ) :
    ineqFeasibleSet g = {x | ∀ r, g r x ≤ 0} := rfl

@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {U κ : Type*} {g : κ → U → ℝ} {x : U} :
    x ∈ ineqFeasibleSet g ↔ ∀ r, g r x ≤ 0 := Iff.rfl

/-- Intersection representation of `ineqFeasibleSet g` over individual constraint sublevel sets. -/
theorem ineqFeasibleSet_eq_iInter {U κ : Type*} (g : κ → U → ℝ) :
    ineqFeasibleSet g = ⋂ r, {x | g r x ≤ 0} := by ext x; simp

/-- If every constraint function `g r` is lower semicontinuous, then `ineqFeasibleSet g` is
closed. -/
theorem isClosed_ineqFeasibleSet_of_lowerSemicontinuous {U κ : Type*} [TopologicalSpace U]
    {g : κ → U → ℝ} (hg : ∀ r, LowerSemicontinuous (g r)) : IsClosed (ineqFeasibleSet g) := by
  rw [ineqFeasibleSet_eq_iInter]
  exact isClosed_iInter fun r ↦ (hg r).isClosed_preimage 0

/-- If every constraint function `g r` is continuous, then `ineqFeasibleSet g` is closed. -/
theorem isClosed_ineqFeasibleSet {U κ : Type*} [TopologicalSpace U]
    {g : κ → U → ℝ} (hg : ∀ r, Continuous (g r)) : IsClosed (ineqFeasibleSet g) :=
  isClosed_ineqFeasibleSet_of_lowerSemicontinuous fun r ↦ (hg r).lowerSemicontinuous

/-- If every constraint function `g r` is convex on `Set.univ`, then `ineqFeasibleSet g` is
convex. -/
theorem convex_ineqFeasibleSet {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : κ → E → ℝ} (hg : ∀ r, ConvexOn ℝ Set.univ (g r)) : Convex ℝ (ineqFeasibleSet g) := by
  intro x hx y hy a b ha hb hab r
  calc g r (a • x + b • y)
      ≤ a * g r x + b * g r y := (hg r).2 (mem_univ x) (mem_univ y) ha hb hab
    _ ≤ a * 0 + b * 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx r) ha) (mul_le_mul_of_nonneg_left (hy r) hb)
    _ = 0 := by ring

/-- The constant vector $\varepsilon e = (\varepsilon, \dots, \varepsilon) : \iota \to \mathbb{R}$.
-/
def constVec (ι : Type*) (ε : ℝ) : ι → ℝ := fun _ ↦ ε

theorem constVec_def (ι : Type*) (ε : ℝ) : constVec ι ε = fun _ ↦ ε := rfl

@[simp, grind =]
theorem constVec_apply (ι : Type*) (ε : ℝ) (i : ι) : constVec ι ε i = ε := rfl

/-- At scalar `0`, `constVec ι 0` is the zero vector. -/
theorem constVec_zero (ι : Type*) : constVec ι 0 = 0 := rfl

/-- Additivity of `constVec` in the scalar parameter. -/
theorem constVec_add (ι : Type*) (ε₁ ε₂ : ℝ) :
    constVec ι (ε₁ + ε₂) = constVec ι ε₁ + constVec ι ε₂ := rfl

/-- Scalar multiplication compatibility for `constVec`. -/
theorem constVec_smul (ι : Type*) (c ε : ℝ) : constVec ι (c * ε) = c • constVec ι ε := rfl

/-- Monotonicity of `constVec` in the scalar tolerance. -/
theorem constVec_mono {ι : Type*} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    constVec ι ε₁ ≤ constVec ι ε₂ := fun _ ↦ hε

end FeasibleSetAndCones

/-! ### Loridan approximate Pareto optimality and local Pareto characterizations -/

section ApproximateAndLocalPareto

section LoridanApprox

variable {U ι : Type*}

/-- Loridan $\epsilon$-Pareto optimality on `S`: `xStar ∈ S` and no `x ∈ S` satisfies
`f x + ε ≤ f xStar` coordinatewise with strict inequality in at least one coordinate. -/
def IsEpsEfficient (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) (xStar : U) : Prop :=
  xStar ∈ S ∧ ¬ ∃ x ∈ S, (∀ i, f x i + ε i ≤ f xStar i) ∧ ∃ i₀, f x i₀ + ε i₀ < f xStar i₀

theorem isEpsEfficient_def (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) (xStar : U) :
    IsEpsEfficient S f ε xStar =
      (xStar ∈ S ∧
        ¬ ∃ x ∈ S, (∀ i, f x i + ε i ≤ f xStar i) ∧ ∃ i₀, f x i₀ + ε i₀ < f xStar i₀) := rfl

@[simp, grind =]
theorem isEpsEfficient_iff {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U} :
    IsEpsEfficient S f ε xStar ↔
      xStar ∈ S ∧
        ¬ ∃ x ∈ S, (∀ i, f x i + ε i ≤ f xStar i) ∧ ∃ i₀, f x i₀ + ε i₀ < f xStar i₀ := Iff.rfl

/-- Feasibility projection for `IsEpsEfficient`. -/
theorem IsEpsEfficient.mem {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U}
    (h : IsEpsEfficient S f ε xStar) : xStar ∈ S := h.1

/-- Product-order characterization of `IsEpsEfficient`: no `x ∈ S` satisfies `f x + ε < f xStar`. -/
theorem isEpsEfficient_iff_not_lt {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U} :
    IsEpsEfficient S f ε xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, ¬ f x + ε < f xStar := by
  simp only [isEpsEfficient_iff, Pi.lt_def, Pi.le_def, Pi.add_apply, not_exists, not_and]

/-- Equality-under-dominance characterization of `IsEpsEfficient`. -/
theorem isEpsEfficient_iff_eq_of_add_le {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U} :
    IsEpsEfficient S f ε xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, (∀ i, f x i + ε i ≤ f xStar i) → ∀ i, f x i + ε i = f xStar i := by
  rw [isEpsEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  push Not
  exact forall₂_congr fun x _ ↦ imp_congr_right fun hle ↦
    forall_congr' fun i ↦ ⟨fun hge ↦ le_antisymm (hle i) hge, fun heq ↦ heq.ge⟩

/-- At `ε = 0`, Loridan `IsEpsEfficient` coincides with exact Pareto efficiency `IsEfficient`. -/
theorem isEpsEfficient_zero_iff {S : Set U} {f : U → ι → ℝ} {xStar : U} :
    IsEpsEfficient S f 0 xStar ↔ IsEfficient S f xStar := by
  rw [isEpsEfficient_iff_not_lt, isEfficient_iff]
  simp only [add_zero]

/-- Monotonicity of `IsEpsEfficient` in the tolerance vector `ε₁ ≤ ε₂`. -/
theorem IsEpsEfficient.mono {S : Set U} {f : U → ι → ℝ} {ε₁ ε₂ : ι → ℝ} {xStar : U}
    (h : IsEpsEfficient S f ε₁ xStar) (hε : ε₁ ≤ ε₂) : IsEpsEfficient S f ε₂ xStar := by
  refine ⟨h.1, ?_⟩
  rintro ⟨x, hx, hle, i₀, hlt⟩
  exact h.2 ⟨x, hx, fun i ↦ (add_le_add_right (hε i) (f x i)).trans (hle i),
    i₀, (add_le_add_right (hε i₀) (f x i₀)).trans_lt hlt⟩

/-- Every exact Pareto-efficient solution is `ε`-Pareto efficient for `0 ≤ ε`. -/
theorem IsEfficient.isEpsEfficient {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U}
    (h : IsEfficient S f xStar) (hε : 0 ≤ ε) : IsEpsEfficient S f ε xStar :=
  (isEpsEfficient_zero_iff.mpr h).mono hε

/-- Restriction of `IsEpsEfficient` to a feasible subset `S ⊆ T` containing `xStar`. -/
theorem IsEpsEfficient.of_subset {S T : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U}
    (hT : IsEpsEfficient T f ε xStar) (hST : S ⊆ T) (hxStar : xStar ∈ S) :
    IsEpsEfficient S f ε xStar :=
  ⟨hxStar, fun ⟨x, hx, hdom⟩ ↦ hT.2 ⟨x, hST hx, hdom⟩⟩

/-- The set $S_\epsilon(f, S)$ of all $\epsilon$-Pareto optimal solutions on `S`. -/
def epsParetoSet (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) : Set U :=
  {xStar | IsEpsEfficient S f ε xStar}

theorem epsParetoSet_def (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) :
    epsParetoSet S f ε = {xStar | IsEpsEfficient S f ε xStar} := rfl

@[simp, grind =]
theorem mem_epsParetoSet_iff {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U} :
    xStar ∈ epsParetoSet S f ε ↔ IsEpsEfficient S f ε xStar := Iff.rfl

/-- Every $\epsilon$-Pareto optimal point belongs to the feasible set `S`. -/
theorem epsParetoSet_subset (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) :
    epsParetoSet S f ε ⊆ S := fun _ hx ↦ hx.mem

/-- At `ε = 0`, `epsParetoSet` coincides with `paretoSet`. -/
@[simp]
theorem epsParetoSet_zero (S : Set U) (f : U → ι → ℝ) :
    epsParetoSet S f 0 = paretoSet S f := by
  ext xStar
  rw [mem_epsParetoSet_iff, mem_paretoSet_iff, isEpsEfficient_zero_iff]

/-- Monotonicity of `epsParetoSet` in the tolerance vector `ε`. -/
theorem epsParetoSet_mono {S : Set U} {f : U → ι → ℝ} {ε₁ ε₂ : ι → ℝ} (hε : ε₁ ≤ ε₂) :
    epsParetoSet S f ε₁ ⊆ epsParetoSet S f ε₂ := fun _ hx ↦ hx.mono hε

/-- Loridan weak $\epsilon$-Pareto optimality on `S`: `xStar ∈ S` and no `x ∈ S` satisfies
`f x i + ε i < f xStar i` for every `i : ι`. -/
def IsWeakEpsEfficient (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) (xStar : U) : Prop :=
  xStar ∈ S ∧ ¬ ∃ x ∈ S, ∀ i, f x i + ε i < f xStar i

theorem isWeakEpsEfficient_def (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) (xStar : U) :
    IsWeakEpsEfficient S f ε xStar = (xStar ∈ S ∧ ¬ ∃ x ∈ S, ∀ i, f x i + ε i < f xStar i) := rfl

@[simp, grind =]
theorem isWeakEpsEfficient_iff {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U} :
    IsWeakEpsEfficient S f ε xStar ↔ xStar ∈ S ∧ ¬ ∃ x ∈ S, ∀ i, f x i + ε i < f xStar i :=
  Iff.rfl

/-- Feasibility projection for `IsWeakEpsEfficient`. -/
theorem IsWeakEpsEfficient.mem {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U}
    (h : IsWeakEpsEfficient S f ε xStar) : xStar ∈ S := h.1

/-- Coordinatewise non-strict negation form of `IsWeakEpsEfficient`. -/
theorem isWeakEpsEfficient_iff_forall_exists_le {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xStar : U} :
    IsWeakEpsEfficient S f ε xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, ∃ i, f xStar i ≤ f x i + ε i := by
  rw [isWeakEpsEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  push Not; rfl

/-- Strong-dominance characterization of `IsWeakEpsEfficient`. -/
theorem isWeakEpsEfficient_iff_not_stronglyDominates {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xStar : U} :
    IsWeakEpsEfficient S f ε xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, ¬ StronglyDominates (f x + ε) (f xStar) := by
  simp only [isWeakEpsEfficient_iff, stronglyDominates_iff, Pi.add_apply, not_exists, not_and]

/-- At `ε = 0`, `IsWeakEpsEfficient` coincides with `IsWeaklyEfficient`. -/
theorem isWeakEpsEfficient_zero_iff {S : Set U} {f : U → ι → ℝ} {xStar : U} :
    IsWeakEpsEfficient S f 0 xStar ↔ IsWeaklyEfficient S f xStar := by
  rw [isWeakEpsEfficient_iff_not_stronglyDominates, isWeaklyEfficient_iff]
  simp only [add_zero]

/-- On `[Nonempty ι]`, every $\epsilon$-Pareto optimal point is weakly $\epsilon$-Pareto optimal. -/
theorem IsEpsEfficient.isWeakEpsEfficient [Nonempty ι] {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ}
    {xStar : U} (h : IsEpsEfficient S f ε xStar) : IsWeakEpsEfficient S f ε xStar :=
  ⟨h.1, fun ⟨x, hx, hlt⟩ ↦
    h.2 ⟨x, hx, fun i ↦ (hlt i).le, Classical.arbitrary ι, hlt (Classical.arbitrary ι)⟩⟩

/-- Monotonicity of `IsWeakEpsEfficient` in the tolerance vector `ε₁ ≤ ε₂`. -/
theorem IsWeakEpsEfficient.mono {S : Set U} {f : U → ι → ℝ} {ε₁ ε₂ : ι → ℝ} {xStar : U}
    (h : IsWeakEpsEfficient S f ε₁ xStar) (hε : ε₁ ≤ ε₂) : IsWeakEpsEfficient S f ε₂ xStar :=
  ⟨h.1, fun ⟨x, hx, hlt⟩ ↦
    h.2 ⟨x, hx, fun i ↦ (add_le_add_right (hε i) (f x i)).trans_lt (hlt i)⟩⟩

/-- Every weakly Pareto-efficient solution is weakly `ε`-Pareto efficient for `0 ≤ ε`. -/
theorem IsWeaklyEfficient.isWeakEpsEfficient {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U}
    (h : IsWeaklyEfficient S f xStar) (hε : 0 ≤ ε) : IsWeakEpsEfficient S f ε xStar :=
  (isWeakEpsEfficient_zero_iff.mpr h).mono hε

/-- Restriction of `IsWeakEpsEfficient` to a feasible subset `S ⊆ T` containing `xStar`. -/
theorem IsWeakEpsEfficient.of_subset {S T : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U}
    (hT : IsWeakEpsEfficient T f ε xStar) (hST : S ⊆ T) (hxStar : xStar ∈ S) :
    IsWeakEpsEfficient S f ε xStar :=
  ⟨hxStar, fun ⟨x, hx, hlt⟩ ↦ hT.2 ⟨x, hST hx, hlt⟩⟩

/-- The set $S_{w,\epsilon}(f, S)$ of all weak $\epsilon$-Pareto optimal solutions on `S`. -/
def weakEpsParetoSet (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) : Set U :=
  {xStar | IsWeakEpsEfficient S f ε xStar}

theorem weakEpsParetoSet_def (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) :
    weakEpsParetoSet S f ε = {xStar | IsWeakEpsEfficient S f ε xStar} := rfl

@[simp, grind =]
theorem mem_weakEpsParetoSet_iff {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {xStar : U} :
    xStar ∈ weakEpsParetoSet S f ε ↔ IsWeakEpsEfficient S f ε xStar := Iff.rfl

/-- Every weak $\epsilon$-Pareto optimal point belongs to the feasible set `S`. -/
theorem weakEpsParetoSet_subset (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) :
    weakEpsParetoSet S f ε ⊆ S := fun _ hx ↦ hx.mem

/-- At `ε = 0`, `weakEpsParetoSet` coincides with `weakParetoSet`. -/
@[simp]
theorem weakEpsParetoSet_zero (S : Set U) (f : U → ι → ℝ) :
    weakEpsParetoSet S f 0 = weakParetoSet S f := by
  ext xStar
  rw [mem_weakEpsParetoSet_iff, mem_weakParetoSet_iff, isWeakEpsEfficient_zero_iff]

/-- Monotonicity of `weakEpsParetoSet` in the tolerance vector `ε`. -/
theorem weakEpsParetoSet_mono {S : Set U} {f : U → ι → ℝ} {ε₁ ε₂ : ι → ℝ} (hε : ε₁ ≤ ε₂) :
    weakEpsParetoSet S f ε₁ ⊆ weakEpsParetoSet S f ε₂ := fun _ hx ↦ hx.mono hε

/-- On `[Nonempty ι]`, the $\epsilon$-Pareto set is contained in the weak $\epsilon$-Pareto set. -/
theorem epsParetoSet_subset_weakEpsParetoSet [Nonempty ι] (S : Set U) (f : U → ι → ℝ)
    (ε : ι → ℝ) : epsParetoSet S f ε ⊆ weakEpsParetoSet S f ε :=
  fun _ hx ↦ hx.isWeakEpsEfficient

/-- Any feasible $\langle w, \epsilon \rangle$-minimizer of `weightedObj w f` on `S` with strictly
positive weights (`∀ i, 0 < w i`) is $\epsilon$-Pareto optimal. -/
theorem isEpsEfficient_of_weightedObj_le [Fintype ι] {S : Set U} {f : U → ι → ℝ} {w ε : ι → ℝ}
    {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 < w i)
    (hmin : ∀ x ∈ S, weightedObj w f xStar - ∑ i, w i * ε i ≤ weightedObj w f x) :
    IsEpsEfficient S f ε xStar := by
  refine ⟨hxStar, fun ⟨x, hx, hle, i₀, hlt⟩ ↦ ?_⟩
  have hstrict : ∑ i, w i * (f x i + ε i) < ∑ i, w i * f xStar i :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hlt (hw i₀)⟩
  have hlow := hmin x hx
  simp only [weightedObj_apply] at hlow
  simp only [mul_add, Finset.sum_add_distrib] at hstrict
  linarith

/-- Any feasible $\langle w, \epsilon \rangle$-minimizer of `weightedObj w f` on `S` with
nonnegative weights and at least one strictly positive weight is weakly $\epsilon$-Pareto
optimal. -/
theorem isWeakEpsEfficient_of_weightedObj_le [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {w ε : ι → ℝ} {xStar : U} (hxStar : xStar ∈ S) (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i₀, 0 < w i₀)
    (hmin : ∀ x ∈ S, weightedObj w f xStar - ∑ i, w i * ε i ≤ weightedObj w f x) :
    IsWeakEpsEfficient S f ε xStar := by
  refine ⟨hxStar, fun ⟨x, hx, hlt⟩ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hw_pos
  have hstrict : ∑ i, w i * (f x i + ε i) < ∑ i, w i * f xStar i :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hw i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt i₀) hi₀⟩
  have hlow := hmin x hx
  simp only [weightedObj_apply] at hlow
  simp only [mul_add, Finset.sum_add_distrib] at hstrict
  linarith

end LoridanApprox

section LocalMetricBalls

/-- Open-ball characterization of local Pareto optimality on a pseudometric space without a
separate outer membership conjunct. -/
theorem isLocallyEfficient_iff_exists_openBall_pos {U ι α : Type*} [PseudoMetricSpace U]
    [Preorder α] {S : Set U} {f : U → ι → α} {xStar : U} :
    IsLocallyEfficient S f xStar ↔ ∃ δ > 0, IsEfficient (S ∩ Metric.ball xStar δ) f xStar := by
  rw [isLocallyEfficient_iff_exists_ball_pos]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨δ, hδ, hE⟩ ↦ ⟨hE.mem.1, δ, hδ, hE⟩⟩

/-- Open-ball characterization of local weak Pareto optimality on a pseudometric space without a
separate outer membership conjunct. -/
theorem isLocallyWeaklyEfficient_iff_exists_openBall_pos {U ι α : Type*} [PseudoMetricSpace U]
    [LT α] {S : Set U} {f : U → ι → α} {xStar : U} :
    IsLocallyWeaklyEfficient S f xStar ↔
      ∃ δ > 0, IsWeaklyEfficient (S ∩ Metric.ball xStar δ) f xStar := by
  rw [isLocallyWeaklyEfficient_iff_exists_ball_pos]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨δ, hδ, hW⟩ ↦ ⟨hW.mem.1, δ, hδ, hW⟩⟩

/-- Closed-ball characterization of local Pareto optimality on a pseudometric space: `xStar` is
locally Pareto optimal on `S` if and only if it is Pareto optimal on `S ∩ Metric.closedBall xStar δ`
for some `δ > 0`. -/
theorem isLocallyEfficient_iff_exists_closedBall_pos {U ι α : Type*} [PseudoMetricSpace U]
    [Preorder α] {S : Set U} {f : U → ι → α} {xStar : U} :
    IsLocallyEfficient S f xStar ↔
      ∃ δ > 0, IsEfficient (S ∩ Metric.closedBall xStar δ) f xStar := by
  rw [isLocallyEfficient_iff_exists_openBall_pos]
  refine ⟨fun ⟨r, hr, hE⟩ ↦ ⟨r / 2, half_pos hr, hE.of_subset
      (inter_subset_inter_right S (Metric.closedBall_subset_ball (half_lt_self hr)))
      ⟨hE.mem.1, Metric.mem_closedBall_self (half_pos hr).le⟩⟩,
    fun ⟨δ, hδ, hE⟩ ↦ ⟨δ, hδ,
      hE.of_subset (inter_subset_inter_right S Metric.ball_subset_closedBall)
        ⟨hE.mem.1, Metric.mem_ball_self hδ⟩⟩⟩

/-- Closed-ball characterization of local weak Pareto optimality on a pseudometric space: `xStar`
is locally weakly Pareto optimal on `S` if and only if it is weakly Pareto optimal on
`S ∩ Metric.closedBall xStar δ` for some `δ > 0`. -/
theorem isLocallyWeaklyEfficient_iff_exists_closedBall_pos {U ι α : Type*} [PseudoMetricSpace U]
    [LT α] {S : Set U} {f : U → ι → α} {xStar : U} :
    IsLocallyWeaklyEfficient S f xStar ↔
      ∃ δ > 0, IsWeaklyEfficient (S ∩ Metric.closedBall xStar δ) f xStar := by
  rw [isLocallyWeaklyEfficient_iff_exists_openBall_pos]
  refine ⟨fun ⟨r, hr, hW⟩ ↦ ⟨r / 2, half_pos hr, hW.of_subset
      (inter_subset_inter_right S (Metric.closedBall_subset_ball (half_lt_self hr)))
      ⟨hW.mem.1, Metric.mem_closedBall_self (half_pos hr).le⟩⟩,
    fun ⟨δ, hδ, hW⟩ ↦ ⟨δ, hδ,
      hW.of_subset (inter_subset_inter_right S Metric.ball_subset_closedBall)
        ⟨hW.mem.1, Metric.mem_ball_self hδ⟩⟩⟩

end LocalMetricBalls

end ApproximateAndLocalPareto

/-! ### Approximate and preset-bound Geoffrion proper efficiency -/

section ApproxGeoffrionProper

variable {U ι : Type*}

/-- $\epsilon$-Geoffrion proper efficiency on `S`: `x₀` is $\epsilon$-Pareto optimal on `S` and
there exists `M > 0` bounding `(f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j)` whenever
`f x i < f x₀ i - ε i`. -/
def IsEpsGeoffrionProper (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) (x₀ : U) : Prop :=
  IsEpsEfficient S f ε x₀ ∧
    ∃ M > 0, ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
      ∃ j, f x₀ j - ε j < f x j ∧ (f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j) ≤ M

theorem isEpsGeoffrionProper_def (S : Set U) (f : U → ι → ℝ) (ε : ι → ℝ) (x₀ : U) :
    IsEpsGeoffrionProper S f ε x₀ =
      (IsEpsEfficient S f ε x₀ ∧
        ∃ M > 0, ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ (f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j) ≤ M) := rfl

@[simp, grind =]
theorem isEpsGeoffrionProper_iff {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {x₀ : U} :
    IsEpsGeoffrionProper S f ε x₀ ↔
      IsEpsEfficient S f ε x₀ ∧
        ∃ M > 0, ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ (f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j) ≤ M :=
  Iff.rfl

/-- Every $\epsilon$-Geoffrion proper solution is $\epsilon$-Pareto optimal. -/
theorem IsEpsGeoffrionProper.isEpsEfficient {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {x₀ : U}
    (h : IsEpsGeoffrionProper S f ε x₀) : IsEpsEfficient S f ε x₀ := h.1

/-- Feasibility projection for `IsEpsGeoffrionProper`. -/
theorem IsEpsGeoffrionProper.mem {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {x₀ : U}
    (h : IsEpsGeoffrionProper S f ε x₀) : x₀ ∈ S := h.1.mem

/-- Division-free characterization of `IsEpsGeoffrionProper`. -/
theorem isEpsGeoffrionProper_iff_mul {S : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {x₀ : U} :
    IsEpsGeoffrionProper S f ε x₀ ↔
      IsEpsEfficient S f ε x₀ ∧
        ∃ M > 0, ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ f x₀ i - f x i - ε i ≤ M * (f x j - f x₀ j + ε j) := by
  rw [isEpsGeoffrionProper_iff]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ forall₂_congr fun i _ ↦ exists_congr fun j ↦
      and_congr_right fun hj ↦ ?_
  exact div_le_iff₀ (by linarith : 0 < f x j - f x₀ j + ε j)

/-- At `ε = 0`, `IsEpsGeoffrionProper` coincides with `IsGeoffrionProperlyEfficient`. -/
theorem isEpsGeoffrionProper_zero_iff {S : Set U} {f : U → ι → ℝ} {x₀ : U} :
    IsEpsGeoffrionProper S f 0 x₀ ↔ IsGeoffrionProperlyEfficient S f x₀ := by
  rw [isEpsGeoffrionProper_iff_mul, isEpsEfficient_zero_iff, isGeoffrionProperlyEfficient_iff]
  simp only [Pi.zero_apply, sub_zero, add_zero]

/-- Restriction of `IsEpsGeoffrionProper` to a feasible subset `S ⊆ T` containing `x₀`. -/
theorem IsEpsGeoffrionProper.of_subset {S T : Set U} {f : U → ι → ℝ} {ε : ι → ℝ} {x₀ : U}
    (hT : IsEpsGeoffrionProper T f ε x₀) (hST : S ⊆ T) (hx₀ : x₀ ∈ S) :
    IsEpsGeoffrionProper S f ε x₀ :=
  let ⟨heff, M, hM, hbound⟩ := hT
  ⟨heff.of_subset hST hx₀, M, hM, fun x hx i hi ↦ hbound x (hST hx) i hi⟩

/-- Preset-bound $(M, \epsilon)$-Geoffrion proper efficiency on `S`: `0 < M`, `x₀` is
$\epsilon$-Pareto optimal on `S`, and the approximate trade-off ratio is bounded by `M`. -/
def IsPresetEpsGeoffrionProper (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ) (x₀ : U) : Prop :=
  0 < M ∧ IsEpsEfficient S f ε x₀ ∧
    ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
      ∃ j, f x₀ j - ε j < f x j ∧ (f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j) ≤ M

theorem isPresetEpsGeoffrionProper_def (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ) (x₀ : U) :
    IsPresetEpsGeoffrionProper S f M ε x₀ =
      (0 < M ∧ IsEpsEfficient S f ε x₀ ∧
        ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ (f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j) ≤ M) := rfl

@[simp, grind =]
theorem isPresetEpsGeoffrionProper_iff {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ}
    {x₀ : U} :
    IsPresetEpsGeoffrionProper S f M ε x₀ ↔
      0 < M ∧ IsEpsEfficient S f ε x₀ ∧
        ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ (f x₀ i - f x i - ε i) / (f x j - f x₀ j + ε j) ≤ M :=
  Iff.rfl

/-- Positivity of the trade-off bound `M` in `IsPresetEpsGeoffrionProper`. -/
theorem IsPresetEpsGeoffrionProper.pos {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : U}
    (h : IsPresetEpsGeoffrionProper S f M ε x₀) : 0 < M := h.1

/-- Every $(M, \epsilon)$-Geoffrion proper solution is $\epsilon$-Pareto optimal. -/
theorem IsPresetEpsGeoffrionProper.isEpsEfficient {S : Set U} {f : U → ι → ℝ} {M : ℝ}
    {ε : ι → ℝ} {x₀ : U} (h : IsPresetEpsGeoffrionProper S f M ε x₀) :
    IsEpsEfficient S f ε x₀ := h.2.1

/-- Feasibility projection for `IsPresetEpsGeoffrionProper`. -/
theorem IsPresetEpsGeoffrionProper.mem {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : U}
    (h : IsPresetEpsGeoffrionProper S f M ε x₀) : x₀ ∈ S := h.2.1.mem

/-- Division-free characterization of `IsPresetEpsGeoffrionProper`. -/
theorem isPresetEpsGeoffrionProper_iff_mul {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ}
    {x₀ : U} :
    IsPresetEpsGeoffrionProper S f M ε x₀ ↔
      0 < M ∧ IsEpsEfficient S f ε x₀ ∧
        ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ f x₀ i - f x i - ε i ≤ M * (f x j - f x₀ j + ε j) := by
  rw [isPresetEpsGeoffrionProper_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ forall₂_congr fun i _ ↦ exists_congr fun j ↦
      and_congr_right fun hj ↦ ?_
  exact div_le_iff₀ (by linarith : 0 < f x j - f x₀ j + ε j)

/-- Characterization of `IsPresetEpsGeoffrionProper` via `x₀ ∈ S` and the division-free trade-off
condition (which automatically implies `IsEpsEfficient S f ε x₀`). -/
theorem isPresetEpsGeoffrionProper_iff_mem_and_mul {S : Set U} {f : U → ι → ℝ} {M : ℝ}
    {ε : ι → ℝ} {x₀ : U} :
    IsPresetEpsGeoffrionProper S f M ε x₀ ↔
      0 < M ∧ x₀ ∈ S ∧
        ∀ x ∈ S, ∀ i, f x i < f x₀ i - ε i →
          ∃ j, f x₀ j - ε j < f x j ∧ f x₀ i - f x i - ε i ≤ M * (f x j - f x₀ j + ε j) := by
  rw [isPresetEpsGeoffrionProper_iff_mul]
  refine and_congr_right fun _ ↦ ⟨fun ⟨heff, hbound⟩ ↦ ⟨heff.mem, hbound⟩,
    fun ⟨hx₀, hbound⟩ ↦ ⟨⟨hx₀, ?_⟩, hbound⟩⟩
  rintro ⟨x, hx, hle, i₀, hlt⟩
  obtain ⟨j, hj, -⟩ := hbound x hx i₀ (by linarith)
  linarith [hle j]

/-- Every $(M, \epsilon)$-Geoffrion proper solution is $\epsilon$-Geoffrion proper. -/
theorem IsPresetEpsGeoffrionProper.isEpsGeoffrionProper {S : Set U} {f : U → ι → ℝ} {M : ℝ}
    {ε : ι → ℝ} {x₀ : U} (h : IsPresetEpsGeoffrionProper S f M ε x₀) :
    IsEpsGeoffrionProper S f ε x₀ := ⟨h.2.1, M, h.1, h.2.2⟩

/-- `IsEpsGeoffrionProper` holds if and only if `IsPresetEpsGeoffrionProper` holds for some `M`. -/
theorem isEpsGeoffrionProper_iff_exists_isPresetEpsGeoffrionProper {S : Set U} {f : U → ι → ℝ}
    {ε : ι → ℝ} {x₀ : U} :
    IsEpsGeoffrionProper S f ε x₀ ↔ ∃ M, IsPresetEpsGeoffrionProper S f M ε x₀ :=
  ⟨fun ⟨heff, M, hM, hbound⟩ ↦ ⟨M, hM, heff, hbound⟩, fun ⟨_, h⟩ ↦ h.isEpsGeoffrionProper⟩

/-- Monotonicity of `IsPresetEpsGeoffrionProper` in the preset trade-off bound `M₁ ≤ M₂`. -/
theorem IsPresetEpsGeoffrionProper.mono_bound {S : Set U} {f : U → ι → ℝ} {M₁ M₂ : ℝ}
    {ε : ι → ℝ} {x₀ : U} (h : IsPresetEpsGeoffrionProper S f M₁ ε x₀) (hM : M₁ ≤ M₂) :
    IsPresetEpsGeoffrionProper S f M₂ ε x₀ :=
  ⟨h.1.trans_le hM, h.2.1, fun x hx i hi ↦
    let ⟨j, hj, hle⟩ := h.2.2 x hx i hi; ⟨j, hj, hle.trans hM⟩⟩

/-- Restriction of `IsPresetEpsGeoffrionProper` to a feasible subset `S ⊆ T` containing `x₀`. -/
theorem IsPresetEpsGeoffrionProper.of_subset {S T : Set U} {f : U → ι → ℝ} {M : ℝ}
    {ε : ι → ℝ} {x₀ : U} (hT : IsPresetEpsGeoffrionProper T f M ε x₀) (hST : S ⊆ T)
    (hx₀ : x₀ ∈ S) : IsPresetEpsGeoffrionProper S f M ε x₀ :=
  ⟨hT.1, hT.2.1.of_subset hST hx₀, fun x hx i hi ↦ hT.2.2 x (hST hx) i hi⟩

/-- The set $\mathcal{G}_{M, \epsilon}(f, S)$ of all $(M, \epsilon)$-Geoffrion proper solutions on
`S`. -/
def presetEpsGeoffrionSet (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ) : Set U :=
  {x₀ | IsPresetEpsGeoffrionProper S f M ε x₀}

theorem presetEpsGeoffrionSet_def (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ) :
    presetEpsGeoffrionSet S f M ε = {x₀ | IsPresetEpsGeoffrionProper S f M ε x₀} := rfl

@[simp, grind =]
theorem mem_presetEpsGeoffrionSet_iff {S : Set U} {f : U → ι → ℝ} {M : ℝ} {ε : ι → ℝ} {x₀ : U} :
    x₀ ∈ presetEpsGeoffrionSet S f M ε ↔ IsPresetEpsGeoffrionProper S f M ε x₀ := Iff.rfl

/-- Every $(M, \epsilon)$-Geoffrion proper solution lies in `epsParetoSet S f ε`. -/
theorem presetEpsGeoffrionSet_subset_epsParetoSet (S : Set U) (f : U → ι → ℝ) (M : ℝ)
    (ε : ι → ℝ) : presetEpsGeoffrionSet S f M ε ⊆ epsParetoSet S f ε :=
  fun _ hx ↦ hx.isEpsEfficient

/-- Every $(M, \epsilon)$-Geoffrion proper solution belongs to the feasible set `S`. -/
theorem presetEpsGeoffrionSet_subset (S : Set U) (f : U → ι → ℝ) (M : ℝ) (ε : ι → ℝ) :
    presetEpsGeoffrionSet S f M ε ⊆ S := fun _ hx ↦ hx.mem

/-- Monotonicity of `presetEpsGeoffrionSet` in the trade-off bound `M₁ ≤ M₂`. -/
theorem presetEpsGeoffrionSet_mono_bound {S : Set U} {f : U → ι → ℝ} {M₁ M₂ : ℝ} {ε : ι → ℝ}
    (hM : M₁ ≤ M₂) : presetEpsGeoffrionSet S f M₁ ε ⊆ presetEpsGeoffrionSet S f M₂ ε :=
  fun _ hx ↦ hx.mono_bound hM

/-- The set $\mathcal{G}_M(f, S) = \mathcal{G}_{M, 0}(f, S)$ of exact $M$-Geoffrion proper
solutions on `S`. -/
def presetGeoffrionSet (S : Set U) (f : U → ι → ℝ) (M : ℝ) : Set U :=
  presetEpsGeoffrionSet S f M 0

theorem presetGeoffrionSet_def (S : Set U) (f : U → ι → ℝ) (M : ℝ) :
    presetGeoffrionSet S f M = presetEpsGeoffrionSet S f M 0 := rfl

@[simp, grind =]
theorem mem_presetGeoffrionSet_iff {S : Set U} {f : U → ι → ℝ} {M : ℝ} {x₀ : U} :
    x₀ ∈ presetGeoffrionSet S f M ↔ IsPresetEpsGeoffrionProper S f M 0 x₀ := Iff.rfl

/-- Every exact $M$-Geoffrion proper solution lies in `paretoSet S f`. -/
theorem presetGeoffrionSet_subset_paretoSet (S : Set U) (f : U → ι → ℝ) (M : ℝ) :
    presetGeoffrionSet S f M ⊆ paretoSet S f := by
  rw [presetGeoffrionSet_def, ← epsParetoSet_zero]
  exact presetEpsGeoffrionSet_subset_epsParetoSet S f M 0

/-- Every point of `presetGeoffrionSet S f M` is Geoffrion properly efficient. -/
theorem isGeoffrionProperlyEfficient_of_mem_presetGeoffrionSet {S : Set U} {f : U → ι → ℝ}
    {M : ℝ} {x₀ : U} (h : x₀ ∈ presetGeoffrionSet S f M) :
    IsGeoffrionProperlyEfficient S f x₀ :=
  isEpsGeoffrionProper_zero_iff.mp h.isEpsGeoffrionProper

/-- The union of `presetGeoffrionSet S f M` over all `M > 0` equals the set of Geoffrion properly
efficient solutions on `S`. -/
theorem iUnion_presetGeoffrionSet (S : Set U) (f : U → ι → ℝ) :
    (⋃ (M : ℝ) (_ : 0 < M), presetGeoffrionSet S f M) =
      {x₀ | IsGeoffrionProperlyEfficient S f x₀} := by
  ext x₀
  simp only [mem_iUnion, mem_presetGeoffrionSet_iff, Set.mem_ofPred_eq,
    ← isEpsGeoffrionProper_zero_iff, isEpsGeoffrionProper_iff_exists_isPresetEpsGeoffrionProper]
  exact ⟨fun ⟨M, _, h⟩ ↦ ⟨M, h⟩, fun ⟨M, h⟩ ↦ ⟨M, h.pos, h⟩⟩

end ApproxGeoffrionProper

/-! ### Vector lower semicontinuity, Tammer's vector Ekeland principle, and counterexample -/

section VectorEkeland

section Defs

/-- $\mathbb{R}^\iota_+$-boundedness below of `f : U → ι → ℝ` on `S : Set U`: there exists
`y : ι → ℝ` such that `y i ≤ f x i` for all `x ∈ S` and `i : ι`. -/
def IsOrthantBddBelow {U ι : Type*} (S : Set U) (f : U → ι → ℝ) : Prop :=
  ∃ y : ι → ℝ, ∀ x ∈ S, ∀ i, y i ≤ f x i

theorem isOrthantBddBelow_def {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    IsOrthantBddBelow S f = (∃ y : ι → ℝ, ∀ x ∈ S, ∀ i, y i ≤ f x i) := rfl

@[simp, grind =]
theorem isOrthantBddBelow_iff {U ι : Type*} {S : Set U} {f : U → ι → ℝ} :
    IsOrthantBddBelow S f ↔ ∃ y : ι → ℝ, ∀ x ∈ S, ∀ i, y i ≤ f x i := Iff.rfl

/-- Subset monotonicity of `IsOrthantBddBelow`. -/
theorem IsOrthantBddBelow.of_subset {U ι : Type*} {S T : Set U} {f : U → ι → ℝ}
    (hT : IsOrthantBddBelow T f) (hST : S ⊆ T) : IsOrthantBddBelow S f :=
  let ⟨y, hy⟩ := hT; ⟨y, fun x hx i ↦ hy x (hST hx) i⟩

/-- Componentwise lower semicontinuous functions on a compact set `U` satisfy
`IsOrthantBddBelow U f`. -/
theorem isOrthantBddBelow_of_isCompact_lowerSemicontinuousOn {E ι : Type*} [TopologicalSpace E]
    {U : Set E} {f : E → ι → ℝ} (hU : IsCompact U)
    (hf : ∀ i, LowerSemicontinuousOn (fun x ↦ f x i) U) : IsOrthantBddBelow U f := by
  classical
  have hex : ∀ i : ι, ∃ b : ℝ, ∀ x ∈ U, b ≤ f x i := fun i ↦ by
    have hnhds : ∀ x : U, ∃ O : Set E, IsOpen O ∧ (x : E) ∈ O ∧
        ∀ y ∈ U ∩ O, f x i - 1 < f y i := fun ⟨x, hx⟩ ↦ by
      obtain ⟨V, hV_open, hxV, hsub⟩ := mem_nhdsWithin.mp (hf i x hx (f x i - 1) (by linarith))
      exact ⟨V, hV_open, hxV, fun y ⟨hyU, hyV⟩ ↦ hsub ⟨hyV, hyU⟩⟩
    choose O hO_open hxO hO_gt using hnhds
    obtain ⟨s, hs_cover⟩ := hU.elim_finite_subcover O (fun x ↦ hO_open x)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨0, fun x hx ↦ by simpa using hs_cover hx⟩
    · refine ⟨s.inf' hs_ne (fun z ↦ f z i - 1), fun y hy ↦ ?_⟩
      obtain ⟨z, hz_mem, hyO⟩ := mem_iUnion₂.mp (hs_cover hy)
      exact (s.inf'_le (fun w ↦ f w i - 1) hz_mem).trans (hO_gt z y ⟨hy, hyO⟩).le
  choose y hy using hex
  exact ⟨y, fun x hx i ↦ hy i x hx⟩

/-- Componentwise continuous functions on a compact set `U` are $\mathbb{R}^\iota_+$-bounded below
on `U`. -/
theorem isOrthantBddBelow_of_isCompact_continuousOn {E ι : Type*} [TopologicalSpace E]
    {U : Set E} {f : E → ι → ℝ} (hU : IsCompact U)
    (hf : ∀ i, ContinuousOn (fun x ↦ f x i) U) : IsOrthantBddBelow U f :=
  isOrthantBddBelow_of_isCompact_lowerSemicontinuousOn hU
    fun i ↦ (hf i).lowerSemicontinuousOn

/-- Unshifted $(c, \mathbb{R}^\iota_+)$-lower semicontinuity of `f : E → ι → ℝ` on `U : Set E`:
`c > 0` coordinatewise and `{x ∈ U | ∀ i, f x i ≤ t * c i}` is closed for every `t : ℝ`. -/
def IsVecLowerSemicontinuous {E ι : Type*} [TopologicalSpace E] (U : Set E) (c : ι → ℝ)
    (f : E → ι → ℝ) : Prop :=
  (∀ i, 0 < c i) ∧ ∀ t : ℝ, IsClosed {x ∈ U | ∀ i, f x i ≤ t * c i}

theorem isVecLowerSemicontinuous_def {E ι : Type*} [TopologicalSpace E] (U : Set E) (c : ι → ℝ)
    (f : E → ι → ℝ) :
    IsVecLowerSemicontinuous U c f =
      ((∀ i, 0 < c i) ∧ ∀ t : ℝ, IsClosed {x ∈ U | ∀ i, f x i ≤ t * c i}) := rfl

@[simp, grind =]
theorem isVecLowerSemicontinuous_iff {E ι : Type*} [TopologicalSpace E] {U : Set E} {c : ι → ℝ}
    {f : E → ι → ℝ} :
    IsVecLowerSemicontinuous U c f ↔
      (∀ i, 0 < c i) ∧ ∀ t : ℝ, IsClosed {x ∈ U | ∀ i, f x i ≤ t * c i} := Iff.rfl

/-- Shifted $(c, \mathbb{R}^\iota_+)$-lower semicontinuity of `f : E → ι → ℝ` on `U : Set E`
centered at `x₀`: `c > 0` coordinatewise and `{x ∈ U | ∀ i, f x i - f x₀ i ≤ t * c i}` is closed
for every `t : ℝ`. -/
def IsShiftVecLowerSemicontinuousAt {E ι : Type*} [TopologicalSpace E] (U : Set E) (c : ι → ℝ)
    (f : E → ι → ℝ) (x₀ : E) : Prop :=
  (∀ i, 0 < c i) ∧ ∀ t : ℝ, IsClosed {x ∈ U | ∀ i, f x i - f x₀ i ≤ t * c i}

theorem isShiftVecLowerSemicontinuousAt_def {E ι : Type*} [TopologicalSpace E] (U : Set E)
    (c : ι → ℝ) (f : E → ι → ℝ) (x₀ : E) :
    IsShiftVecLowerSemicontinuousAt U c f x₀ =
      ((∀ i, 0 < c i) ∧ ∀ t : ℝ, IsClosed {x ∈ U | ∀ i, f x i - f x₀ i ≤ t * c i}) := rfl

@[simp, grind =]
theorem isShiftVecLowerSemicontinuousAt_iff {E ι : Type*} [TopologicalSpace E] {U : Set E}
    {c : ι → ℝ} {f : E → ι → ℝ} {x₀ : E} :
    IsShiftVecLowerSemicontinuousAt U c f x₀ ↔
      (∀ i, 0 < c i) ∧ ∀ t : ℝ, IsClosed {x ∈ U | ∀ i, f x i - f x₀ i ≤ t * c i} := Iff.rfl

private lemma isClosed_sublevel_of_isClosed_lowerSemicontinuousOn {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU : IsClosed U) {g : E → ℝ} (hg : LowerSemicontinuousOn g U) (r : ℝ) :
    IsClosed {x ∈ U | g x ≤ r} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxU : x ∈ U
  · have hgt : r < g x := not_le.mp fun hle ↦ hx ⟨hxU, hle⟩
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hg x hxU r hgt)
    exact Filter.mem_of_superset hV_nhds
      fun y hyV ⟨hyU, hyle⟩ ↦ not_lt_of_ge hyle (hV_sub ⟨hyV, hyU⟩)
  · exact Filter.mem_of_superset (hU.isOpen_compl.mem_nhds hxU) fun _ hyU ⟨hmem, _⟩ ↦ hyU hmem

/-- If `U` is closed, every coordinate `f · i` is lower semicontinuous on `U`, and `∀ i, 0 < c i`,
then `IsVecLowerSemicontinuous U c f` holds. -/
theorem isVecLowerSemicontinuous_of_isClosed_lowerSemicontinuousOn {E ι : Type*}
    [TopologicalSpace E] {U : Set E} {c : ι → ℝ} {f : E → ι → ℝ} (hU : IsClosed U)
    (hf : ∀ i, LowerSemicontinuousOn (fun x ↦ f x i) U) (hc : ∀ i, 0 < c i) :
    IsVecLowerSemicontinuous U c f := by
  refine ⟨hc, fun t ↦ ?_⟩
  have heq : {x ∈ U | ∀ i, f x i ≤ t * c i} = U ∩ ⋂ i, {x ∈ U | f x i ≤ t * c i} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ ⟨hx, h i⟩⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ (h i).2⟩⟩
  rw [heq]
  exact hU.inter (isClosed_iInter fun i ↦
    isClosed_sublevel_of_isClosed_lowerSemicontinuousOn hU (hf i) (t * c i))

/-- If `U` is closed, every coordinate `f · i` is lower semicontinuous on `U`, and `∀ i, 0 < c i`,
then `IsShiftVecLowerSemicontinuousAt U c f x₀` holds at every `x₀ : E`. -/
theorem isShiftVecLowerSemicontinuousAt_of_isClosed_lowerSemicontinuousOn {E ι : Type*}
    [TopologicalSpace E] {U : Set E} {c : ι → ℝ} {f : E → ι → ℝ} (hU : IsClosed U)
    (hf : ∀ i, LowerSemicontinuousOn (fun x ↦ f x i) U) (hc : ∀ i, 0 < c i) (x₀ : E) :
    IsShiftVecLowerSemicontinuousAt U c f x₀ := by
  refine ⟨hc, fun t ↦ ?_⟩
  have heq : {x ∈ U | ∀ i, f x i - f x₀ i ≤ t * c i} =
      U ∩ ⋂ i, {x ∈ U | f x i ≤ f x₀ i + t * c i} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, sub_le_iff_le_add']
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ ⟨hx, h i⟩⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ (h i).2⟩⟩
  rw [heq]
  exact hU.inter (isClosed_iInter fun i ↦
    isClosed_sublevel_of_isClosed_lowerSemicontinuousOn hU (hf i) (f x₀ i + t * c i))

end Defs

section Principle

/-- **Tammer's vector Ekeland variational principle**: let `E` be a complete normed group (`U ⊆ E`),
`ι` be a finite nonempty index type, `f : E → ι → ℝ` satisfy
`IsShiftVecLowerSemicontinuousAt U c₀ f x₀` and `IsOrthantBddBelow U f`, `0 < ρ`, and `x₀` be
`(ρ • c₀)`-Pareto optimal on `U`. Then there exists `xBar ∈ U` with `‖xBar - x₀‖ ≤ √ρ` such that
for all `x ∈ U \ {xBar}`, neither `f x + ρ • c₀` nor `f x + √ρ * ‖xBar - x‖ • c₀` strongly
dominates `f xBar`. -/
theorem vector_ekeland_of_isShiftVecLowerSemicontinuousAt {E ι : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [Finite ι] [Nonempty ι] {U : Set E} {c₀ : ι → ℝ} {f : E → ι → ℝ}
    {ρ : ℝ} {x₀ : E} (hlsc : IsShiftVecLowerSemicontinuousAt U c₀ f x₀)
    (hbdd : IsOrthantBddBelow U f) (hρ : 0 < ρ)
    (heff : IsEpsEfficient U f (fun i ↦ ρ * c₀ i) x₀) :
    ∃ xBar ∈ U, ‖xBar - x₀‖ ≤ Real.sqrt ρ ∧
      (∀ x ∈ U \ {xBar}, ¬ ∀ i, f x i + ρ * c₀ i < f xBar i) ∧
      (∀ x ∈ U \ {xBar}, ¬ ∀ i, f x i + Real.sqrt ρ * ‖xBar - x‖ * c₀ i < f xBar i) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨hc₀, hclosed⟩ := hlsc
  obtain ⟨yLow, hyLow⟩ := hbdd
  let φ : E → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f x i - f x₀ i) / c₀ i
  have hφ_le_iff : ∀ x : E, ∀ t : ℝ, φ x ≤ t ↔ ∀ i, f x i - f x₀ i ≤ t * c₀ i := fun x t ↦ by
    simp only [φ, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
    exact forall_congr' fun i ↦ div_le_iff₀ (hc₀ i)
  have hφ_x₀ : φ x₀ = 0 := by simp [φ]
  let U₀ : Set E := {x ∈ U | ∀ i, f x i - f x₀ i ≤ 0}
  have hU₀_closed : IsClosed U₀ := by simpa only [zero_mul] using hclosed 0
  have hx₀U₀ : x₀ ∈ U₀ := ⟨heff.mem, fun i ↦ by simp⟩
  have hφ_lsc : LowerSemicontinuousOn φ U₀ := fun x hx a ha ↦ by
    let Ca : Set E := U₀ ∩ {z ∈ U | ∀ i, f z i - f x₀ i ≤ a * c₀ i}
    have hCa_closed : IsClosed Ca := hU₀_closed.inter (hclosed a)
    have hx_not_Ca : x ∉ Ca := fun ⟨_, _, hle⟩ ↦ not_le_of_gt ha ((hφ_le_iff x a).mpr hle)
    filter_upwards [nhdsWithin_le_nhds (hCa_closed.isOpen_compl.mem_nhds hx_not_Ca),
      self_mem_nhdsWithin] with z hz_not hzU₀
    exact not_le.mp fun hle ↦ hz_not ⟨hzU₀, hzU₀.1, (hφ_le_iff z a).mp hle⟩
  let i₀ : ι := Classical.arbitrary ι
  have hφ_bdd : BddBelow (φ '' U₀) := by
    refine ⟨(yLow i₀ - f x₀ i₀) / c₀ i₀, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : (yLow i₀ - f x₀ i₀) / c₀ i₀ ≤ (f z i₀ - f x₀ i₀) / c₀ i₀ :=
      div_le_div_of_nonneg_right (sub_le_sub_right (hyLow z hz.1 i₀) _) (hc₀ i₀).le
    exact h1.trans (Finset.le_sup' (fun i ↦ (f z i - f x₀ i) / c₀ i) (Finset.mem_univ i₀))
  have hweak := heff.isWeakEpsEfficient
  have hmin_U₀ : φ x₀ ≤ sInf (φ '' U₀) + ρ := by
    rw [hφ_x₀]
    have hge : -ρ ≤ sInf (φ '' U₀) := by
      refine le_csInf ⟨φ x₀, mem_image_of_mem φ hx₀U₀⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra hlt; push Not at hlt
      refine hweak.2 ⟨z, hz.1, fun i ↦ ?_⟩
      have hi : (f z i - f x₀ i) / c₀ i < -ρ :=
        (Finset.le_sup' (fun j ↦ (f z j - f x₀ j) / c₀ j) (Finset.mem_univ i)).trans_lt hlt
      linarith [(div_lt_iff₀ (hc₀ i)).mp hi]
    linarith
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  obtain ⟨xBar, hxBarU₀, _, hdist, hstrict⟩ :=
    TauCeti.ekeland_on_isComplete hU₀_closed.isComplete hφ_lsc hφ_bdd hρ hsqrt hx₀U₀ hmin_U₀
  have hxBar_le : ∀ i, f xBar i ≤ f x₀ i := fun i ↦ sub_nonpos.mp (hxBarU₀.2 i)
  refine ⟨xBar, hxBarU₀.1, by simpa only [dist_eq_norm] using hdist, ?_, ?_⟩
  · rintro x ⟨hxU, -⟩ hdom
    exact hweak.2 ⟨x, hxU, fun i ↦ (hdom i).trans_le (hxBar_le i)⟩
  · rintro x ⟨hxU, hx_ne⟩ hdom
    have hxU₀ : x ∈ U₀ := ⟨hxU, fun i ↦ by
      have hnn : 0 ≤ Real.sqrt ρ * ‖xBar - x‖ * c₀ i := by positivity [hc₀ i]
      linarith [hdom i, hxBar_le i]⟩
    have hlt_ek := hstrict x hxU₀ hx_ne
    rw [Real.div_sqrt, dist_eq_norm, norm_sub_rev] at hlt_ek
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ (f x i - f x₀ i) / c₀ i)
    have hφx : φ x = (f x j - f x₀ j) / c₀ j := hj_eq
    have hdom_j : (f x j - f x₀ j) / c₀ j + Real.sqrt ρ * ‖xBar - x‖ <
        (f xBar j - f x₀ j) / c₀ j := by
      rw [lt_div_iff₀ (hc₀ j), add_mul, div_mul_cancel₀ _ (hc₀ j).ne']
      linarith [hdom j]
    have hle_bar : (f xBar j - f x₀ j) / c₀ j ≤ φ xBar :=
      Finset.le_sup' (fun i ↦ (f xBar i - f x₀ i) / c₀ i) (Finset.mem_univ j)
    linarith

/-- Closed lower-semicontinuous specialization of Tammer's vector Ekeland variational principle,
upgrading the conclusions to full `IsWeakEpsEfficient` and perturbed `IsWeaklyEfficient` on `U`. -/
theorem vector_ekeland_of_isClosed_lowerSemicontinuousOn {E ι : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [Finite ι] [Nonempty ι] {U : Set E} {c₀ : ι → ℝ} {f : E → ι → ℝ}
    {ρ : ℝ} {x₀ : E} (hU : IsClosed U)
    (hf : ∀ i, LowerSemicontinuousOn (fun x ↦ f x i) U) (hbdd : IsOrthantBddBelow U f)
    (hc₀ : ∀ i, 0 < c₀ i) (hρ : 0 < ρ)
    (heff : IsEpsEfficient U f (fun i ↦ ρ * c₀ i) x₀) :
    ∃ xBar ∈ U, ‖xBar - x₀‖ ≤ Real.sqrt ρ ∧
      IsWeakEpsEfficient U f (fun i ↦ ρ * c₀ i) xBar ∧
      IsWeaklyEfficient U (fun x i ↦ f x i + Real.sqrt ρ * ‖x - xBar‖ * c₀ i) xBar := by
  obtain ⟨xBar, hxBar, hnorm, h1, h2⟩ :=
    vector_ekeland_of_isShiftVecLowerSemicontinuousAt
      (isShiftVecLowerSemicontinuousAt_of_isClosed_lowerSemicontinuousOn hU hf hc₀ x₀)
      hbdd hρ heff
  have hi₀ : ι := Classical.arbitrary ι
  refine ⟨xBar, hxBar, hnorm, ⟨hxBar, ?_⟩, isWeaklyEfficient_iff.mpr ⟨hxBar, fun x hx hdom ↦ ?_⟩⟩
  · rintro ⟨x, hxU, hlt⟩
    by_cases hxe : x = xBar
    · subst hxe
      linarith [hlt hi₀, mul_pos hρ (hc₀ hi₀)]
    · exact h1 x ⟨hxU, hxe⟩ hlt
  · rw [stronglyDominates_iff] at hdom
    by_cases hxe : x = xBar
    · subst hxe
      have hlt := hdom hi₀
      simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero, lt_self_iff_false] at hlt
    · refine h2 x ⟨hx, hxe⟩ fun i ↦ ?_
      have hi := hdom i
      rwa [norm_sub_rev x xBar, sub_self, norm_zero, mul_zero, zero_mul, add_zero] at hi

/-- Compact continuous specialization of Tammer's vector Ekeland variational principle, discharging
closedness, lower semicontinuity, and $\mathbb{R}^\iota_+$-boundedness below automatically. -/
theorem vector_ekeland_of_isCompact_continuousOn {E ι : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [Finite ι] [Nonempty ι] {U : Set E} {c₀ : ι → ℝ} {f : E → ι → ℝ}
    {ρ : ℝ} {x₀ : E} (hU : IsCompact U) (hf : ∀ i, ContinuousOn (fun x ↦ f x i) U)
    (hc₀ : ∀ i, 0 < c₀ i) (hρ : 0 < ρ)
    (heff : IsEpsEfficient U f (fun i ↦ ρ * c₀ i) x₀) :
    ∃ xBar ∈ U, ‖xBar - x₀‖ ≤ Real.sqrt ρ ∧
      IsWeakEpsEfficient U f (fun i ↦ ρ * c₀ i) xBar ∧
      IsWeaklyEfficient U (fun x i ↦ f x i + Real.sqrt ρ * ‖x - xBar‖ * c₀ i) xBar :=
  vector_ekeland_of_isClosed_lowerSemicontinuousOn hU.isClosed
    (fun i ↦ (hf i).lowerSemicontinuousOn)
    (isOrthantBddBelow_of_isCompact_continuousOn hU hf) hc₀ hρ heff

end Principle

section Counterexample

private lemma euclidean_fin_one_norm (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- **Counterexample to unshifted $(c_0, \mathbb{R}^m_+)$-lower semicontinuity in the vector
Ekeland variational principle**: on `E = EuclideanSpace ℝ (Fin 1)` with `U = Set.univ`,
`c₀ = fun _ ↦ 1`, `ρ = 1 / 4`, and `x₀` at coordinate `1 / 10`, there exists `f : E → Fin 2 → ℝ`
satisfying `IsVecLowerSemicontinuous Set.univ c₀ f`, `IsOrthantBddBelow Set.univ f`, `0 < ρ`,
and `IsEpsEfficient Set.univ f (fun i ↦ ρ * c₀ i) x₀`, yet no `xBar ∈ Set.univ` with
`‖xBar - x₀‖ ≤ √ρ` satisfies the perturbed non-dominance conclusion. -/
theorem not_vector_ekeland_of_isVecLowerSemicontinuous :
    ∃ (c₀ : Fin 2 → ℝ) (f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ) (ρ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      IsVecLowerSemicontinuous Set.univ c₀ f ∧
      IsOrthantBddBelow Set.univ f ∧
      0 < ρ ∧
      IsEpsEfficient Set.univ f (fun i ↦ ρ * c₀ i) x₀ ∧
      ¬ ∃ xBar ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
          ‖xBar - x₀‖ ≤ Real.sqrt ρ ∧
          ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) \ {xBar},
            ¬ ∀ i, f x i + Real.sqrt ρ * ‖xBar - x‖ * c₀ i < f xBar i := by
  classical
  let c₀ : Fin 2 → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x i ↦
    if 0 < x.ofLp 0 then (if i = 0 then x.ofLp 0 else 10 + x.ofLp 0)
    else (if i = 0 then 5 + max (x.ofLp 0) (-5) else 10 + max (x.ofLp 0) (-5))
  let ρ : ℝ := 1 / 4
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf0_nonneg : ∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ f x 0 := fun x ↦ by
    simp only [f, ↓reduceIte]
    split_ifs with hs
    · linarith
    · linarith [le_max_right (x.ofLp 0) (-5)]
  have hf1_ge : ∀ x : EuclideanSpace ℝ (Fin 1), 5 ≤ f x 1 := fun x ↦ by
    simp only [f, h10, ↓reduceIte]
    split_ifs with hs
    · linarith
    · linarith [le_max_right (x.ofLp 0) (-5)]
  refine ⟨c₀, f, ρ, x₀, ?_, ?_, by norm_num [ρ], ?_, ?_⟩
  · refine ⟨fun _ ↦ zero_lt_one, fun t ↦ ?_⟩
    have hset : {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) | ∀ i, f x i ≤ t * c₀ i} =
        {x : EuclideanSpace ℝ (Fin 1) | 10 + max (x.ofLp 0) (-5) ≤ t} := by
      ext x
      simp only [mem_univ, true_and, Set.mem_ofPred_eq, Fin.forall_fin_two, c₀, mul_one, f,
        ↓reduceIte, h10]
      split_ifs with hs
      · rw [max_eq_left (by linarith : (-5 : ℝ) ≤ x.ofLp 0)]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
    rw [hset]
    have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)
    exact isClosed_le (continuous_const.add (hcoord.max continuous_const)) continuous_const
  · refine ⟨fun i ↦ if i = 0 then 0 else 5, fun x _ i ↦ ?_⟩
    fin_cases i
    · exact hf0_nonneg x
    · simpa only [Fin.mk_one, h10, ↓reduceIte] using hf1_ge x
  · refine ⟨mem_univ x₀, ?_⟩
    rintro ⟨x, -, hle, -⟩
    have h0 := hle 0
    dsimp only [c₀, ρ] at h0
    have hfx0 : f x₀ 0 = 1 / 10 := by
      dsimp only [f, x₀]
      norm_num
    linarith [hf0_nonneg x]
  · rintro ⟨xBar, -, hnorm, hndom⟩
    have hsqrt : Real.sqrt ρ = 1 / 2 := by
      rw [show ρ = (1 / 2 : ℝ) ^ 2 by norm_num [ρ], Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hnorm hndom
    have hbar_diff : (xBar - x₀).ofLp 0 = xBar.ofLp 0 - 1 / 10 := rfl
    rw [euclidean_fin_one_norm, hbar_diff] at hnorm
    have hbar_lo : -2 / 5 ≤ xBar.ofLp 0 := by linarith [(abs_le.mp hnorm).1]
    let sBar : ℝ := xBar.ofLp 0
    by_cases hs : 0 < xBar.ofLp 0
    · let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ sBar / 2)
      have hx_val : x.ofLp 0 = sBar / 2 := rfl
      have hx_ne : x ≠ xBar := fun heq ↦ by
        have hv := congr_fun (congr_arg (WithLp.ofLp (p := 2)) heq) 0
        dsimp only [x, sBar] at hv; linarith
      have hdist_x : ‖xBar - x‖ = sBar / 2 := by
        rw [euclidean_fin_one_norm]
        have hd : (xBar - x).ofLp 0 = sBar / 2 := by change sBar - sBar / 2 = sBar / 2; ring
        rw [hd, abs_of_pos (half_pos hs)]
      refine hndom x ⟨mem_univ x, hx_ne⟩ fun i ↦ ?_
      have hx_pos : 0 < sBar / 2 := half_pos hs
      rw [hdist_x]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, f, c₀, hx_val, hx_pos, hs, h10, ↓reduceIte,
          mul_one] <;>
        linarith
    · have hs_le : xBar.ofLp 0 ≤ 0 := not_lt.mp hs
      let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ sBar - 1)
      have hx_ne : x ≠ xBar := fun heq ↦ by
        have hv := congr_fun (congr_arg (WithLp.ofLp (p := 2)) heq) 0
        dsimp only [x, sBar] at hv; linarith
      have hdist_x : ‖xBar - x‖ = 1 := by
        rw [euclidean_fin_one_norm]
        have hd : (xBar - x).ofLp 0 = 1 := by change sBar - (sBar - 1) = 1; ring
        rw [hd]; norm_num
      refine hndom x ⟨mem_univ x, hx_ne⟩ fun i ↦ ?_
      have hx_not_pos : ¬ 0 < x.ofLp 0 := by change ¬ 0 < sBar - 1; linarith
      have hmax_x : max (x.ofLp 0) (-5) = sBar - 1 :=
        max_eq_left (by change -5 ≤ sBar - 1; linarith)
      have hmax_bar : max (xBar.ofLp 0) (-5) = sBar :=
        max_eq_left (by linarith)
      rw [hdist_x]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, f, c₀, hx_not_pos, hs, hmax_x, hmax_bar,
          h10, ↓reduceIte, mul_one] <;>
        linarith

end Counterexample

end VectorEkeland

/-! ### Convex subdifferential, $\varepsilon$-subdifferential, and Clarke subdifferential -/

section NonsmoothSubdifferentials

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hilbert/inner-product convex subdifferential
$\partial f(x) = \{v \in E : \forall y, f(x) + \langle v, y - x \rangle \le f(y)\}$. -/
def convexGradSubdiff (f : E → ℝ) (x : E) : Set E := {v | ∀ y, f x + ⟪v, y - x⟫_ℝ ≤ f y}

theorem convexGradSubdiff_def (f : E → ℝ) (x : E) :
    convexGradSubdiff f x = {v | ∀ y, f x + ⟪v, y - x⟫_ℝ ≤ f y} := rfl

@[simp, grind =]
theorem mem_convexGradSubdiff_iff {f : E → ℝ} {x v : E} :
    v ∈ convexGradSubdiff f x ↔ ∀ y, f x + ⟪v, y - x⟫_ℝ ≤ f y := Iff.rfl

/-- Difference-form characterization $f(y) - f(x) \ge \langle v, y - x \rangle$ of
`convexGradSubdiff`. -/
theorem mem_convexGradSubdiff_iff_le_sub {f : E → ℝ} {x v : E} :
    v ∈ convexGradSubdiff f x ↔ ∀ y, ⟪v, y - x⟫_ℝ ≤ f y - f x := by
  rw [mem_convexGradSubdiff_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact identification of `convexGradSubdiff f x` with `TauCeti.subdifferential (innerₗ E)`. -/
theorem convexGradSubdiff_eq_subdifferential (f : E → ℝ) (x : E) :
    convexGradSubdiff f x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := by
  ext v
  rw [mem_convexGradSubdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- At every point `x : E`, `convexGradSubdiff f x` is closed. -/
theorem isClosed_convexGradSubdiff (f : E → ℝ) (x : E) : IsClosed (convexGradSubdiff f x) := by
  rw [convexGradSubdiff_eq_subdifferential]
  exact TauCeti.isClosed_subdifferential (innerₗ E)
    (fun _ ↦ continuous_const.inner continuous_id) _ x

/-- At every point `x : E`, `convexGradSubdiff f x` is convex. -/
theorem convex_convexGradSubdiff (f : E → ℝ) (x : E) : Convex ℝ (convexGradSubdiff f x) := by
  rw [convexGradSubdiff_eq_subdifferential]
  exact TauCeti.convex_subdifferential (innerₗ E) _ x

/-- For any convex function `f : E → ℝ`, the right-hand difference quotient
`t ↦ (f (x + t • h) - f x) / t` converges as `t → 0⁺` to `TauCeti.rightDirDeriv f x h`. -/
theorem tendsto_rightDirDeriv {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x h : E) :
    Tendsto (fun t : ℝ ↦ (f (x + t • h) - f x) / t) (𝓝[>] 0)
      (𝓝 (TauCeti.rightDirDeriv f x h)) := by
  rw [TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
  exact TauCeti.tendsto_rightDirDerivOn hf (mem_univ x) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩

/-- Directional-derivative recovery of the convex subdifferential: for `f : E → ℝ` convex on
`Set.univ`, `v ∈ convexGradSubdiff f x` if and only if `⟪v, h⟫_ℝ ≤ TauCeti.rightDirDeriv f x h`
for every direction `h : E`. -/
theorem mem_convexGradSubdiff_iff_forall_inner_le_rightDirDeriv {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x v : E} :
    v ∈ convexGradSubdiff f x ↔ ∀ h, ⟪v, h⟫_ℝ ≤ TauCeti.rightDirDeriv f x h := by
  rw [mem_convexGradSubdiff_iff_le_sub]
  constructor
  · intro hv h
    rw [TauCeti.rightDirDeriv_def]
    refine le_csInf ⟨(f (x + (1 : ℝ) • h) - f x) / 1, 1, mem_Ioi.mpr zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    rw [le_div_iff₀ ht]
    have hy := hv (x + t • h)
    rwa [add_sub_cancel_left, inner_smul_right, mul_comm] at hy
  · intro hv y
    have hsec : TauCeti.rightDirDeriv f x (y - x) ≤ (f (x + (1 : ℝ) • (y - x)) - f x) / 1 := by
      rw [TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
      exact TauCeti.rightDirDerivOn_le_secant hf ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one
        (mem_univ _)
    rw [one_smul, add_sub_cancel, div_one] at hsec
    exact (hv (y - x)).trans hsec

/-- Subgradient sum inclusion `∂f(x) + ∂g(x) ⊆ ∂(f + g)(x)` (unconditional). -/
theorem add_subset_convexGradSubdiff_add (f g : E → ℝ) (x : E) :
    convexGradSubdiff f x + convexGradSubdiff g x ⊆ convexGradSubdiff (f + g) x := by
  rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩ y
  have h1 := hv₁ y; have h2 := hv₂ y
  simp only [Pi.add_apply, inner_add_left]
  linarith

/-- For convex `f : E → ℝ` continuous at `x`, the Clarke subdifferential agrees with the convex
subdifferential. -/
theorem clarkeGradSubdiff_eq_convexGradSubdiff_of_continuousAt {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    VariationalAnalysis.clarkeGradSubdiff f x = convexGradSubdiff f x :=
  VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont

/-- Global minimizer criterion via the convex subdifferential: `0 ∈ convexGradSubdiff f x₀` if
and only if `x₀` minimizes `f` globally on `Set.univ`. -/
theorem zero_mem_convexGradSubdiff_iff_isMinOn_univ {f : E → ℝ} {x₀ : E} :
    (0 : E) ∈ convexGradSubdiff f x₀ ↔ IsMinOn f Set.univ x₀ := by
  simp only [mem_convexGradSubdiff_iff, inner_zero_left, add_zero, isMinOn_univ_iff]

/-- The $\varepsilon$-subdifferential of `f : E → ℝ` at `x : E`, consisting of all `v : E` with
`∀ y, f x + ⟪v, y - x⟫_ℝ - ε ≤ f y`. -/
def epsGradSubdiff (ε : ℝ) (f : E → ℝ) (x : E) : Set E :=
  {v | ∀ y, f x + ⟪v, y - x⟫_ℝ - ε ≤ f y}

theorem epsGradSubdiff_def (ε : ℝ) (f : E → ℝ) (x : E) :
    epsGradSubdiff ε f x = {v | ∀ y, f x + ⟪v, y - x⟫_ℝ - ε ≤ f y} := rfl

@[simp, grind =]
theorem mem_epsGradSubdiff_iff {ε : ℝ} {f : E → ℝ} {x v : E} :
    v ∈ epsGradSubdiff ε f x ↔ ∀ y, f x + ⟪v, y - x⟫_ℝ - ε ≤ f y := Iff.rfl

/-- Difference-form characterization $f(y) - f(x) \ge \langle v, y - x \rangle - \varepsilon$ of
`epsGradSubdiff`. -/
theorem mem_epsGradSubdiff_iff_le_sub {ε : ℝ} {f : E → ℝ} {x v : E} :
    v ∈ epsGradSubdiff ε f x ↔ ∀ y, ⟪v, y - x⟫_ℝ - ε ≤ f y - f x := by
  rw [mem_epsGradSubdiff_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any element of `epsGradSubdiff ε f x` forces `0 ≤ ε`. -/
theorem nonneg_of_mem_epsGradSubdiff {ε : ℝ} {f : E → ℝ} {x v : E}
    (hv : v ∈ epsGradSubdiff ε f x) : 0 ≤ ε := by
  have hx := hv x
  simp only [sub_self, inner_zero_right, add_zero] at hx
  linarith

/-- For `ε < 0`, `epsGradSubdiff ε f x` is empty. -/
theorem epsGradSubdiff_eq_empty_of_neg {ε : ℝ} (hε : ε < 0) (f : E → ℝ) (x : E) :
    epsGradSubdiff ε f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hε.not_ge (nonneg_of_mem_epsGradSubdiff hv)

/-- At `ε = 0`, `epsGradSubdiff` coincides with `convexGradSubdiff`. -/
@[simp]
theorem epsGradSubdiff_zero (f : E → ℝ) (x : E) :
    epsGradSubdiff 0 f x = convexGradSubdiff f x := by ext v; simp

abbrev Optimization.approxSubdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ε : ℝ)
    (f : E → EReal) (x : E) : Set F :=
  {v : F | 0 ≤ ε ∧ ∀ y : E, f x + (B (y - x) v : EReal) ≤ f y + (ε : EReal)}

/-- Exact identification of `epsGradSubdiff ε f x` with
`Optimization.approxSubdifferential (innerₗ E)`. -/
theorem epsGradSubdiff_eq_approxSubdifferential (ε : ℝ) (f : E → ℝ) (x : E) :
    epsGradSubdiff ε f x =
      Optimization.approxSubdifferential (innerₗ E) ε (fun z ↦ (f z : EReal)) x := by
  ext v
  simp only [Optimization.approxSubdifferential, Set.mem_ofPred_eq, mem_epsGradSubdiff_iff,
    ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
  refine ⟨fun hv ↦ ⟨nonneg_of_mem_epsGradSubdiff hv, fun y ↦ ?_⟩, fun ⟨_, hv⟩ y ↦ ?_⟩
  · rw [real_inner_comm]; linarith [hv y]
  · have hy := hv y; rw [real_inner_comm] at hy; linarith

/-- At every point `x : E`, `epsGradSubdiff ε f x` is convex. -/
theorem convex_epsGradSubdiff (ε : ℝ) (f : E → ℝ) (x : E) : Convex ℝ (epsGradSubdiff ε f x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab y
  have h1 : a * (f x + ⟪v₁, y - x⟫_ℝ - ε) ≤ a * f y :=
    mul_le_mul_of_nonneg_left (hv₁ y) ha
  have h2 : b * (f x + ⟪v₂, y - x⟫_ℝ - ε) ≤ b * f y :=
    mul_le_mul_of_nonneg_left (hv₂ y) hb
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc f x + (a * ⟪v₁, y - x⟫_ℝ + b * ⟪v₂, y - x⟫_ℝ) - ε
      = (a + b) * (f x - ε) + (a * ⟪v₁, y - x⟫_ℝ + b * ⟪v₂, y - x⟫_ℝ) := by
        rw [hab, one_mul]; ring
    _ = a * (f x + ⟪v₁, y - x⟫_ℝ - ε) + b * (f x + ⟪v₂, y - x⟫_ℝ - ε) := by ring
    _ ≤ a * f y + b * f y := add_le_add h1 h2
    _ = (a + b) * f y := by ring
    _ = f y := by rw [hab, one_mul]

/-- At every point `x : E`, `epsGradSubdiff ε f x` is closed. -/
theorem isClosed_epsGradSubdiff (ε : ℝ) (f : E → ℝ) (x : E) :
    IsClosed (epsGradSubdiff ε f x) := by
  have heq : epsGradSubdiff ε f x = ⋂ y : E, {v : E | f x + ⟪v, y - x⟫_ℝ - ε ≤ f y} := by
    ext v; simp [epsGradSubdiff]
  rw [heq]
  exact isClosed_iInter fun y ↦
    isClosed_le
      ((continuous_const.add (continuous_id.inner continuous_const)).sub continuous_const)
      continuous_const

/-- Monotonicity of `epsGradSubdiff` in the tolerance `ε₁ ≤ ε₂`. -/
theorem epsGradSubdiff_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : E → ℝ) (x : E) :
    epsGradSubdiff ε₁ f x ⊆ epsGradSubdiff ε₂ f x := fun _ hv y ↦ by linarith [hv y]

/-- For `0 ≤ ε`, `convexGradSubdiff f x ⊆ epsGradSubdiff ε f x`. -/
theorem convexGradSubdiff_subset_epsGradSubdiff {ε : ℝ} (hε : 0 ≤ ε) (f : E → ℝ) (x : E) :
    convexGradSubdiff f x ⊆ epsGradSubdiff ε f x := by
  rw [← epsGradSubdiff_zero]; exact epsGradSubdiff_mono hε f x

/-- Approximate sum rule: `v₁ ∈ ∂_{ε₁} f(x)` and `v₂ ∈ ∂_{ε₂} g(x)` imply
`v₁ + v₂ ∈ ∂_{ε₁ + ε₂} (f + g)(x)`. -/
theorem add_mem_epsGradSubdiff_add {ε₁ ε₂ : ℝ} {f g : E → ℝ} {x v₁ v₂ : E}
    (hv₁ : v₁ ∈ epsGradSubdiff ε₁ f x) (hv₂ : v₂ ∈ epsGradSubdiff ε₂ g x) :
    v₁ + v₂ ∈ epsGradSubdiff (ε₁ + ε₂) (f + g) x := fun y ↦ by
  have h1 := hv₁ y; have h2 := hv₂ y
  simp only [Pi.add_apply, inner_add_left]; linarith

/-- Global $\varepsilon$-minimizer characterization: `0 ∈ epsGradSubdiff ε f x₀` if and only if
`f x₀ - ε ≤ f y` for all `y : E`. -/
theorem zero_mem_epsGradSubdiff_iff {ε : ℝ} {f : E → ℝ} {x₀ : E} :
    (0 : E) ∈ epsGradSubdiff ε f x₀ ↔ ∀ y, f x₀ - ε ≤ f y := by
  simp only [mem_epsGradSubdiff_iff, inner_zero_left, add_zero]

/-- Bridge between `0 ∈ epsGradSubdiff ε f x₀` and `TauCeti.IsApproxMin f ε x₀` when `f` is
bounded below. -/
theorem zero_mem_epsGradSubdiff_iff_isApproxMin {ε : ℝ} {f : E → ℝ} {x₀ : E}
    (hbdd : BddBelow (Set.range f)) :
    (0 : E) ∈ epsGradSubdiff ε f x₀ ↔ TauCeti.IsApproxMin f ε x₀ := by
  rw [zero_mem_epsGradSubdiff_iff, TauCeti.isApproxMin_iff, ← sub_le_iff_le_add,
    le_ciInf_iff hbdd]

/-- Real-valued directional-derivative characterization of `VariationalAnalysis.clarkeGradSubdiff`
for a function locally Lipschitz at `x`. -/
theorem mem_clarkeGradSubdiff_iff_forall_inner_le_toReal {f : E → ℝ} {x ξ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    ξ ∈ VariationalAnalysis.clarkeGradSubdiff f x ↔
      ∀ h : E, ⟪ξ, h⟫_ℝ ≤ (VariationalAnalysis.clarkeDirDeriv f x h).toReal := by
  obtain ⟨K, hK⟩ := hf
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  refine forall_congr' fun h ↦ ?_
  conv_lhs => rw [← hK.coe_toReal_clarkeDirDeriv h, EReal.coe_le_coe_iff]

/-- Local uniform boundedness of Clarke subgradients: if `f` is locally Lipschitz at `x₀`, then
there exist `δ > 0` and `K ≥ 0` such that `‖g‖ ≤ K` for every `z ∈ Metric.ball x₀ δ` and every
`g ∈ VariationalAnalysis.clarkeGradSubdiff f z`. -/
theorem exists_ball_norm_le_of_mem_clarkeGradSubdiff {f : E → ℝ} {x₀ : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x₀) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ z ∈ Metric.ball x₀ δ,
      ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff f z, ‖g‖ ≤ K := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hf
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, K, hK0, fun z hz g hg ↦ ?_⟩
  have hlip_z : VariationalAnalysis.IsLocallyLipschitzWithAt K f z :=
    ⟨hK0, Metric.ball x₀ δ, Metric.isOpen_ball.mem_nhds hz,
      fun y hy w hw ↦ hlip y (hball hy) w (hball hw)⟩
  exact hlip_z.norm_le_of_mem_clarkeGradSubdiff hg

end InnerProduct

section CompleteHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space, `convexGradSubdiff f x` is nonempty whenever `f` is convex on
`Set.univ` and continuous at `x`. -/
theorem nonempty_convexGradSubdiff_of_continuousAt {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    (convexGradSubdiff f x).Nonempty := by
  rw [← clarkeGradSubdiff_eq_convexGradSubdiff_of_continuousAt hf hcont]
  exact (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hf
    hcont).nonempty_clarkeGradSubdiff

/-- On a real Hilbert space, `epsGradSubdiff ε f x` is nonempty whenever `0 ≤ ε` and `f` is convex
on `Set.univ` and continuous at `x`. -/
theorem nonempty_epsGradSubdiff_of_continuousAt {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    (epsGradSubdiff ε f x).Nonempty :=
  (nonempty_convexGradSubdiff_of_continuousAt hf hcont).mono
    (convexGradSubdiff_subset_epsGradSubdiff hε f x)

/-- Exact Hilbert-space Moreau–Rockafellar sum rule for finite convex functions continuous at `x`:
`convexGradSubdiff (f + g) x = convexGradSubdiff f x + convexGradSubdiff g x`. -/
theorem convexGradSubdiff_add_of_continuousAt {f g : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (hcf : ContinuousAt f x) (hcg : ContinuousAt g x) :
    convexGradSubdiff (f + g) x = convexGradSubdiff f x + convexGradSubdiff g x := by
  refine Subset.antisymm ?_ (add_subset_convexGradSubdiff_add f g x)
  rw [← clarkeGradSubdiff_eq_convexGradSubdiff_of_continuousAt (hf.add hg) (hcf.add hcg),
    ← clarkeGradSubdiff_eq_convexGradSubdiff_of_continuousAt hf hcf,
    ← clarkeGradSubdiff_eq_convexGradSubdiff_of_continuousAt hg hcg]
  exact VariationalAnalysis.clarkeGradSubdiff_add_subset
    (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hcf)
    (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hcg)

/-- On a real Hilbert space, every globally locally Lipschitz function has nonempty Clarke
subdifferential at every point. -/
theorem nonempty_clarkeGradSubdiff_of_locallyLipschitz {f : E → ℝ} (hf : LocallyLipschitz f)
    (x : E) : (VariationalAnalysis.clarkeGradSubdiff f x).Nonempty :=
  (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hf
    x).nonempty_clarkeGradSubdiff

/-- Global `LocallyLipschitz` Clarke sum inclusion on a real Hilbert space:
`∂°(f + g)(x) ⊆ ∂°f(x) + ∂°g(x)`. -/
theorem clarkeGradSubdiff_add_subset_of_locallyLipschitz {f g : E → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff (f + g) x ⊆
      VariationalAnalysis.clarkeGradSubdiff f x + VariationalAnalysis.clarkeGradSubdiff g x :=
  VariationalAnalysis.clarkeGradSubdiff_add_subset
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hf x)
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hg x)

end CompleteHilbert

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `VariationalAnalysis.clarkeGradSubdiff f x` is compact whenever `f` is
locally Lipschitz at `x`. -/
theorem isCompact_clarkeGradSubdiff_of_isLocallyLipschitzAt {f : E → ℝ} {x : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    IsCompact (VariationalAnalysis.clarkeGradSubdiff f x) :=
  let ⟨_, hK⟩ := hf; hK.isCompact_clarkeGradSubdiff

/-- In finite dimensions, `VariationalAnalysis.clarkeGradSubdiff f x` is compact at every `x` for
any `LocallyLipschitz` function `f`. -/
theorem isCompact_clarkeGradSubdiff_of_locallyLipschitz {f : E → ℝ} (hf : LocallyLipschitz f)
    (x : E) : IsCompact (VariationalAnalysis.clarkeGradSubdiff f x) :=
  isCompact_clarkeGradSubdiff_of_isLocallyLipschitzAt
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hf x)

/-- In finite dimensions, every convex function `f : E → ℝ` (with no separate continuity
assumption) satisfies `VariationalAnalysis.clarkeGradSubdiff f x = convexGradSubdiff f x`. -/
theorem clarkeGradSubdiff_eq_convexGradSubdiff {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff f x = convexGradSubdiff f x :=
  clarkeGradSubdiff_eq_convexGradSubdiff_of_continuousAt hf
    hf.locallyLipschitz.continuous.continuousAt

/-- In finite dimensions, `convexGradSubdiff f x` is nonempty at every `x : E` for any convex
function `f : E → ℝ`. -/
theorem nonempty_convexGradSubdiff {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (convexGradSubdiff f x).Nonempty :=
  nonempty_convexGradSubdiff_of_continuousAt hf hf.locallyLipschitz.continuous.continuousAt

/-- In finite dimensions, `convexGradSubdiff f x` is compact at every `x : E` for any convex
function `f : E → ℝ`. -/
theorem isCompact_convexGradSubdiff {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (convexGradSubdiff f x) := by
  rw [← clarkeGradSubdiff_eq_convexGradSubdiff hf x]
  exact isCompact_clarkeGradSubdiff_of_locallyLipschitz hf.locallyLipschitz x

/-- Exact finite-dimensional convex subdifferential sum rule: for any convex functions
`f, g : E → ℝ`, `convexGradSubdiff (f + g) x = convexGradSubdiff f x + convexGradSubdiff g x`. -/
theorem convexGradSubdiff_add {f g : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) (x : E) :
    convexGradSubdiff (f + g) x = convexGradSubdiff f x + convexGradSubdiff g x :=
  convexGradSubdiff_add_of_continuousAt hf hg
    hf.locallyLipschitz.continuous.continuousAt hg.locallyLipschitz.continuous.continuousAt

/-- In finite dimensions, `epsGradSubdiff ε f x` is nonempty at every `x : E` for any convex
function `f : E → ℝ` and `0 ≤ ε`. -/
theorem nonempty_epsGradSubdiff {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (epsGradSubdiff ε f x).Nonempty :=
  nonempty_epsGradSubdiff_of_continuousAt hε hf hf.locallyLipschitz.continuous.continuousAt

end FiniteDimensional

end NonsmoothSubdifferentials

end Papers.arxiv_1909_00714

end
