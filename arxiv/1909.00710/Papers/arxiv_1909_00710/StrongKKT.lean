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

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Papers.arxiv_1909_00710.WeakOptimality

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Differentiability

/-!
# Section 2: Charnes–Cooper Scalarization and Strong KKT Conditions for Pareto Minimizers

This module formalizes Section 2 of Poonam Kesarwani and Joydeep Dutta,
*Charnes-Cooper Scalarization and Convex Vector Optimization* (`arXiv:1909.00710v1`,
`CC_Saclar.tex`):

- **Charnes–Cooper scalar problem `P(f, X, x₀)` (eq. (2.1))**: constrained feasible set
  `ccFeasibleSet f X x₀ = {x ∈ X | ∀ i, f i x ≤ f i x₀}` (`\hat{X}(x₀)`) and scalar objective
  `ccObj f x = ∑ i, f i x`.
- **Theorem 2.1 (Ehrgott–Wiecek)**: `x₀ ∈ X` is a Pareto minimizer of CVOP if
  and only if `x₀` is an optimal solution of `P(f, X, x₀)` (proved without convexity).
- **Slater failure at Pareto minimizers** (line 122): if `x₀` is a Pareto minimizer, no point
  `x ∈ X` satisfies `∀ i, f i x - f i x₀ < 0`.
- **Strong Abadie-type regularity condition (Definition 2.2, eq. (2.2))**: active constraint
  set `activeConstraints g x₀`, linearized cone `linearizedAbadieCone f g x₀` defined via the
  one-sided directional derivatives `TauCeti.rightDirDeriv`, and `HasStrongAbadie f g x₀`
  equating `posTangentConeAt (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀` with
  `linearizedAbadieCone f g x₀`.
- **Examples 2.3 and 2.4** (lines 133–142): smooth example `(x^2, x)` with `g(x) = -x` at
  `x₀ = 0` (Chandra–Dutta–Lalitha) and nonsmooth example `(x, |x|)` on `ℝ` at `x₀ = 0`, both
  verified to be Pareto minimizers satisfying `HasStrongAbadie`.
- **Theorem 2.5 (Smooth Strong KKT Conditions, eqs. (2.3)–(2.5))**: complete
  necessary and sufficient characterization of Pareto minimizers via strictly positive objective
  weights `λ^*_i > 0` and complementary constraint multipliers `μ^*_j ≥ 0` under smooth convex data
  and `HasStrongAbadie`, following the paper's exact polar-cone proof `(V(x₀))^\circ`.
- **Remark 2.6 (Nonsmooth Necessary Condition, eq. (2.9))**: exact polar-cone formula for
  `linearizedAbadieCone f g x₀` as the closure of the conic hull of subgradients at active indices,
  and the resulting necessary optimality condition `0 ∈ ∑ i, ∂ f_i(x₀) + (V(x₀))^\circ` for
  nonsmooth convex Pareto minimizers under `HasStrongAbadie`.

## Main declarations

- `Papers.arxiv_1909_00710.ccObj`, `Papers.arxiv_1909_00710.ccFeasibleSet`,
  `Papers.arxiv_1909_00710.isParetoMinimizer_iff_isMinOn_ccObj` (Theorem 2.1).
- `Papers.arxiv_1909_00710.not_slater_ccFeasibleSet_of_isEfficient`.
- `Papers.arxiv_1909_00710.activeConstraints`, `Papers.arxiv_1909_00710.linearizedAbadieCone`,
  `Papers.arxiv_1909_00710.HasStrongAbadie`, `Papers.arxiv_1909_00710.polarCone`.
- `Papers.arxiv_1909_00710.example2_3_isEfficient`,
  `Papers.arxiv_1909_00710.example2_3_hasStrongAbadie`,
  `Papers.arxiv_1909_00710.example2_4_isEfficient`,
  `Papers.arxiv_1909_00710.example2_4_hasStrongAbadie`.
- `Papers.arxiv_1909_00710.polarCone_linearizedAbadieCone_smooth` (eq. (2.8)),
  `Papers.arxiv_1909_00710.strong_kkt_necessary_of_isEfficient_hasStrongAbadie`,
  `Papers.arxiv_1909_00710.isEfficient_of_strong_kkt_smooth`,
  `Papers.arxiv_1909_00710.isEfficient_iff_strong_kkt_smooth_of_hasStrongAbadie` (Theorem 2.5).
- `Papers.arxiv_1909_00710.polarCone_linearizedAbadieCone_nonsmooth` (eq. (2.9)),
  `Papers.arxiv_1909_00710.nonsmooth_necessary_of_isEfficient_hasStrongAbadie` (Remark 2.6).

## Source correspondence

Anchored to `CC_Saclar.tex` (`arXiv:1909.00710v1`, Section 2, lines 107–184):

- eq. (2.1): `ccObj`, `ccFeasibleSet`.
- Theorem 2.1: `isParetoMinimizer_iff_isMinOn_ccObj`.
- Definition 2.2 & eq. (2.2) (lines 124–130): `activeConstraints`, `linearizedAbadieCone`,
  `HasStrongAbadie`.
- Example 2.3 (lines 133–138): `example2_3_isEfficient`, `example2_3_hasStrongAbadie`.
- Example 2.4 (lines 139–142): `example2_4_isEfficient`, `example2_4_hasStrongAbadie`.
- Theorem 2.5, eqs. (2.3)–(2.5), eqs. (2.6)–(2.8) (lines 144–173):
  `inner_gradient_nonneg_of_isMinOn_of_mem_posTangentConeAt`,
  `polarCone_linearizedAbadieCone_smooth`,
  `strong_kkt_necessary_of_isEfficient_hasStrongAbadie`, `isEfficient_of_strong_kkt_smooth`,
  `isEfficient_iff_strong_kkt_smooth_of_hasStrongAbadie`.
- Remark 2.6 & eq. (2.9) (lines 175–184):
  `polarCone_linearizedAbadieCone_nonsmooth`,
  `nonsmooth_necessary_of_isEfficient_hasStrongAbadie`.

## Formalization Notes

No statement adjustments were needed in Section 2.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Papers.arxiv_1909_00710

/-! ### Charnes–Cooper Scalarization Problem `P(f, X, x₀)` and Theorem 2.1 -/

section CharnesCooperProblem

variable {U ι : Type*}

/-- The Charnes–Cooper scalar objective `x ↦ ∑ i, f i x` from eq. (2.1). -/
def ccObj [Fintype ι] (f : ι → U → ℝ) (x : U) : ℝ :=
  ∑ i, f i x

/-- Definitional unfolding of `ccObj`. -/
theorem ccObj_def [Fintype ι] (f : ι → U → ℝ) (x : U) :
    ccObj f x = ∑ i, f i x := rfl

/-- Evaluation of `ccObj`. -/
@[simp, grind =]
theorem ccObj_apply [Fintype ι] (f : ι → U → ℝ) (x : U) :
    ccObj f x = ∑ i, f i x := rfl

/-- The Charnes–Cooper restricted feasible set `\hat{X}(x₀) = {x ∈ X | ∀ i, f i x ≤ f i x₀}`
from eq. (2.1) and Definition 2.2. -/
def ccFeasibleSet (f : ι → U → ℝ) (X : Set U) (x₀ : U) : Set U :=
  {x ∈ X | ∀ i, f i x ≤ f i x₀}

/-- Definitional unfolding of `ccFeasibleSet`. -/
theorem ccFeasibleSet_def (f : ι → U → ℝ) (X : Set U) (x₀ : U) :
    ccFeasibleSet f X x₀ = {x ∈ X | ∀ i, f i x ≤ f i x₀} := rfl

/-- Membership characterization for `ccFeasibleSet`. -/
@[simp, grind =]
theorem mem_ccFeasibleSet_iff {f : ι → U → ℝ} {X : Set U} {x₀ x : U} :
    x ∈ ccFeasibleSet f X x₀ ↔ x ∈ X ∧ ∀ i, f i x ≤ f i x₀ := Iff.rfl

/-- `x₀` belongs to `ccFeasibleSet f X x₀` whenever `x₀ ∈ X`. -/
theorem self_mem_ccFeasibleSet {f : ι → U → ℝ} {X : Set U} {x₀ : U} (hx₀ : x₀ ∈ X) :
    x₀ ∈ ccFeasibleSet f X x₀ :=
  ⟨hx₀, fun _ ↦ le_rfl⟩

/-- `ccFeasibleSet f X x₀` is a subset of `X`. -/
theorem ccFeasibleSet_subset {f : ι → U → ℝ} {X : Set U} {x₀ : U} :
    ccFeasibleSet f X x₀ ⊆ X := fun _ hx ↦ hx.1

/-- Monotonicity of `ccFeasibleSet`: if `x₁ ∈ ccFeasibleSet f X x₀`, then
`ccFeasibleSet f X x₁ ⊆ ccFeasibleSet f X x₀`. -/
theorem ccFeasibleSet_subset_of_mem {f : ι → U → ℝ} {X : Set U} {x₀ x₁ : U}
    (hx₁ : x₁ ∈ ccFeasibleSet f X x₀) :
    ccFeasibleSet f X x₁ ⊆ ccFeasibleSet f X x₀ :=
  fun _ hx ↦ ⟨hx.1, fun i ↦ (hx.2 i).trans (hx₁.2 i)⟩

/-- `ccFeasibleSet f X x₀` is convex when `X` is convex and each `f i` is convex on `X`. -/
theorem convex_ccFeasibleSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : ι → E → ℝ} {X : Set E} (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ X (f i)) (x₀ : E) :
    Convex ℝ (ccFeasibleSet f X x₀) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
  calc f i (a • x + b • y)
      ≤ a * f i x + b * f i y := (hf i).2 hx.1 hy.1 ha hb hab
    _ ≤ a * f i x₀ + b * f i x₀ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
        (mul_le_mul_of_nonneg_left (hy.2 i) hb)
    _ = f i x₀ := by rw [← add_mul, hab, one_mul]

/-- `ccFeasibleSet f X x₀` is closed when `X` is closed and each `f i` is lower semicontinuous. -/
theorem isClosed_ccFeasibleSet {E : Type*} [TopologicalSpace E] {f : ι → E → ℝ} {X : Set E}
    (hX : IsClosed X) (hf : ∀ i, LowerSemicontinuous (f i)) (x₀ : E) :
    IsClosed (ccFeasibleSet f X x₀) := by
  have heq : ccFeasibleSet f X x₀ = X ∩ ⋂ i, {x : E | f i x ≤ f i x₀} := by ext x; simp
  rw [heq]
  exact hX.inter (isClosed_iInter fun i ↦ (hf i).isClosed_preimage (f i x₀))

/-- **Theorem 2.1** (Ehrgott–Wiecek): without any convexity assumptions, a point
`x₀ ∈ X` is a Pareto minimizer of the vector optimization problem `(f, X)` if and only if `x₀` is
an optimal solution of the Charnes–Cooper scalar problem `P(f, X, x₀)`. -/
theorem isParetoMinimizer_iff_isMinOn_ccObj [Fintype ι] {f : ι → U → ℝ} {X : Set U} {x₀ : U}
    (hx₀ : x₀ ∈ X) :
    Multiobjective.IsEfficient X (fun x i ↦ f i x) x₀ ↔
      IsMinOn (ccObj f) (ccFeasibleSet f X x₀) x₀ := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  constructor
  · rintro ⟨-, hpareto⟩ x ⟨hxX, hle⟩
    change ∑ i, f i x₀ ≤ ∑ i, f i x
    by_contra hlt
    push Not at hlt
    have hex : ∃ r, f r x < f r x₀ := by
      by_contra hall
      push Not at hall
      have hge : ∑ i, f i x₀ ≤ ∑ i, f i x := Finset.sum_le_sum fun i _ ↦ hall i
      linarith
    obtain ⟨r, hr⟩ := hex
    exact hpareto x hxX hle r hr
  · intro hmin
    refine ⟨hx₀, fun x hxX hle r hr ↦ ?_⟩
    have hsum_le : ∑ i, f i x₀ ≤ ∑ i, f i x := hmin ⟨hxX, hle⟩
    have hsum_lt : ∑ i, f i x < ∑ i, f i x₀ :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨r, Finset.mem_univ r, hr⟩
    linarith

/-- Failure of Slater's condition for `P(f, X, x₀)` at any Pareto minimizer `x₀` (Section 2,
line 122): when `[Nonempty ι]` and `x₀` is a Pareto minimizer, no `x ∈ X` satisfies
`∀ i, f i x - f i x₀ < 0`. -/
theorem not_slater_ccFeasibleSet_of_isEfficient [Nonempty ι] {f : ι → U → ℝ} {X : Set U} {x₀ : U}
    (heff : Multiobjective.IsEfficient X (fun x i ↦ f i x) x₀) :
    ¬ ∃ x ∈ X, ∀ i, f i x - f i x₀ < 0 := by
  rintro ⟨x, hxX, hlt⟩
  have hweak := heff.isWeaklyEfficient
  exact hweak.not_stronglyDominates hxX fun i ↦ sub_neg.1 (hlt i)

end CharnesCooperProblem

/-! ### Active Constraints, Strong Abadie-Type Regularity, and Polar Cones -/

section ActiveConstraints

variable {E : Type*}

/-- Active constraint index set `\mathcal{R}(x₀) = {j | g j x₀ = 0}` from Section 2, line 130. -/
def activeConstraints {κ : Type*} (g : κ → E → ℝ) (x₀ : E) : Set κ :=
  {j : κ | g j x₀ = 0}

/-- Definitional unfolding of `activeConstraints`. -/
theorem activeConstraints_def {κ : Type*} (g : κ → E → ℝ) (x₀ : E) :
    activeConstraints g x₀ = {j : κ | g j x₀ = 0} := rfl

/-- Membership characterization for `activeConstraints`. -/
@[simp, grind =]
theorem mem_activeConstraints_iff {κ : Type*} {g : κ → E → ℝ} {x₀ : E} {j : κ} :
    j ∈ activeConstraints g x₀ ↔ g j x₀ = 0 := Iff.rfl

end ActiveConstraints

section StrongAbadieDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linearized cone `V(x₀)` from Definition 2.2 (eq. (2.2)):
`V(x₀) = {h | (∀ i, f_i'(x₀, h) ≤ 0) ∧ (∀ j ∈ activeConstraints g x₀, g_j'(x₀, h) ≤ 0)}`,
using the one-sided directional derivative `TauCeti.rightDirDeriv`. -/
def linearizedAbadieCone {ι κ : Type*} (f : ι → E → ℝ) (g : κ → E → ℝ) (x₀ : E) : Set E :=
  {h : E | (∀ i, TauCeti.rightDirDeriv (f i) x₀ h ≤ 0) ∧
    (∀ j ∈ activeConstraints g x₀, TauCeti.rightDirDeriv (g j) x₀ h ≤ 0)}

/-- Definitional unfolding of `linearizedAbadieCone`. -/
theorem linearizedAbadieCone_def {ι κ : Type*} (f : ι → E → ℝ) (g : κ → E → ℝ) (x₀ : E) :
    linearizedAbadieCone f g x₀ =
      {h : E | (∀ i, TauCeti.rightDirDeriv (f i) x₀ h ≤ 0) ∧
        (∀ j ∈ activeConstraints g x₀, TauCeti.rightDirDeriv (g j) x₀ h ≤ 0)} := rfl

/-- Membership characterization for `linearizedAbadieCone`. -/
@[simp, grind =]
theorem mem_linearizedAbadieCone_iff {ι κ : Type*} {f : ι → E → ℝ} {g : κ → E → ℝ}
    {x₀ h : E} :
    h ∈ linearizedAbadieCone f g x₀ ↔
      (∀ i, TauCeti.rightDirDeriv (f i) x₀ h ≤ 0) ∧
      (∀ j ∈ activeConstraints g x₀, TauCeti.rightDirDeriv (g j) x₀ h ≤ 0) := Iff.rfl

/-- **Definition 2.2 (Strong Abadie-type regularity condition)**: CVOP with objectives `f` and
inequality constraints `g` satisfies the strong Abadie-type regularity condition at `x₀` if the
Bouligand tangent cone `posTangentConeAt (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀` equals
`linearizedAbadieCone f g x₀`. -/
def HasStrongAbadie {ι κ : Type*} (f : ι → E → ℝ) (g : κ → E → ℝ) (x₀ : E) : Prop :=
  posTangentConeAt (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀ = linearizedAbadieCone f g x₀

/-- Definitional unfolding of `HasStrongAbadie`. -/
theorem hasStrongAbadie_def {ι κ : Type*} (f : ι → E → ℝ) (g : κ → E → ℝ) (x₀ : E) :
    HasStrongAbadie f g x₀ =
      (posTangentConeAt (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀ =
        linearizedAbadieCone f g x₀) := rfl

/-- Logical characterization of `HasStrongAbadie`. -/
@[simp, grind =]
theorem hasStrongAbadie_iff {ι κ : Type*} {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E} :
    HasStrongAbadie f g x₀ ↔
      posTangentConeAt (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀ =
        linearizedAbadieCone f g x₀ := Iff.rfl

/-- The polar cone `K^\circ = {v : E | ∀ d ∈ K, ⟪v, d⟫_ℝ ≤ 0}` of a set `K ⊆ E`. -/
def polarCone (K : Set E) : Set E :=
  {v : E | ∀ d ∈ K, ⟪v, d⟫_ℝ ≤ 0}

/-- Definitional unfolding of `polarCone`. -/
theorem polarCone_def (K : Set E) :
    polarCone K = {v : E | ∀ d ∈ K, ⟪v, d⟫_ℝ ≤ 0} := rfl

/-- Membership characterization for `polarCone`. -/
@[simp, grind =]
theorem mem_polarCone_iff {K : Set E} {v : E} :
    v ∈ polarCone K ↔ ∀ d ∈ K, ⟪v, d⟫_ℝ ≤ 0 := Iff.rfl

/-- `polarCone K` is closed. -/
theorem isClosed_polarCone (K : Set E) : IsClosed (polarCone K) := by
  have heq : polarCone K = ⋂ d ∈ K, {v : E | ⟪v, d⟫_ℝ ≤ 0} := by ext v; simp
  rw [heq]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- `polarCone K` is convex. -/
theorem convex_polarCone (K : Set E) : Convex ℝ (polarCone K) := by
  intro u hu v hv a b ha hb _ d hd
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu d hd))
    (mul_nonpos_of_nonneg_of_nonpos hb (hv d hd))

/-- For a differentiable convex function `f : E → ℝ`, the right directional derivative equals
`⟪gradient f x₀, h⟫_ℝ`. -/
theorem rightDirDeriv_eq_inner_gradient [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x₀ : E} (hd : DifferentiableAt ℝ f x₀) (h : E) :
    TauCeti.rightDirDeriv f x₀ h = ⟪gradient f x₀, h⟫_ℝ := by
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x₀)) x₀ :=
    hd.hasGradientAt
  have hline : HasLineDerivAt ℝ f ⟪gradient f x₀, h⟫_ℝ x₀ h := by
    simpa [InnerProductSpace.toDual_apply_apply] using hfd.hasLineDerivAt h
  have heq := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hf
    (by simp : x₀ ∈ interior (Set.univ : Set E)) hline
  simpa using heq.2

/-- When all `f_i` and active `g_j` are differentiable at `x₀` and convex, `linearizedAbadieCone`
simplifies to the gradient inequality cone. -/
theorem mem_linearizedAbadieCone_iff_gradient [CompleteSpace E] {ι κ : Type*}
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ h : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) x₀)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) x₀) :
    h ∈ linearizedAbadieCone f g x₀ ↔
      (∀ i, ⟪gradient (f i) x₀, h⟫_ℝ ≤ 0) ∧
      (∀ j ∈ activeConstraints g x₀, ⟪gradient (g j) x₀, h⟫_ℝ ≤ 0) := by
  simp only [mem_linearizedAbadieCone_iff,
    rightDirDeriv_eq_inner_gradient (hf _) (hdiff_f _),
    rightDirDeriv_eq_inner_gradient (hg _) (hdiff_g _)]

/-- **Equation (2.6)**: if `x₀ ∈ S` minimizes a differentiable function `F` on `S`, then
`⟪gradient F x₀, d⟫_ℝ ≥ 0` for every tangent vector `d ∈ posTangentConeAt S x₀`. -/
theorem inner_gradient_nonneg_of_isMinOn_of_mem_posTangentConeAt [CompleteSpace E]
    {F : E → ℝ} {S : Set E} {x₀ d : E} (hmin : IsMinOn F S x₀)
    (hdiff : DifferentiableAt ℝ F x₀) (hd : d ∈ posTangentConeAt S x₀) :
    0 ≤ ⟪gradient F x₀, d⟫_ℝ := by
  obtain ⟨t, w, ht_pos, ht_zero, hw_lim, hmem⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.1 hd
  have hdiff_F : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F x₀)) x₀ :=
    hdiff.hasGradientAt
  have hlittle := hdiff_F.isLittleO
  have hlim_zero : Tendsto (fun n ↦ t n • w n) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using ht_zero.smul hw_lim
  have hquot_nonneg : ∀ᶠ n in atTop, 0 ≤ (F (x₀ + t n • w n) - F x₀) / t n :=
    hmem.mono fun n hn ↦ div_nonneg (sub_nonneg.2 (hmin hn)) (ht_pos n).le
  have hquot_lim : Tendsto (fun n ↦ (F (x₀ + t n • w n) - F x₀) / t n) atTop
      (𝓝 ⟪gradient F x₀, d⟫_ℝ) := by
    have hrem : Tendsto (fun n ↦ (F (x₀ + t n • w n) - F x₀ - ⟪gradient F x₀, t n • w n⟫_ℝ) / t n)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [← Filter.eventually_atTop]
      have hbw : ∀ᶠ n in atTop, ‖w n‖ ≤ ‖d‖ + 1 := by
        have hnw : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 ‖d‖) := hw_lim.norm
        exact (hnw.eventually (Iio_mem_nhds (lt_add_one ‖d‖))).mono fun _ hn ↦ hn.le
      have hC_pos : 0 < ‖d‖ + 1 := by positivity
      have ho := hlittle.bound (show (0 : ℝ) < ε / (2 * (‖d‖ + 1)) by positivity)
      have ho_ev : ∀ᶠ n in atTop,
          ‖F (x₀ + t n • w n) - F x₀ - ⟪gradient F x₀, t n • w n⟫_ℝ‖ ≤
            ε / (2 * (‖d‖ + 1)) * ‖t n • w n‖ := by
        have hlim_x₀ : Tendsto (fun n ↦ x₀ + t n • w n) atTop (𝓝 x₀) := by
          simpa only [add_zero] using tendsto_const_nhds.add hlim_zero
        filter_upwards [hlim_x₀.eventually ho] with n hn
        simpa [add_sub_cancel_left, InnerProductSpace.toDual_apply_apply] using hn
      filter_upwards [hbw, ho_ev] with n hwn hbound
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ht_pos n)]
      have hnorm : ‖t n • w n‖ = t n * ‖w n‖ := by
        rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
      rw [Real.norm_eq_abs, hnorm] at hbound
      have hdiv : |F (x₀ + t n • w n) - F x₀ - ⟪gradient F x₀, t n • w n⟫_ℝ| / t n ≤
          ε / (2 * (‖d‖ + 1)) * ‖w n‖ := by
        rw [div_le_iff₀ (ht_pos n)]
        calc |F (x₀ + t n • w n) - F x₀ - ⟪gradient F x₀, t n • w n⟫_ℝ|
            ≤ ε / (2 * (‖d‖ + 1)) * (t n * ‖w n‖) := hbound
          _ = ε / (2 * (‖d‖ + 1)) * ‖w n‖ * t n := by ring
      have hle : ε / (2 * (‖d‖ + 1)) * ‖w n‖ ≤ ε / 2 := by
        calc ε / (2 * (‖d‖ + 1)) * ‖w n‖
            ≤ ε / (2 * (‖d‖ + 1)) * (‖d‖ + 1) := by gcongr
          _ = ε / 2 := by field_simp [hC_pos.ne']
      linarith
    have hlin : Tendsto (fun n ↦ ⟪gradient F x₀, w n⟫_ℝ) atTop (𝓝 ⟪gradient F x₀, d⟫_ℝ) :=
      (continuous_const.inner continuous_id).tendsto d |>.comp hw_lim
    have hadd := hrem.add hlin
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [real_inner_smul_right]
    field_simp [(ht_pos n).ne']
    ring
  exact ge_of_tendsto hquot_lim hquot_nonneg

end StrongAbadieDefs

/-! ### Examples 2.3 and 2.4 -/

section Examples2

private lemma posTangentConeAt_singleton_real (x₀ : ℝ) :
    posTangentConeAt ({x₀} : Set ℝ) x₀ = {0} := by
  ext d
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually, mem_singleton_iff]
  constructor
  · rintro ⟨h, w, hh_pos, _, hw_lim, hmem⟩
    have hw0 : ∀ᶠ n in atTop, w n = 0 := hmem.mono fun n hn ↦ by
      rw [mem_singleton_iff] at hn
      have hmul : h n * w n = 0 := by
        have h1 : x₀ + h n * w n = x₀ := by simpa [smul_eq_mul] using hn
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left (hh_pos n).ne'
    exact tendsto_nhds_unique hw_lim (tendsto_const_nhds.congr' (hw0.mono fun _ h ↦ h.symm))
  · rintro rfl
    exact ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ 0, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ by simp⟩

/-- **Example 2.3** (Chandra–Dutta–Lalitha, lines 133–138): for `f₁(x) = x^2`, `f₂(x) = x`, and
`X = {x ∈ ℝ | -x ≤ 0}`, `x₀ = 0` is a Pareto minimizer. -/
theorem example2_3_isEfficient :
    Multiobjective.IsEfficient (ineqFeasibleSet (fun (_ : Unit) (x : ℝ) ↦ -x))
      (fun (x : ℝ) (i : Fin 2) ↦ if i = 0 then x ^ 2 else x) (0 : ℝ) := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨fun _ ↦ by norm_num, fun x hx hle r hr ↦ ?_⟩
  have hx0 : 0 ≤ x := by have := hx (); linarith
  have hxle0 : x ≤ 0 := by simpa using hle 1
  have hxeq : x = 0 := le_antisymm hxle0 hx0
  subst hxeq
  exact lt_irrefl _ hr

/-- **Example 2.3** (lines 133–138): the smooth bi-objective problem `(x^2, x)` with constraint
`g(x) = -x ≤ 0` satisfies the strong Abadie-type regularity condition at `x₀ = 0`. -/
theorem example2_3_hasStrongAbadie :
    HasStrongAbadie (fun (i : Fin 2) (x : ℝ) ↦ if i = 0 then x ^ 2 else x)
      (fun (_ : Unit) (x : ℝ) ↦ -x) (0 : ℝ) := by
  have hhat : ccFeasibleSet (fun (i : Fin 2) (x : ℝ) ↦ if i = 0 then x ^ 2 else x)
      (ineqFeasibleSet (fun (_ : Unit) (x : ℝ) ↦ -x)) (0 : ℝ) = {0} := by
    ext x
    simp only [mem_ccFeasibleSet_iff, mem_ineqFeasibleSet_iff, mem_singleton_iff,
      Fin.forall_fin_two]
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_true, h1ne, ite_false]
    constructor
    · rintro ⟨hg, -, hx1⟩
      have h0 := hg ()
      linarith
    · rintro rfl
      refine ⟨fun _ ↦ by norm_num, by norm_num, by norm_num⟩
  rw [hasStrongAbadie_iff, hhat, posTangentConeAt_singleton_real]
  ext h
  simp only [mem_singleton_iff, mem_linearizedAbadieCone_iff, mem_activeConstraints_iff,
    Fin.forall_fin_two]
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, h1ne, ite_false]
  have hf0 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := even_two.convexOn_pow
  have hf1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have hconv_neg : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have hdir0 : TauCeti.rightDirDeriv (fun x : ℝ ↦ x ^ 2) 0 h = 0 := by
    have hline : HasLineDerivAt ℝ (fun x : ℝ ↦ x ^ 2) 0 0 h := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
      simpa [HasLineDerivAt] using (hd.hasFDerivAt.hasLineDerivAt h)
    simpa using (TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hf0
      (by simp : (0 : ℝ) ∈ interior (Set.univ : Set ℝ)) hline).2
  have hdir1 : TauCeti.rightDirDeriv (fun x : ℝ ↦ x) 0 h = h := by
    have hline : HasLineDerivAt ℝ (fun x : ℝ ↦ x) h 0 h := by
      have hd : HasDerivAt (fun x : ℝ ↦ x) 1 0 := hasDerivAt_id (0 : ℝ)
      simpa using hd.hasFDerivAt.hasLineDerivAt h
    simpa using (TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hf1
      (by simp : (0 : ℝ) ∈ interior (Set.univ : Set ℝ)) hline).2
  have hdirg : TauCeti.rightDirDeriv (fun x : ℝ ↦ -x) 0 h = -h := by
    have hline : HasLineDerivAt ℝ (fun x : ℝ ↦ -x) (-h) 0 h := by
      have hd : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      simpa using hd.hasFDerivAt.hasLineDerivAt h
    simpa using (TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hconv_neg
      (by simp : (0 : ℝ) ∈ interior (Set.univ : Set ℝ)) hline).2
  constructor
  · rintro rfl
    exact ⟨⟨by simp [hdir0], by simp [hdir1]⟩, fun _ _ ↦ by simp [hdirg]⟩
  · rintro ⟨⟨-, hh1⟩, hhg⟩
    rw [hdir1] at hh1
    have hhg0 := hhg () (by norm_num)
    rw [hdirg] at hhg0
    linarith

/-- **Example 2.4** (lines 139–142): for the nonsmooth bi-objective problem `f₁(x) = x`,
`f₂(x) = |x|` on `X = ℝ`, `x₀ = 0` is a Pareto minimizer. -/
theorem example2_4_isEfficient :
    Multiobjective.IsEfficient (ineqFeasibleSet (fun (j : Empty) (_ : ℝ) ↦ j.elim))
      (fun (x : ℝ) (i : Fin 2) ↦ if i = 0 then x else |x|) (0 : ℝ) := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  refine ⟨fun j ↦ j.elim, fun x _ hle r hr ↦ ?_⟩
  have habs : |x| ≤ 0 := by simpa using hle 1
  have hxeq : x = 0 := abs_nonpos_iff.1 habs
  subst hxeq
  exact lt_irrefl _ hr

/-- **Example 2.4** (lines 139–142): the nonsmooth bi-objective problem `(x, |x|)` on `ℝ`
satisfies the strong Abadie-type regularity condition at `x₀ = 0`. -/
theorem example2_4_hasStrongAbadie :
    HasStrongAbadie (fun (i : Fin 2) (x : ℝ) ↦ if i = 0 then x else |x|)
      (fun (j : Empty) (_ : ℝ) ↦ j.elim) (0 : ℝ) := by
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  have hhat : ccFeasibleSet (fun (i : Fin 2) (x : ℝ) ↦ if i = 0 then x else |x|)
      (ineqFeasibleSet (fun (j : Empty) (_ : ℝ) ↦ j.elim)) (0 : ℝ) = {0} := by
    ext x
    simp only [mem_ccFeasibleSet_iff, mem_ineqFeasibleSet_iff, mem_singleton_iff,
      Fin.forall_fin_two, ite_true, h1ne, ite_false, abs_zero]
    constructor
    · rintro ⟨-, -, habs⟩
      exact abs_nonpos_iff.1 habs
    · rintro rfl
      exact ⟨fun j ↦ j.elim, le_rfl, by norm_num⟩
  rw [hasStrongAbadie_iff, hhat, posTangentConeAt_singleton_real]
  ext h
  simp only [mem_singleton_iff, mem_linearizedAbadieCone_iff, mem_activeConstraints_iff,
    Fin.forall_fin_two, ite_true, h1ne, ite_false]
  have hf1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have hdir0 : TauCeti.rightDirDeriv (fun x : ℝ ↦ x) 0 h = h := by
    have hline : HasLineDerivAt ℝ (fun x : ℝ ↦ x) h 0 h := by
      have hd : HasDerivAt (fun x : ℝ ↦ x) 1 0 := hasDerivAt_id (0 : ℝ)
      simpa using hd.hasFDerivAt.hasLineDerivAt h
    simpa using (TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt hf1
      (by simp : (0 : ℝ) ∈ interior (Set.univ : Set ℝ)) hline).2
  have hdir_abs : TauCeti.rightDirDeriv (fun x : ℝ ↦ |x|) 0 h = |h| := by
    rw [TauCeti.rightDirDeriv_def]
    have hset : ((fun t : ℝ ↦ (|0 + t • h| - |0|) / t) '' Ioi (0 : ℝ)) = {|h|} := by
      ext y
      simp only [zero_add, smul_eq_mul, abs_zero, sub_zero, mem_image, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [abs_mul, abs_of_pos ht, mul_div_cancel_left₀ _ ht.ne']
      · rintro rfl
        exact ⟨1, zero_lt_one, by simp⟩
    rw [hset, csInf_singleton]
  constructor
  · rintro rfl
    exact ⟨⟨by simp [hdir0], by simp [hdir_abs]⟩, fun j ↦ j.elim⟩
  · rintro ⟨⟨-, habs⟩, -⟩
    rw [hdir_abs] at habs
    exact abs_nonpos_iff.1 habs

end Examples2

/-! ### Theorem 2.5: Smooth Strong KKT Conditions via Polar Cones -/

section SmoothStrongKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Equation (2.8)** (Farkas polar-cone identity for smooth convex data):
`(V(x₀))^\circ = {∑ i, λ_i • ∇ f_i(x₀) + ∑ r, μ_r • ∇ g_r(x₀) | λ ≥ 0, μ ≥ 0, μ_r g_r(x₀) = 0}`.
-/
theorem polarCone_linearizedAbadieCone_smooth {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) x₀)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) x₀) :
    polarCone (linearizedAbadieCone f g x₀) =
      {v : E | ∃ (lam : ι → ℝ) (mu : κ → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ r, 0 ≤ mu r) ∧
        (∀ r, mu r * g r x₀ = 0) ∧
        v = (∑ i, lam i • gradient (f i) x₀) + (∑ r, mu r • gradient (g r) x₀)} := by
  classical
  ext v
  simp only [mem_polarCone_iff, mem_linearizedAbadieCone_iff_gradient hf hg hdiff_f hdiff_g,
    Set.mem_ofPred_eq]
  constructor
  · intro hv
    let A := {r : κ // r ∈ activeConstraints g x₀}
    let idx := ι ⊕ A
    let φ : idx → StrongDual ℝ E := fun k ↦
      match k with
      | Sum.inl i => innerSL ℝ (-gradient (f i) x₀)
      | Sum.inr r => innerSL ℝ (-gradient (g r.1) x₀)
    have hfar : ∀ d : E, (∀ k : idx, 0 ≤ φ k d) → 0 ≤ (innerSL ℝ (-v)) d := by
      intro d hd
      have hfd : ∀ i, ⟪gradient (f i) x₀, d⟫_ℝ ≤ 0 := fun i ↦ by
        have h := hd (Sum.inl i)
        simp only [φ, innerSL_apply_apply, inner_neg_left, neg_nonneg] at h
        exact h
      have hgd : ∀ r ∈ activeConstraints g x₀, ⟪gradient (g r) x₀, d⟫_ℝ ≤ 0 := fun r hr ↦ by
        have h := hd (Sum.inr ⟨r, hr⟩)
        simp only [φ, innerSL_apply_apply, inner_neg_left, neg_nonneg] at h
        exact h
      simp only [innerSL_apply_apply, inner_neg_left, neg_nonneg]
      exact hv d ⟨hfd, hgd⟩
    obtain ⟨c, hc_nn, hc_eq⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg φ
      (innerSL ℝ (-v)) hfar
    let lam : ι → ℝ := fun i ↦ c (Sum.inl i)
    let mu : κ → ℝ := fun r ↦ if hr : r ∈ activeConstraints g x₀ then c (Sum.inr ⟨r, hr⟩) else 0
    refine ⟨lam, mu, fun i ↦ hc_nn (Sum.inl i), fun r ↦ ?_, fun r ↦ ?_, ?_⟩
    · dsimp only [mu]; split_ifs with hr
      · exact hc_nn (Sum.inr ⟨r, hr⟩)
      · exact le_rfl
    · dsimp only [mu]; split_ifs with hr
      · rw [mem_activeConstraints_iff.1 hr, mul_zero]
      · exact zero_mul _
    · -- Verify `(∑ lam_i (-∇f_i)) + (∑ mu_r (-∇g_r)) = -v` by testing against arbitrary `d : E`.
      have hvec : (∑ i, lam i • (-gradient (f i) x₀)) +
          (∑ r, mu r • (-gradient (g r) x₀)) = -v := by
        apply ext_inner_right ℝ
        intro d
        have hc_d := DFunLike.congr_fun hc_eq d
        rw [FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type] at hc_d
        have hsum_f : ⟪∑ i, lam i • (-gradient (f i) x₀), d⟫_ℝ =
            ∑ i, (c (Sum.inl i) • φ (Sum.inl i)) d := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [lam, φ, innerSL_apply_apply, real_inner_smul_left]
        have hsum_g : ⟪∑ r, mu r • (-gradient (g r) x₀), d⟫_ℝ =
            ∑ r : A, (c (Sum.inr r) • φ (Sum.inr r)) d := by
          rw [sum_inner]
          rw [← Fintype.sum_subtype_add_sum_subtype (fun r : κ ↦ r ∈ activeConstraints g x₀)
            (fun r ↦ ⟪mu r • (-gradient (g r) x₀), d⟫_ℝ)]
          have hzero : ∑ r : {r : κ // r ∉ activeConstraints g x₀},
              ⟪mu r.1 • (-gradient (g r.1) x₀), d⟫_ℝ = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hmu0 : mu r.1 = 0 := dite_eq_right r.2
            simp [hmu0]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hmu : mu r.1 = c (Sum.inr r) := dite_eq_left r.2
          simp [hmu, φ, innerSL_apply_apply, real_inner_smul_left]
        rw [inner_add_left, hsum_f, hsum_g]
        simpa [innerSL_apply_apply] using hc_d
      have hneg : -((∑ i, lam i • gradient (f i) x₀) + (∑ r, mu r • gradient (g r) x₀)) = -v := by
        rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        simpa [smul_neg] using hvec
      exact (neg_inj.1 hneg).symm
  · rintro ⟨lam, mu, hlam_nn, hmu_nn, hcompl, rfl⟩ d ⟨hfd, hgd⟩
    rw [inner_add_left, sum_inner, sum_inner]
    refine add_nonpos ?_ ?_
    · refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hfd i)
    · refine Finset.sum_nonpos fun r _ ↦ ?_
      rw [real_inner_smul_left]
      by_cases hr : r ∈ activeConstraints g x₀
      · exact mul_nonpos_of_nonneg_of_nonpos (hmu_nn r) (hgd r hr)
      · have hmu0 : mu r = 0 := (mul_eq_zero.1 (hcompl r)).resolve_right hr
        simp [hmu0]

/-- **Theorem 2.5 (Necessary Direction, eqs. (2.3)–(2.5))**: consider smooth convex
CVOP with `X = ineqFeasibleSet g`. If `x₀ ∈ X` is a Pareto minimizer and `HasStrongAbadie f g x₀`
holds, then there exist `λ^* : ι → ℝ` with `∀ i, 0 < λ^* i` and `μ^* : κ → ℝ` with
`∀ r, 0 ≤ μ^* r` such that `∑ i, λ^* i • ∇ f_i(x₀) + ∑ r, μ^* r • ∇ g_r(x₀) = 0` and
`∀ r, μ^* r * g r x₀ = 0`. -/
theorem strong_kkt_necessary_of_isEfficient_hasStrongAbadie {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) x₀)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) x₀)
    (heff : Multiobjective.IsEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) x₀)
    (habadie : HasStrongAbadie f g x₀) :
    ∃ (lamStar : ι → ℝ) (muStar : κ → ℝ),
      (∀ i, 0 < lamStar i) ∧ (∀ r, 0 ≤ muStar r) ∧
      (∑ i, lamStar i • gradient (f i) x₀) + (∑ r, muStar r • gradient (g r) x₀) = 0 ∧
      (∀ r, muStar r * g r x₀ = 0) := by
  have hmin : IsMinOn (ccObj f) (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀ :=
    (isParetoMinimizer_iff_isMinOn_ccObj heff.mem).1 heff
  have hgrad_sum : HasGradientAt (ccObj f) (∑ i, gradient (f i) x₀) x₀ := by
    have h1 : HasFDerivAt (fun x ↦ ∑ i, f i x)
        (∑ i, InnerProductSpace.toDual ℝ E (gradient (f i) x₀)) x₀ :=
      HasFDerivAt.fun_sum fun i _ ↦ (hdiff_f i).hasGradientAt
    have heq_clm : ∑ i, InnerProductSpace.toDual ℝ E (gradient (f i) x₀) =
        InnerProductSpace.toDual ℝ E (∑ i, gradient (f i) x₀) := by
      rw [map_sum]
    rw [heq_clm] at h1
    exact h1
  have hdiff_sum : DifferentiableAt ℝ (ccObj f) x₀ := hgrad_sum.differentiableAt
  have hgrad_eq : gradient (ccObj f) x₀ = ∑ i, gradient (f i) x₀ := hgrad_sum.gradient
  have hmem_polar : -(∑ i, gradient (f i) x₀) ∈ polarCone (linearizedAbadieCone f g x₀) := by
    rw [mem_polarCone_iff]
    intro d hd
    rw [← habadie] at hd
    have hge := inner_gradient_nonneg_of_isMinOn_of_mem_posTangentConeAt hmin hdiff_sum hd
    rw [hgrad_eq] at hge
    rw [inner_neg_left]
    linarith
  rw [polarCone_linearizedAbadieCone_smooth hf hg hdiff_f hdiff_g] at hmem_polar
  obtain ⟨lam, mu, hlam_nn, hmu_nn, hcompl, heq⟩ := hmem_polar
  refine ⟨fun i ↦ lam i + 1, mu, fun i ↦ by linarith [hlam_nn i], hmu_nn, ?_, hcompl⟩
  have hsplit : ∑ i, (lam i + 1) • gradient (f i) x₀ =
      (∑ i, lam i • gradient (f i) x₀) + (∑ i, gradient (f i) x₀) := by
    simp only [add_smul, one_smul, Finset.sum_add_distrib]
  rw [hsplit]
  calc ((∑ i, lam i • gradient (f i) x₀) + (∑ i, gradient (f i) x₀)) +
        (∑ r, mu r • gradient (g r) x₀)
      = (∑ i, gradient (f i) x₀) +
        ((∑ i, lam i • gradient (f i) x₀) + (∑ r, mu r • gradient (g r) x₀)) := by abel
    _ = (∑ i, gradient (f i) x₀) + -(∑ i, gradient (f i) x₀) := by rw [← heq]
    _ = 0 := add_neg_cancel _

/-- **Theorem 2.5 (Sufficient Direction)**: if there exist `λ^*_i > 0` and `μ^*_r ≥ 0` satisfying
the smooth strong KKT conditions (eqs. (2.3)–(2.5)) at `x₀ ∈ X`, then `x₀` is a
Geoffrion proper minimizer, and in particular a Pareto minimizer of CVOP. -/
theorem isEfficient_of_strong_kkt_smooth {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) x₀)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) x₀)
    (hx₀ : x₀ ∈ ineqFeasibleSet g)
    {lamStar : ι → ℝ} {muStar : κ → ℝ}
    (hlam_pos : ∀ i, 0 < lamStar i) (hmu_nn : ∀ r, 0 ≤ muStar r)
    (hstat : (∑ i, lamStar i • gradient (f i) x₀) + (∑ r, muStar r • gradient (g r) x₀) = 0)
    (hcompl : ∀ r, muStar r * g r x₀ = 0) :
    Multiobjective.IsEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) x₀ :=
  (isGeoffrionProperlyEfficient_of_strong_kkt_smooth hf hg hdiff_f hdiff_g hx₀
    hlam_pos hmu_nn hstat hcompl).isEfficient

/-- **Theorem 2.5 (Combined Necessary & Sufficient Characterization)**: under smooth convex data
and the strong Abadie-type regularity condition at `x₀ ∈ X`, `x₀` is a Pareto minimizer of CVOP
if and only if the smooth strong KKT conditions (eqs. (2.3)–(2.5)) hold at `x₀`. -/
theorem isEfficient_iff_strong_kkt_smooth_of_hasStrongAbadie {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) x₀)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) x₀)
    (hx₀ : x₀ ∈ ineqFeasibleSet g) (habadie : HasStrongAbadie f g x₀) :
    Multiobjective.IsEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) x₀ ↔
      ∃ (lamStar : ι → ℝ) (muStar : κ → ℝ),
        (∀ i, 0 < lamStar i) ∧ (∀ r, 0 ≤ muStar r) ∧
        (∑ i, lamStar i • gradient (f i) x₀) + (∑ r, muStar r • gradient (g r) x₀) = 0 ∧
        (∀ r, muStar r * g r x₀ = 0) :=
  ⟨fun heff ↦ strong_kkt_necessary_of_isEfficient_hasStrongAbadie
      hf hg hdiff_f hdiff_g heff habadie,
   fun ⟨_, _, hlam, hmu, hstat, hcompl⟩ ↦
     isEfficient_of_strong_kkt_smooth hf hg hdiff_f hdiff_g hx₀ hlam hmu hstat hcompl⟩

end SmoothStrongKKT

/-! ### Remark 2.6: Nonsmooth Polar Cone Formula and Necessary Condition -/

section NonsmoothConicDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conic combination set appearing inside the closure in eq. (2.9):
`{∑ i, λ_i u_i + ∑ r, μ_r v_r | λ ≥ 0, μ ≥ 0, u_i ∈ ∂ f_i(x₀), v_r ∈ ∂ g_r(x₀), μ_r g_r(x₀) = 0}`.
-/
def nonsmoothConicSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → E → ℝ) (g : κ → E → ℝ) (x₀ : E) : Set E :=
  {w : E | ∃ (lam : ι → ℝ) (mu : κ → ℝ) (u : ι → E) (v : κ → E),
    (∀ i, 0 ≤ lam i) ∧ (∀ r, 0 ≤ mu r) ∧
    (∀ i, u i ∈ subdiff (f i) x₀) ∧ (∀ r, v r ∈ subdiff (g r) x₀) ∧
    (∀ r, mu r * g r x₀ = 0) ∧
    w = (∑ i, lam i • u i) + (∑ r, mu r • v r)}

/-- Definitional unfolding of `nonsmoothConicSet`. -/
theorem nonsmoothConicSet_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → E → ℝ) (g : κ → E → ℝ) (x₀ : E) :
    nonsmoothConicSet f g x₀ =
      {w : E | ∃ (lam : ι → ℝ) (mu : κ → ℝ) (u : ι → E) (v : κ → E),
        (∀ i, 0 ≤ lam i) ∧ (∀ r, 0 ≤ mu r) ∧
        (∀ i, u i ∈ subdiff (f i) x₀) ∧ (∀ r, v r ∈ subdiff (g r) x₀) ∧
        (∀ r, mu r * g r x₀ = 0) ∧
        w = (∑ i, lam i • u i) + (∑ r, mu r • v r)} := rfl

private lemma convex_subdiff {h : E → ℝ} (x₀ : E) : Convex ℝ (subdiff h x₀) := by
  intro u hu v hv a b ha hb hab
  rw [mem_subdiff_iff] at hu hv ⊢
  intro y
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hu y) ha
  have h2 := mul_le_mul_of_nonneg_left (hv y) hb
  calc h x₀ + (a * ⟪u, y - x₀⟫_ℝ + b * ⟪v, y - x₀⟫_ℝ)
      = (a + b) * h x₀ + (a * ⟪u, y - x₀⟫_ℝ + b * ⟪v, y - x₀⟫_ℝ) := by rw [hab, one_mul]
    _ = a * (h x₀ + ⟪u, y - x₀⟫_ℝ) + b * (h x₀ + ⟪v, y - x₀⟫_ℝ) := by ring
    _ ≤ a * h y + b * h y := add_le_add h1 h2
    _ = (a + b) * h y := by ring
    _ = h y := by rw [hab, one_mul]

private lemma smul_mem_nonsmoothConicSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ w : E} {t : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ nonsmoothConicSet f g x₀) : t • w ∈ nonsmoothConicSet f g x₀ := by
  obtain ⟨lam, mu, u, v, hlam, hmu, hu, hv, hcomp, rfl⟩ := hw
  refine ⟨fun i ↦ t * lam i, fun r ↦ t * mu r, u, v, fun i ↦ mul_nonneg ht (hlam i),
    fun r ↦ mul_nonneg ht (hmu r), hu, hv, fun r ↦ by rw [mul_assoc, hcomp r, mul_zero], ?_⟩
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]

private lemma convex_nonsmoothConicSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} (x₀ : E) :
    Convex ℝ (nonsmoothConicSet f g x₀) := by
  rintro _ ⟨lam₁, mu₁, u₁, v₁, hlam₁, hmu₁, hu₁, hv₁, hcomp₁, rfl⟩
    _ ⟨lam₂, mu₂, u₂, v₂, hlam₂, hmu₂, hu₂, hv₂, hcomp₂, rfl⟩ a b ha hb _
  classical
  let lam : ι → ℝ := fun i ↦ a * lam₁ i + b * lam₂ i
  let mu : κ → ℝ := fun r ↦ a * mu₁ r + b * mu₂ r
  let u : ι → E := fun i ↦
    if lam i = 0 then u₁ i else (a * lam₁ i / lam i) • u₁ i + (b * lam₂ i / lam i) • u₂ i
  let v : κ → E := fun r ↦
    if mu r = 0 then v₁ r else (a * mu₁ r / mu r) • v₁ r + (b * mu₂ r / mu r) • v₂ r
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦
    add_nonneg (mul_nonneg ha (hlam₁ i)) (mul_nonneg hb (hlam₂ i))
  have hmu_nn : ∀ r, 0 ≤ mu r := fun r ↦
    add_nonneg (mul_nonneg ha (hmu₁ r)) (mul_nonneg hb (hmu₂ r))
  refine ⟨lam, mu, u, v, hlam_nn, hmu_nn, fun i ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · dsimp only [u]; split_ifs with h0
    · exact hu₁ i
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm h0)
      exact convex_subdiff x₀ (hu₁ i) (hu₂ i)
        (div_nonneg (mul_nonneg ha (hlam₁ i)) hpos.le)
        (div_nonneg (mul_nonneg hb (hlam₂ i)) hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
  · dsimp only [v]; split_ifs with h0
    · exact hv₁ r
    · have hpos : 0 < mu r := lt_of_le_of_ne (hmu_nn r) (Ne.symm h0)
      exact convex_subdiff x₀ (hv₁ r) (hv₂ r)
        (div_nonneg (mul_nonneg ha (hmu₁ r)) hpos.le)
        (div_nonneg (mul_nonneg hb (hmu₂ r)) hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
  · dsimp only [mu]
    calc (a * mu₁ r + b * mu₂ r) * g r x₀
        = a * (mu₁ r * g r x₀) + b * (mu₂ r * g r x₀) := by ring
      _ = 0 := by rw [hcomp₁ r, hcomp₂ r]; ring
  · rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    have hf_eq : (∑ i, a • lam₁ i • u₁ i) + (∑ i, b • lam₂ i • u₂ i) = ∑ i, lam i • u i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [u]; split_ifs with h0
      · have h1 : a * lam₁ i = 0 := by nlinarith [hlam₁ i, hlam₂ i]
        have h2 : b * lam₂ i = 0 := by nlinarith [hlam₁ i, hlam₂ i]
        rw [smul_smul, smul_smul, h1, h2, h0]
        simp
      · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
    have hg_eq : (∑ r, a • mu₁ r • v₁ r) + (∑ r, b • mu₂ r • v₂ r) = ∑ r, mu r • v r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [v]; split_ifs with h0
      · have h1 : a * mu₁ r = 0 := by nlinarith [hmu₁ r, hmu₂ r]
        have h2 : b * mu₂ r = 0 := by nlinarith [hmu₁ r, hmu₂ r]
        rw [smul_smul, smul_smul, h1, h2, h0]
        simp
      · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
    calc ((∑ i, a • lam₁ i • u₁ i) + (∑ r, a • mu₁ r • v₁ r)) +
          ((∑ i, b • lam₂ i • u₂ i) + (∑ r, b • mu₂ r • v₂ r))
        = ((∑ i, a • lam₁ i • u₁ i) + (∑ i, b • lam₂ i • u₂ i)) +
          ((∑ r, a • mu₁ r • v₁ r) + (∑ r, b • mu₂ r • v₂ r)) := by abel
      _ = (∑ i, lam i • u i) + (∑ r, mu r • v r) := by rw [hf_eq, hg_eq]

end NonsmoothConicDef

section NonsmoothRemark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma nonempty_subdiff_of_convex {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) (x₀ : E) :
    (subdiff h x₀).Nonempty := by
  classical
  have hcont : Continuous h := continuousOn_univ.1 (hh.continuousOn isOpen_univ)
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite (S := Set.univ) hh
    (by simp : x₀ ∈ interior (Set.univ : Set E)) hcont.continuousAt
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ?_⟩
  rw [mem_subdiff_iff]
  intro y
  have hℓ' : ∀ z ∈ (Set.univ : Set E), h x₀ + ℓ (z - x₀) ≤ h z := by
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip (mem_univ x₀)).1 hℓ
  simpa [InnerProductSpace.toDual_symm_apply] using hℓ' y (mem_univ y)

private lemma inner_le_rightDirDeriv_of_mem_subdiff {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {x₀ u : E} (hu : u ∈ subdiff h x₀) (d : E) :
    ⟪u, d⟫_ℝ ≤ TauCeti.rightDirDeriv h x₀ d := by
  have hℓ : InnerProductSpace.toDual ℝ E u ∈
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (h z : EReal)) x₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    simpa only [LinearMap.flip_apply, topDualPairing_apply,
      InnerProductSpace.toDual_apply_apply] using (mem_subdiff_iff.1 hu) y
  have hle := (TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hh).1 hℓ d
  simpa [InnerProductSpace.toDual_apply_apply] using hle

private lemma exists_mem_subdiff_inner_eq_rightDirDeriv {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h)
    (x₀ d : E) : ∃ u ∈ subdiff h x₀, ⟪u, d⟫_ℝ = TauCeti.rightDirDeriv h x₀ d := by
  have hcont : Continuous h := continuousOn_univ.1 (hh.continuousOn isOpen_univ)
  have hmax := TauCeti.isGreatest_eval_subdifferential_coe hh (hcont.continuousAt (x := x₀)) d
  obtain ⟨ℓ, hℓ, heval⟩ := hmax.1
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ?_, ?_⟩
  · rw [mem_subdiff_iff]
    intro y
    have h1 := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip h).1 hℓ y
    simpa only [LinearMap.flip_apply, topDualPairing_apply,
      InnerProductSpace.toDual_symm_apply] using h1
  · simpa [InnerProductSpace.toDual_symm_apply] using heval

/-- **Equation (2.9)** (Remark 2.6, bipolar characterization of `(V(x₀))^\circ`):
for convex functions `f_i` and `g_r` on `E`, the polar cone of `linearizedAbadieCone f g x₀` equals
the closure of `nonsmoothConicSet f g x₀`. -/
theorem polarCone_linearizedAbadieCone_nonsmooth {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) :
    polarCone (linearizedAbadieCone f g x₀) = closure (nonsmoothConicSet f g x₀) := by
  have hsub : nonsmoothConicSet f g x₀ ⊆ polarCone (linearizedAbadieCone f g x₀) := by
    rintro _ ⟨lam, mu, u, v, hlam, hmu, hu, hv, hcomp, rfl⟩ d ⟨hfd, hgd⟩
    rw [inner_add_left, sum_inner, sum_inner]
    refine add_nonpos ?_ ?_
    · refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam i)
        ((inner_le_rightDirDeriv_of_mem_subdiff (hf i) (hu i) d).trans (hfd i))
    · refine Finset.sum_nonpos fun r _ ↦ ?_
      rw [real_inner_smul_left]
      by_cases hr : r ∈ activeConstraints g x₀
      · exact mul_nonpos_of_nonneg_of_nonpos (hmu r)
          ((inner_le_rightDirDeriv_of_mem_subdiff (hg r) (hv r) d).trans (hgd r hr))
      · have hmu0 : mu r = 0 := (mul_eq_zero.1 (hcomp r)).resolve_right hr
        simp [hmu0]
  refine Subset.antisymm ?_ (closure_minimal hsub (isClosed_polarCone _))
  intro w hw
  by_contra hnot
  have hconv_cl : Convex ℝ (closure (nonsmoothConicSet f g x₀)) :=
    (convex_nonsmoothConicSet x₀).closure
  obtain ⟨ℓ, s, hℓ_cl, hℓ_w⟩ := geometric_hahn_banach_closed_point hconv_cl isClosed_closure hnot
  let d : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hℓ_eq : ∀ z : E, ℓ z = ⟪z, d⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := z) (y := ℓ)).symm
  have hcone_nonpos : ∀ z ∈ nonsmoothConicSet f g x₀, ⟪z, d⟫_ℝ ≤ 0 := fun z hz ↦ by
    by_contra hpos
    push Not at hpos
    let t : ℝ := (|s| + 1) / ⟪z, d⟫_ℝ
    have ht : 0 < t := div_pos (by positivity) hpos
    have htz : t • z ∈ closure (nonsmoothConicSet f g x₀) :=
      subset_closure (smul_mem_nonsmoothConicSet ht.le hz)
    have hlt := hℓ_cl (t • z) htz
    rw [hℓ_eq, real_inner_smul_left] at hlt
    have hprod : t * ⟪z, d⟫_ℝ = |s| + 1 := by dsimp [t]; field_simp [hpos.ne']
    linarith [le_abs_self s]
  have h0_mem : (0 : E) ∈ nonsmoothConicSet f g x₀ := by
    choose u₀ hu₀ using fun i ↦ nonempty_subdiff_of_convex (hf i) x₀
    choose v₀ hv₀ using fun r ↦ nonempty_subdiff_of_convex (hg r) x₀
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, u₀, v₀, fun _ ↦ le_rfl, fun _ ↦ le_rfl, hu₀, hv₀,
      fun _ ↦ zero_mul _, by simp⟩
  have hs_pos : 0 < s := by
    have h0 := hℓ_cl 0 (subset_closure h0_mem)
    rw [map_zero] at h0
    exact h0
  have hwd_pos : 0 < ⟪w, d⟫_ℝ := by
    rw [hℓ_eq] at hℓ_w
    linarith
  have hd_mem : d ∈ linearizedAbadieCone f g x₀ := by
    choose u₀ hu₀ using fun i ↦ nonempty_subdiff_of_convex (hf i) x₀
    choose v₀ hv₀ using fun r ↦ nonempty_subdiff_of_convex (hg r) x₀
    refine ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨ui, hui, heq⟩ := exists_mem_subdiff_inner_eq_rightDirDeriv (hf i) x₀ d
      rw [← heq]
      classical
      have hui_mem : ui ∈ nonsmoothConicSet f g x₀ := by
        refine ⟨fun j ↦ if j = i then 1 else 0, fun _ ↦ 0, fun j ↦ if j = i then ui else u₀ j, v₀,
          fun j ↦ ?_, fun _ ↦ le_rfl, fun j ↦ ?_, hv₀, fun _ ↦ zero_mul _, ?_⟩
        · dsimp only; split_ifs <;> norm_num
        · dsimp only; split_ifs with hji
          · exact hji ▸ hui
          · exact hu₀ j
        · simp only [zero_smul, Finset.sum_const_zero, add_zero]
          have hsum_single : ∑ j : ι, (if j = i then (1 : ℝ) else 0) •
              (if j = i then ui else u₀ j) = ∑ j : ι, if j = i then ui else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
          rw [hsum_single, Finset.sum_ite_eq']
          simp
      exact hcone_nonpos ui hui_mem
    · obtain ⟨vr, hvr, heq⟩ := exists_mem_subdiff_inner_eq_rightDirDeriv (hg r) x₀ d
      rw [← heq]
      classical
      have hvr_mem : vr ∈ nonsmoothConicSet f g x₀ := by
        refine ⟨fun _ ↦ 0, fun j ↦ if j = r then 1 else 0, u₀, fun j ↦ if j = r then vr else v₀ j,
          fun _ ↦ le_rfl, fun j ↦ ?_, hu₀, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
        · dsimp only; split_ifs <;> norm_num
        · dsimp only; split_ifs with hjr
          · exact hjr ▸ hvr
          · exact hv₀ j
        · dsimp only; split_ifs with hjr
          · rw [hjr, mem_activeConstraints_iff.1 hr, mul_zero]
          · exact zero_mul _
        · simp only [zero_smul, Finset.sum_const_zero, zero_add]
          have hsum_single : ∑ j : κ, (if j = r then (1 : ℝ) else 0) •
              (if j = r then vr else v₀ j) = ∑ j : κ, if j = r then vr else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
          rw [hsum_single, Finset.sum_ite_eq']
          simp
      exact hcone_nonpos vr hvr_mem
  have hle := hw d hd_mem
  linarith

/-- **Remark 2.6 (Nonsmooth Necessary Optimality Condition, lines 180–182)**:
for nonsmooth convex objectives `f_i` and constraints `g_r`, if `x₀ ∈ X` is a Pareto minimizer of
CVOP and the strong Abadie-type regularity condition holds at `x₀`, then
`0 ∈ ∑ i, ∂ f_i(x₀) + (V(x₀))^\circ`. -/
theorem nonsmooth_necessary_of_isEfficient_hasStrongAbadie {ι κ : Type*} [Fintype ι]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {x₀ : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (heff : Multiobjective.IsEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) x₀)
    (habadie : HasStrongAbadie f g x₀) :
    ∃ (u : ι → E) (w : E), (∀ i, u i ∈ subdiff (f i) x₀) ∧
      w ∈ polarCone (linearizedAbadieCone f g x₀) ∧
      (∑ i, u i) + w = 0 := by
  have hX : Convex ℝ (ineqFeasibleSet g) := convex_ineqFeasibleSet hg
  have hXhat : Convex ℝ (ccFeasibleSet f (ineqFeasibleSet g) x₀) :=
    convex_ccFeasibleSet hX (fun i ↦ (hf i).subset (subset_univ _) hX) x₀
  have hmin : IsMinOn (ccObj f) (ccFeasibleSet f (ineqFeasibleSet g) x₀) x₀ :=
    (isParetoMinimizer_iff_isMinOn_ccObj heff.mem).1 heff
  have hcc_conv : ConvexOn ℝ Set.univ (ccObj f) := by
    have haux : ∀ s : Finset ι, ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E))
      | @insert a t ha ih =>
        have heq : (fun z ↦ ∑ i ∈ insert a t, f i z) = (fun z ↦ f a z + ∑ i ∈ t, f i z) := by
          ext z; exact Finset.sum_insert ha
        rw [heq]
        exact (hf a).add ih
    exact haux Finset.univ
  obtain ⟨s, hs, n, hn, hsn⟩ :=
    (isMinOn_iff_zero_mem_subdiff_add_convexNormalCone hcc_conv hXhat).1
      ⟨self_mem_ccFeasibleSet heff.mem, hmin⟩
  have hs_w : s ∈ subdiff (fun z ↦ ∑ i, (1 : ℝ) * f i z) x₀ := by
    simpa [ccObj] using hs
  obtain ⟨u, hu, rfl⟩ := (mem_subdiff_weighted_sum_iff hf (fun _ ↦ zero_le_one)).1 hs_w
  have hn_polar : n ∈ polarCone (linearizedAbadieCone f g x₀) := by
    rw [mem_polarCone_iff]
    intro d hd
    rw [← habadie] at hd
    rw [VariationalAnalysis.convexNormalCone_eq_federerNormalCone hXhat
      (self_mem_ccFeasibleSet heff.mem)] at hn
    exact (Metric.mem_federerNormalCone_iff.1 hn) d hd
  refine ⟨u, n, hu, hn_polar, ?_⟩
  simpa using hsn

end NonsmoothRemark

end Papers.arxiv_1909_00710
