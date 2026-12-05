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
public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Section 1: Convex Vector Optimization, Weak Pareto Optimality, and KKT Conditions

This module formalizes Section 1 of Poonam Kesarwani and Joydeep Dutta,
*Charnes-Cooper Scalarization and Convex Vector Optimization* (`arXiv:1909.00710v1`,
`CC_Saclar.tex`):

- **Convex vector optimization problem (CVOP)** on real inner product spaces (covering
  `EuclideanSpace ℝ (Fin n)`) with convex objectives `f : ι → E → ℝ` and convex feasible set
  `X : Set E`, reusing `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
  `Multiobjective.IsGeoffrionProperlyEfficient`, `Multiobjective.weightedObj`,
  `TauCeti.subdifferential (innerₗ E)`, and `VariationalAnalysis.convexNormalCone`.
- **Weighted-sum scalarization (Proposition 1.1, eq. (1.1))**: characterization of weak Pareto
  minimizers via nonnegative nonzero weights `τ ≠ 0`, together with the sharpness counterexample
  showing that `τ ≠ 0` is required in the forward direction (documented in `README.md` under
  `Formalization Notes`).
- **Subdifferential & normal-cone characterization (eq. (1.2))**: exact
  characterization `0 ∈ ∑ i, τ i • ∂ f_i(x^*) + N_X(x^*)`, plus the differentiable gradient form.
- **Slater normal-cone formula and KKT optimality (Theorem 1.2, eq. (1.3))**: normal cone
  formula for inequality-constrained convex sets `X = {x | ∀ j, g j x ≤ 0}` under the Slater
  condition, and the complete KKT necessary and sufficient characterization of weak Pareto
  minimizers.
- **Geoffrion proper minimizers (Definition 1.3 and strong KKT conditions)**: equivalence with
  `Multiobjective.IsGeoffrionProperlyEfficient` and strong KKT conditions with strictly positive
  weights `τ_i > 0` under Slater's condition (both subdifferential and smooth forms).

## Main declarations

- `Papers.arxiv_1909_00710.ineqFeasibleSet`: convex inequality-constrained feasible set
  `{x | ∀ j, g j x ≤ 0}`.
- `Papers.arxiv_1909_00710.SatisfiesSlater`: Slater strict feasibility
  `∃ xHat, ∀ j, g j xHat < 0`.
- `Papers.arxiv_1909_00710.subdiff`, `Papers.arxiv_1909_00710.mem_subdiff_iff`,
  `Papers.arxiv_1909_00710.subdiff_eq_singleton_gradient`: Euclidean convex subdifferential.
- `Papers.arxiv_1909_00710.isWeaklyEfficient_iff_exists_nonzero_weights_isMinOn`: Proposition 1.1
  (weighted-sum characterization of weak Pareto minimizers, with explicit `τ ≠ 0` guard).
- `Papers.arxiv_1909_00710.not_isWeaklyEfficient_of_zero_weights_counterexample`: counterexample to
  the forward direction of Proposition 1.1 when `τ = 0` is permitted.
- `Papers.arxiv_1909_00710.isWeaklyEfficient_iff_zero_mem_sum_subdiff_add_normalCone`: eq. (1.2).
- `Papers.arxiv_1909_00710.convexNormalCone_ineqFeasibleSet_eq_of_slater`: Slater normal cone
  formula.
- `Papers.arxiv_1909_00710.isWeaklyEfficient_iff_kkt_of_slater`: Theorem 1.2 (KKT characterization).
- `Papers.arxiv_1909_00710.isGeoffrionProperlyEfficient_iff_strong_kkt_of_slater` and
  `Papers.arxiv_1909_00710.isGeoffrionProperlyEfficient_iff_strong_kkt_smooth_of_slater`: strong
  KKT characterization of Geoffrion proper minimizers under Slater's condition.

## Source correspondence

Anchored to `CC_Saclar.tex` (`arXiv:1909.00710v1`, Section 1, lines 44–106):

- Proposition 1.1 & eq. (1.1): `isWeaklyEfficient_iff_exists_nonzero_weights_isMinOn`,
  `not_isWeaklyEfficient_of_zero_weights_counterexample`.
- eq. (1.2): `isWeaklyEfficient_iff_zero_mem_sum_subdiff_add_normalCone`,
  `isWeaklyEfficient_iff_zero_mem_sum_gradient_add_normalCone`.
- eq. (1.3): `ineqFeasibleSet`, `SatisfiesSlater`,
  `convexNormalCone_ineqFeasibleSet_eq_of_slater`.
- Theorem 1.2: `isWeaklyEfficient_iff_kkt_of_slater`,
  `isWeaklyEfficient_iff_kkt_smooth_of_slater`.
- Section 1, Definition 1.3 & Geoffrion strong KKT (lines 93–105):
  `isGeoffrionProperlyEfficient_iff_strong_kkt_of_slater`,
  `isGeoffrionProperlyEfficient_iff_strong_kkt_smooth_of_slater`.

## Formalization Notes

Proposition 1.1 (line 58) states in its forward direction only `τ_i ≥ 0` without explicitly
excluding `τ = 0` (whereas the converse explicitly requires that the `τ_i` are not simultaneously
zero). When `τ = 0`, every feasible point solves `(CP_0)` even if it is not weakly Pareto
efficient, as witnessed by `not_isWeaklyEfficient_of_zero_weights_counterexample`. See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Papers.arxiv_1909_00710

/-! ### Inequality-Constrained Feasible Sets and Slater Condition -/

section InequalitySet

variable {E : Type*}

/-- Convex inequality-constrained feasible set `X = {x | ∀ j, g j x ≤ 0}` from eq. (1.3). -/
def ineqFeasibleSet {ι : Type*} (g : ι → E → ℝ) : Set E :=
  {x : E | ∀ j, g j x ≤ 0}

/-- Definitional unfolding of `ineqFeasibleSet`. -/
theorem ineqFeasibleSet_def {ι : Type*} (g : ι → E → ℝ) :
    ineqFeasibleSet g = {x : E | ∀ j, g j x ≤ 0} := rfl

/-- Membership characterization for `ineqFeasibleSet`. -/
@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {ι : Type*} {g : ι → E → ℝ} {x : E} :
    x ∈ ineqFeasibleSet g ↔ ∀ j, g j x ≤ 0 := Iff.rfl

/-- `ineqFeasibleSet g` is convex when every constraint `g j` is convex on `Set.univ`. -/
theorem convex_ineqFeasibleSet [AddCommMonoid E] [Module ℝ E] {ι : Type*} {g : ι → E → ℝ}
    (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) : Convex ℝ (ineqFeasibleSet g) := by
  intro x hx y hy a b ha hb hab j
  calc g j (a • x + b • y)
      ≤ a * g j x + b * g j y := (hg j).2 (mem_univ x) (mem_univ y) ha hb hab
    _ ≤ a * 0 + b * 0 := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = 0 := by ring

/-- `ineqFeasibleSet g` is closed when every constraint `g j` is continuous. -/
theorem isClosed_ineqFeasibleSet [TopologicalSpace E] {ι : Type*} {g : ι → E → ℝ}
    (hg : ∀ j, Continuous (g j)) : IsClosed (ineqFeasibleSet g) := by
  have heq : ineqFeasibleSet g = ⋂ j, {x : E | g j x ≤ 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le (hg j) continuous_const

/-- Slater constraint qualification: there exists `xHat` with `g j xHat < 0` for every `j`. -/
def SatisfiesSlater {ι : Type*} (g : ι → E → ℝ) : Prop :=
  ∃ xHat : E, ∀ j, g j xHat < 0

/-- Definitional unfolding of `SatisfiesSlater`. -/
theorem satisfiesSlater_def {ι : Type*} (g : ι → E → ℝ) :
    SatisfiesSlater g = (∃ xHat : E, ∀ j, g j xHat < 0) := rfl

/-- Characterization of `SatisfiesSlater`. -/
@[simp, grind =]
theorem satisfiesSlater_iff {ι : Type*} {g : ι → E → ℝ} :
    SatisfiesSlater g ↔ ∃ xHat : E, ∀ j, g j xHat < 0 := Iff.rfl

end InequalitySet

/-! ### Inner-Product Convex Subdifferentials -/

section SubdiffBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex subdifferential `∂ f(x)` of `f : E → ℝ` with respect to the inner product `innerₗ E`. -/
noncomputable def subdiff (f : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `subdiff`. -/
theorem subdiff_def (f : E → ℝ) (x : E) :
    subdiff f x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := rfl

/-- Membership characterization for `subdiff`. -/
@[simp, grind =]
theorem mem_subdiff_iff {f : E → ℝ} {x v : E} :
    v ∈ subdiff f x ↔ ∀ y : E, f x + ⟪v, y - x⟫_ℝ ≤ f y := by
  rw [subdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- A subgradient of `f` at `x` for a global minimizer on `S` corresponds to `-v ∈ N_S(x)`. -/
theorem isMinOn_of_neg_mem_normalCone_of_mem_subdiff {f : E → ℝ} {S : Set E} {x v : E}
    (hv : v ∈ subdiff f x) (hN : -v ∈ VariationalAnalysis.convexNormalCone S x) :
    IsMinOn f S x := by
  intro y hy
  change f x ≤ f y
  have h1 : f x + ⟪v, y - x⟫_ℝ ≤ f y := (mem_subdiff_iff.1 hv) y
  have h2 : ⟪-v, y - x⟫_ℝ ≤ 0 := hN.2 y hy
  rw [inner_neg_left] at h2
  linarith

/-- For a real-valued convex function `f` differentiable at `x`, `subdiff f x = {gradient f x}`. -/
theorem subdiff_eq_singleton_gradient [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : E} (hd : DifferentiableAt ℝ f x) : subdiff f x = {gradient f x} := by
  have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    have heq : {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} = {p : E × ℝ | f p.1 ≤ p.2} := by
      ext p; simp
    rw [heq]
    simpa [Set.univ_prod] using hf.convex_epigraph
  have hdom : ∀ᶠ z in 𝓝 x, (f z : EReal) ≠ ⊤ := Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
  have hnebot : ∀ z, (f z : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  ext v
  simp only [mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have h := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv hdom (by simpa using hd)
    simpa using h.symm
  · subst hv
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hepi hnebot (EReal.coe_ne_top (f x))
      (by simpa using hd)
    simpa [subdiff_def] using hmem

/-- Membership in the subdifferential of a differentiable convex function is equality with the
gradient. -/
theorem mem_subdiff_iff_eq_gradient [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x v : E} (hd : DifferentiableAt ℝ f x) : v ∈ subdiff f x ↔ v = gradient f x := by
  rw [subdiff_eq_singleton_gradient hf hd, mem_singleton_iff]

/-- Scaling a convex function by `c ≥ 0` scales its subdifferential by `c`. -/
theorem smul_mem_subdiff_const_mul {f : E → ℝ} {x v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ subdiff f x) : c • v ∈ subdiff (fun z ↦ c * f z) x := by
  rw [mem_subdiff_iff] at hv ⊢
  intro y
  rw [real_inner_smul_left]
  nlinarith [hv y]

/-- Subdifferential sum inclusion for finite sums of functions. -/
theorem sum_mem_subdiff_sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E} {v : ι → E}
    (hv : ∀ i, v i ∈ subdiff (f i) x) :
    (∑ i, v i) ∈ subdiff (fun z ↦ ∑ i, f i z) x := by
  rw [mem_subdiff_iff]
  intro y
  have h1 : ∀ i, f i x + ⟪v i, y - x⟫_ℝ ≤ f i y := fun i ↦ (mem_subdiff_iff.1 (hv i)) y
  calc (∑ i, f i x) + ⟪∑ i, v i, y - x⟫_ℝ
      = ∑ i, (f i x + ⟪v i, y - x⟫_ℝ) := by
        rw [Finset.sum_add_distrib, sum_inner]
    _ ≤ ∑ i, f i y := Finset.sum_le_sum fun i _ ↦ h1 i

end SubdiffBasic

/-! ### Proposition 1.1: Weighted-Sum Scalarization for Weak Pareto Minimizers -/

section WeightedSumScalarization

variable {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]

/-- **Proposition 1.1** (eq. (1.1)): for a convex vector optimization problem
with convex feasible set `X` and convex objectives `f_i`, a point `x^* ∈ X` is a weak Pareto
minimizer if and only if there exist nonnegative weights `τ : ι → ℝ`, not all zero (`τ ≠ 0`), such
that `x^*` minimizes the weighted sum `∑ i, τ i * f i x` over `X`.

Note: The forward direction explicitly requires `τ ≠ 0` (equivalently `∃ i, 0 < τ i`). See
`not_isWeaklyEfficient_of_zero_weights_counterexample` for why `τ = 0` must be excluded. -/
theorem isWeaklyEfficient_iff_exists_nonzero_weights_isMinOn
    {X : Set E} {f : ι → E → ℝ} {xStar : E}
    (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ X (f i)) :
    Multiobjective.IsWeaklyEfficient X (fun x i ↦ f i x) xStar ↔
      xStar ∈ X ∧ ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧
        IsMinOn (fun x ↦ ∑ i, τ i * f i x) X xStar := by
  rw [Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hX hf]
  refine and_congr_right fun hxStar ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw_nn, hw_sum, hmin⟩
    refine ⟨w, hw_nn, ?_, hmin⟩
    intro hw0
    have : ∑ i : ι, w i = 0 := by simp [hw0]
    linarith
  · rintro ⟨τ, hτ_nn, hτ_ne, hmin⟩
    have hpos_ex : ∃ i₀, 0 < τ i₀ := by
      by_contra hall
      push Not at hall
      apply hτ_ne
      funext i
      exact le_antisymm (hall i) (hτ_nn i)
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    set s : ℝ := ∑ i, τ i
    have hs_pos : 0 < s := Finset.sum_pos' (fun i _ ↦ hτ_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    refine ⟨fun i ↦ s⁻¹ * τ i, fun i ↦ mul_nonneg (inv_nonneg.2 hs_pos.le) (hτ_nn i), ?_, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']
    · intro x hx
      change ∑ i, (s⁻¹ * τ i) * f i xStar ≤ ∑ i, (s⁻¹ * τ i) * f i x
      have hrewrite : ∀ z, ∑ i, (s⁻¹ * τ i) * f i z = s⁻¹ * ∑ i, τ i * f i z := fun z ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hrewrite, hrewrite]
      exact mul_le_mul_of_nonneg_left (hmin hx) (inv_nonneg.2 hs_pos.le)

/-- **Sharpness counterexample for Proposition 1.1 (forward direction)**: if the
non-vanishing hypothesis `τ ≠ 0` is omitted, taking `τ = 0` makes every feasible point minimize
`∑ i, τ i * f i x = 0`, even a point that is not a weak Pareto minimizer. Concrete convex witness
on `X = [0, 1] ⊆ ℝ` with `f_0(x) = f_1(x) = x` at `x^* = 1`. -/
theorem not_isWeaklyEfficient_of_zero_weights_counterexample :
    ∃ (X : Set ℝ) (f : Fin 2 → ℝ → ℝ) (τ : Fin 2 → ℝ) (xStar : ℝ),
      IsClosed X ∧ Convex ℝ X ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
        (∀ i, 0 ≤ τ i) ∧ xStar ∈ X ∧
        IsMinOn (fun x ↦ ∑ i, τ i * f i x) X xStar ∧
        ¬ Multiobjective.IsWeaklyEfficient X (fun x i ↦ f i x) xStar := by
  refine ⟨Set.Icc 0 1, fun _ x ↦ x, fun _ ↦ 0, 1, isClosed_Icc, convex_Icc 0 1,
    fun _ ↦ convexOn_id convex_univ, fun _ ↦ le_rfl, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · intro x _
    simp
  · rw [Multiobjective.isWeaklyEfficient_iff]
    push Not
    intro _
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [Multiobjective.stronglyDominates_iff]
    intro i
    norm_num

end WeightedSumScalarization

/-! ### Subdifferential Calculus and Equation (1.2) -/

section SubdifferentialOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma convexOn_finset_sum_univ {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E))
  | @insert a t ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a t, f i z) = (fun z ↦ f a z + ∑ i ∈ t, f i z) := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℝ E] in
private lemma convex_epigraph_coe {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  have heq : {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} = {p : E × ℝ | f p.1 ≤ p.2} := by
    ext p; simp
  rw [heq]
  simpa [Set.univ_prod] using hf.convex_epigraph

private lemma continuous_of_convexOn_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f :=
  continuousOn_univ.1 (hf.continuousOn isOpen_univ)

private lemma mem_subdiff_add_iff {f g : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) {x v : E} :
    v ∈ subdiff (fun z ↦ f z + g z) x ↔ ∃ u ∈ subdiff f x, ∃ w ∈ subdiff g x, u + w = v := by
  have hcont := continuous_of_convexOn_univ hg
  have hqual : ∃ x₀ : E, (f x₀ : EReal) ≠ ⊤ ∧ (g x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (g w : EReal) ≤ (M : EReal) := by
    refine ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, g x + 1, ?_⟩
    have hlt : ∀ᶠ w in 𝓝 x, g w < g x + 1 :=
      (hcont.tendsto x).eventually (Iio_mem_nhds (lt_add_one (g x)))
    exact hlt.mono fun w hw ↦ EReal.coe_le_coe_iff.2 hw.le
  have hsum := TauCeti.subdifferential_innerₗ_add_eq (f := fun z ↦ (f z : EReal))
    (g := fun z ↦ (g z : EReal)) (convex_epigraph_coe hf) (convex_epigraph_coe hg)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x
  have hfg : (fun z ↦ ((f z + g z : ℝ) : EReal)) =
      (fun z ↦ (f z : EReal)) + (fun z ↦ (g z : EReal)) := by
    ext z; simp [EReal.coe_add]
  rw [subdiff_def, hfg, hsum, Set.mem_add]
  rfl

private lemma mem_subdiff_finset_sum_iff {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) {x v : E} :
    v ∈ subdiff (fun z ↦ ∑ i ∈ s, f i z) x ↔
      ∃ u : ι → E, (∀ i ∈ s, u i ∈ subdiff (f i) x) ∧ ∑ i ∈ s, u i = v := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      exists_const]
    rw [mem_subdiff_iff]
    constructor
    · intro h
      have h1 := h (x + v)
      simp only [zero_add, add_sub_cancel_left] at h1
      exact (real_inner_self_nonpos.1 h1).symm
    · intro hv y
      subst hv
      simp
  | @insert a t ha ih =>
    have hfa : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, ConvexOn ℝ Set.univ (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ t, f i z) :=
      convexOn_finset_sum_univ t hft
    have heq_fn : (fun z ↦ ∑ i ∈ insert a t, f i z) =
        (fun z ↦ f a z + ∑ i ∈ t, f i z) := by
      ext z; exact Finset.sum_insert ha
    rw [heq_fn, mem_subdiff_add_iff hfa hsum_conv]
    constructor
    · rintro ⟨ua, hua, wt, hwt, rfl⟩
      obtain ⟨ut, hut, rfl⟩ := (ih hft).1 hwt
      refine ⟨fun i ↦ if i = a then ua else ut i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hua
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
          simpa [hne] using hut i hit
      · rw [Finset.sum_insert ha]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun i hit ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
        simp [hne]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u a, hu a (Finset.mem_insert_self a t), ∑ i ∈ t, u i, ?_, (Finset.sum_insert ha).symm⟩
      exact (ih hft).2 ⟨u, fun i hi ↦ hu i (Finset.mem_insert_of_mem hi), rfl⟩

/-- Exact subdifferential sum rule for finite nonnegative linear combinations of finite convex
functions on a finite-dimensional real inner product space. -/
theorem mem_subdiff_weighted_sum_iff {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {w : ι → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hw : ∀ i, 0 ≤ w i) {x v : E} :
    v ∈ subdiff (fun z ↦ ∑ i, w i * f i z) x ↔
      ∃ u : ι → E, (∀ i, u i ∈ subdiff (f i) x) ∧ ∑ i, w i • u i = v := by
  have hwf : ∀ i ∈ (Finset.univ : Finset ι), ConvexOn ℝ Set.univ (fun z ↦ w i * f i z) :=
    fun i _ ↦ (hf i).smul (hw i)
  rw [mem_subdiff_finset_sum_iff Finset.univ hwf]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hnonempty : ∀ i, (subdiff (f i) x).Nonempty := fun i ↦ by
      classical
      have hne := TauCeti.nonempty_subdifferential_ite (S := Set.univ) (hf i)
        (by simp : x ∈ interior (Set.univ : Set E))
        (continuous_of_convexOn_univ (hf i)).continuousAt
      obtain ⟨ℓ, hℓ⟩ := hne
      refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ?_⟩
      rw [mem_subdiff_iff]
      intro y
      have hℓ' : ∀ z ∈ (Set.univ : Set E), f i x + ℓ (z - x) ≤ f i z := by
        simpa only [LinearMap.flip_apply, topDualPairing_apply] using
          (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip (mem_univ x)).1 hℓ
      have hval := hℓ' y (mem_univ y)
      simpa [InnerProductSpace.toDual_symm_apply] using hval
    choose u₀ hu₀ using hnonempty
    classical
    refine ⟨fun i ↦ if w i = 0 then u₀ i else (w i)⁻¹ • u i, fun i ↦ ?_, ?_⟩
    · by_cases hwi : w i = 0
      · simp [hwi, hu₀ i]
      · simp only [hwi, ite_false]
        have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
        rw [mem_subdiff_iff]
        intro y
        have hi := (mem_subdiff_iff.1 (hu i (Finset.mem_univ i))) y
        rw [real_inner_smul_left]
        have hmul := mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hpos.le)
        have h1 : (w i)⁻¹ * (w i * f i x + ⟪u i, y - x⟫_ℝ) = f i x + (w i)⁻¹ * ⟪u i, y - x⟫_ℝ := by
          field_simp [hpos.ne']
        have h2 : (w i)⁻¹ * (w i * f i y) = f i y := by field_simp [hpos.ne']
        linarith
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · have hui0 : u i = 0 := by
          have hi := mem_subdiff_iff.1 (hu i (Finset.mem_univ i))
          have h0 := hi (x + u i)
          simp only [hwi, zero_mul, zero_add, add_sub_cancel_left] at h0
          exact real_inner_self_nonpos.1 h0
        simp [hwi, hui0]
      · simp [hwi, smul_smul]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i ↦ w i • u i, fun i _ ↦ smul_mem_subdiff_const_mul (hw i) (hu i), rfl⟩

/-- Constrained convex optimality via `subdiff` and `VariationalAnalysis.convexNormalCone`:
for convex `f : E → ℝ` on `Set.univ` and convex `X : Set E`, `xStar ∈ X` minimizes `f` on `X` if
and only if `0 ∈ subdiff f xStar + convexNormalCone X xStar`. -/
theorem isMinOn_iff_zero_mem_subdiff_add_convexNormalCone {f : E → ℝ} {X : Set E} {xStar : E}
    (hf : ConvexOn ℝ Set.univ f) (hX : Convex ℝ X) :
    (xStar ∈ X ∧ IsMinOn f X xStar) ↔
      (0 : E) ∈ subdiff f xStar + VariationalAnalysis.convexNormalCone X xStar := by
  classical
  have hcont := continuous_of_convexOn_univ hf
  constructor
  · rintro ⟨hxStar, hmin⟩
    let indX : E → EReal := fun z ↦ if z ∈ X then (0 : EReal) else ⊤
    have hindX_epi : Convex ℝ {p : E × ℝ | indX p.1 ≤ (p.2 : EReal)} := by
      have heq : {p : E × ℝ | indX p.1 ≤ (p.2 : EReal)} = X ×ˢ Set.Ici (0 : ℝ) := by
        ext ⟨z, r⟩
        by_cases hz : z ∈ X <;> simp [indX, hz]
      rw [heq]
      exact hX.prod (convex_Ici 0)
    have hqual : ∃ x₀ : E, indX x₀ ≠ ⊤ ∧ (f x₀ : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (f w : EReal) ≤ (M : EReal) := by
      refine ⟨xStar, by simp [indX, hxStar], EReal.coe_ne_top _, f xStar + 1, ?_⟩
      have hlt : ∀ᶠ w in 𝓝 xStar, f w < f xStar + 1 :=
        (hcont.tendsto xStar).eventually (Iio_mem_nhds (lt_add_one (f xStar)))
      exact hlt.mono fun w hw ↦ EReal.coe_le_coe_iff.2 hw.le
    have hsum := TauCeti.subdifferential_innerₗ_add_eq (f := indX) (g := fun z ↦ (f z : EReal))
      hindX_epi (convex_epigraph_coe hf) (fun z ↦ by by_cases hz : z ∈ X <;> simp [indX, hz])
      (fun _ ↦ EReal.coe_ne_bot _) hqual xStar
    have h0_mem : (0 : E) ∈ TauCeti.subdifferential (innerₗ E)
        (indX + fun z ↦ (f z : EReal)) xStar := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨by simp [indX, hxStar], by simp [indX, hxStar], fun y ↦ ?_⟩
      by_cases hy : y ∈ X
      · simp only [Pi.add_apply, indX, hxStar, hy, ite_true, zero_add, innerₗ_apply_apply,
          inner_zero_right, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
        exact hmin hy
      · simp [Pi.add_apply, indX, hy]
    rw [hsum, Set.mem_add] at h0_mem
    obtain ⟨n, hn, v, hv, hnv⟩ := h0_mem
    have hn_cone : n ∈ VariationalAnalysis.convexNormalCone X xStar := by
      refine ⟨hxStar, fun y hy ↦ ?_⟩
      have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hn y
      simp only [indX, hxStar, hy, ite_true, zero_add, EReal.coe_nonpos, innerₗ_apply_apply] at h1
      simpa [real_inner_comm] using h1
    exact ⟨v, hv, n, hn_cone, by dsimp; rw [add_comm]; exact hnv⟩
  · rintro ⟨v, hv, n, hn, hvn⟩
    have hn_eq : n = -v := eq_neg_of_add_eq_zero_right hvn
    exact ⟨hn.1, isMinOn_of_neg_mem_normalCone_of_mem_subdiff hv (hn_eq ▸ hn)⟩

/-- **Equation (1.2)**: `xStar ∈ X` is a weak Pareto minimizer of CVOP if and only if
there exists `0 ≠ τ ∈ ℝ^m_+` such that `0 ∈ ∑ i, τ i • ∂ f_i(xStar) + N_X(xStar)`. -/
theorem isWeaklyEfficient_iff_zero_mem_sum_subdiff_add_normalCone
    {ι : Type*} [Fintype ι] [Nonempty ι] {X : Set E} {f : ι → E → ℝ} {xStar : E}
    (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    Multiobjective.IsWeaklyEfficient X (fun x i ↦ f i x) xStar ↔
      ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧
        ∃ u : ι → E, (∀ i, u i ∈ subdiff (f i) xStar) ∧
          ∃ n ∈ VariationalAnalysis.convexNormalCone X xStar,
            (∑ i, τ i • u i) + n = 0 := by
  rw [isWeaklyEfficient_iff_exists_nonzero_weights_isMinOn hX
    (fun i ↦ (hf i).subset (subset_univ X) hX)]
  constructor
  · rintro ⟨hxStar, τ, hτ_nn, hτ_ne, hmin⟩
    have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, τ i * f i z) :=
      convexOn_finset_sum_univ Finset.univ fun i _ ↦ (hf i).smul (hτ_nn i)
    obtain ⟨v, hv, n, hn, hvn⟩ :=
      (isMinOn_iff_zero_mem_subdiff_add_convexNormalCone hsum_conv hX).1 ⟨hxStar, hmin⟩
    obtain ⟨u, hu, rfl⟩ := (mem_subdiff_weighted_sum_iff hf hτ_nn).1 hv
    exact ⟨τ, hτ_nn, hτ_ne, u, hu, n, hn, hvn⟩
  · rintro ⟨τ, hτ_nn, hτ_ne, u, hu, n, hn, hvn⟩
    have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, τ i * f i z) :=
      convexOn_finset_sum_univ Finset.univ fun i _ ↦ (hf i).smul (hτ_nn i)
    have hv : (∑ i, τ i • u i) ∈ subdiff (fun z ↦ ∑ i, τ i * f i z) xStar :=
      (mem_subdiff_weighted_sum_iff hf hτ_nn).2 ⟨u, hu, rfl⟩
    have hmin := (isMinOn_iff_zero_mem_subdiff_add_convexNormalCone hsum_conv hX).2
      ⟨∑ i, τ i • u i, hv, n, hn, hvn⟩
    exact ⟨hmin.1, τ, hτ_nn, hτ_ne, hmin.2⟩

/-- Smooth specialization of eq. (1.2) when every `f i` is differentiable at `xStar`. -/
theorem isWeaklyEfficient_iff_zero_mem_sum_gradient_add_normalCone
    {ι : Type*} [Fintype ι] [Nonempty ι] {X : Set E} {f : ι → E → ℝ} {xStar : E}
    (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hdiff : ∀ i, DifferentiableAt ℝ (f i) xStar) :
    Multiobjective.IsWeaklyEfficient X (fun x i ↦ f i x) xStar ↔
      ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧
        -(∑ i, τ i • gradient (f i) xStar) ∈ VariationalAnalysis.convexNormalCone X xStar := by
  rw [isWeaklyEfficient_iff_zero_mem_sum_subdiff_add_normalCone hX hf]
  constructor
  · rintro ⟨τ, hτ_nn, hτ_ne, u, hu, n, hn, hvn⟩
    have hu_eq : ∀ i, u i = gradient (f i) xStar := fun i ↦
      (mem_subdiff_iff_eq_gradient (hf i) (hdiff i)).1 (hu i)
    simp only [hu_eq] at hvn
    have hn_eq : n = -(∑ i, τ i • gradient (f i) xStar) := eq_neg_of_add_eq_zero_right hvn
    exact ⟨τ, hτ_nn, hτ_ne, hn_eq ▸ hn⟩
  · rintro ⟨τ, hτ_nn, hτ_ne, hneg⟩
    refine ⟨τ, hτ_nn, hτ_ne, fun i ↦ gradient (f i) xStar,
      fun i ↦ (mem_subdiff_iff_eq_gradient (hf i) (hdiff i)).2 rfl,
      -(∑ i, τ i • gradient (f i) xStar), hneg, add_neg_cancel _⟩

end SubdifferentialOptimality

/-! ### Slater Normal Cone Formula and Theorem 1.2 (KKT Conditions) -/

section SlaterKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slater normal-cone formula** (Section 1, lines 70–76): for `X = {x | ∀ j, g j x ≤ 0}` with
convex constraints `g_j : E → ℝ` satisfying the Slater condition,
`N_X(x^*) = {∑ j, λ_j • ξ_j | λ_j ≥ 0, ξ_j ∈ ∂ g_j(x^*), λ_j * g_j(x^*) = 0}` at every
`x^* ∈ X`. -/
theorem convexNormalCone_ineqFeasibleSet_eq_of_slater {κ : Type*} [Fintype κ]
    {g : κ → E → ℝ} (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hslater : SatisfiesSlater g) {xStar : E} (hxStar : xStar ∈ ineqFeasibleSet g) :
    VariationalAnalysis.convexNormalCone (ineqFeasibleSet g) xStar =
      {v : E | ∃ (lam : κ → ℝ) (ξ : κ → E), (∀ j, 0 ≤ lam j) ∧ (∀ j, ξ j ∈ subdiff (g j) xStar) ∧
        (∀ j, lam j * g j xStar = 0) ∧ v = ∑ j, lam j • ξ j} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · have hX_univ : ineqFeasibleSet g = Set.univ := by
        ext x; simp
      rw [hX_univ, VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff] at hv
      refine ⟨fun j ↦ hκ.elim j, fun j ↦ hκ.elim j, fun j ↦ hκ.elim j, fun j ↦ hκ.elim j,
        fun j ↦ hκ.elim j, ?_⟩
      simp [hv]
    · -- Apply Fan–Glicksberg–Hoffman convex alternative on `Option κ`:
      -- `h (some j) x = g j x` and `h none x = -⟪v, x - xStar⟫`.
      let h : Option κ → E → ℝ := fun o x ↦
        match o with
        | none => -⟪v, x - xStar⟫_ℝ
        | some j => g j x
      have hh_conv : ∀ o, ConvexOn ℝ Set.univ (h o) := fun o ↦ by
        cases o with
        | none =>
          refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
          have hlin : a • x + b • y - xStar = a • (x - xStar) + b • (y - xStar) := by
            have hx : xStar = (a + b) • xStar := by rw [hab, one_smul]
            calc a • x + b • y - xStar
                = a • x + b • y - (a • xStar + b • xStar) := by rw [← add_smul, ← hx]
              _ = a • (x - xStar) + b • (y - xStar) := by
                rw [smul_sub, smul_sub]; abel
          simp only [h, hlin, inner_add_right, real_inner_smul_right, smul_eq_mul]
          linarith
        | some j => exact hg j
      have hinfeas : ¬ ∃ x ∈ (Set.univ : Set E), ∀ o, h o x < 0 := by
        rintro ⟨x, -, hx⟩
        have hxX : x ∈ ineqFeasibleSet g := fun j ↦ (hx (some j)).le
        have hvx : ⟪v, x - xStar⟫_ℝ ≤ 0 := hv.2 x hxX
        have h0 : -⟪v, x - xStar⟫_ℝ < 0 := hx none
        linarith
      obtain ⟨μ, hμ_nn, hμ_sum, hnonneg⟩ :=
        Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt
          convex_univ hh_conv hinfeas
      have hμ_none_pos : 0 < μ none := by
        refine lt_of_le_of_ne (hμ_nn none) fun h0 ↦ ?_
        obtain ⟨xHat, hxHat⟩ := hslater
        have hsum_some : ∑ j : κ, μ (some j) = 1 := by
          rw [Fintype.sum_option] at hμ_sum
          linarith
        have hpos_j : ∃ j₀ : κ, 0 < μ (some j₀) := by
          by_contra hall
          push Not at hall
          have hz : ∑ j : κ, μ (some j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hμ_nn (some j))
          linarith
        obtain ⟨j₀, hj₀⟩ := hpos_j
        have hlt : ∑ j : κ, μ (some j) * g j xHat < 0 := by
          have : ∑ j : κ, μ (some j) * g j xHat < ∑ _j : κ, (0 : ℝ) :=
            Finset.sum_lt_sum
              (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn (some j)) (hxHat j).le)
              ⟨j₀, Finset.mem_univ j₀, mul_neg_of_pos_of_neg hj₀ (hxHat j₀)⟩
          simpa using this
        have hge := hnonneg xHat (mem_univ xHat)
        rw [Fintype.sum_option, ← h0, zero_mul, zero_add] at hge
        linarith
      -- Rescale by `(μ none)⁻¹`: `lam j = μ (some j) / μ none`.
      let lam : κ → ℝ := fun j ↦ μ (some j) / μ none
      have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ div_nonneg (hμ_nn (some j)) hμ_none_pos.le
      have hineq : ∀ x : E, 0 ≤ -⟪v, x - xStar⟫_ℝ + ∑ j, lam j * g j x := fun x ↦ by
        have hge := hnonneg x (mem_univ x)
        rw [Fintype.sum_option] at hge
        have hmul := mul_nonneg (inv_nonneg.2 hμ_none_pos.le) hge
        have hrw : (μ none)⁻¹ * (μ none * -⟪v, x - xStar⟫_ℝ + ∑ j, μ (some j) * g j x) =
            -⟪v, x - xStar⟫_ℝ + ∑ j, lam j * g j x := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hμ_none_pos.ne', one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [lam]; ring
        linarith
      -- Evaluating at `x = xStar` gives complementary slackness.
      have hcompl : ∀ j, lam j * g j xStar = 0 := by
        have hge0 := hineq xStar
        simp only [sub_self, inner_zero_right, neg_zero, zero_add] at hge0
        have hle0 : ∀ j, lam j * g j xStar ≤ 0 :=
          fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (hxStar j)
        intro j
        by_contra hne
        have hlt : lam j * g j xStar < 0 := lt_of_le_of_ne (hle0 j) hne
        have hsum_neg : ∑ i, lam i * g i xStar < 0 := by
          have : ∑ i, lam i * g i xStar < ∑ _i : κ, (0 : ℝ) :=
            Finset.sum_lt_sum (fun i _ ↦ hle0 i) ⟨j, Finset.mem_univ j, hlt⟩
          simpa using this
        linarith
      -- Now `v ∈ subdiff (fun x ↦ ∑ j, lam j * g j x) xStar`.
      have hv_sub : v ∈ subdiff (fun x ↦ ∑ j, lam j * g j x) xStar := by
        rw [mem_subdiff_iff]
        intro y
        have hsum0 : ∑ j, lam j * g j xStar = 0 := Finset.sum_eq_zero fun j _ ↦ hcompl j
        have hy := hineq y
        linarith
      obtain ⟨ξ, hξ, hsum_eq⟩ := (mem_subdiff_weighted_sum_iff hg hlam_nn).1 hv_sub
      exact ⟨lam, ξ, hlam_nn, hξ, hcompl, hsum_eq.symm⟩
  · rintro ⟨lam, ξ, hlam_nn, hξ, hcompl, rfl⟩
    refine ⟨hxStar, fun y hy ↦ ?_⟩
    rw [sum_inner]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [real_inner_smul_left]
    have hj : g j xStar + ⟪ξ j, y - xStar⟫_ℝ ≤ g j y := (mem_subdiff_iff.1 (hξ j)) y
    have hyj : g j y ≤ 0 := hy j
    have hmul : lam j * (g j xStar + ⟪ξ j, y - xStar⟫_ℝ) ≤ lam j * 0 :=
      mul_le_mul_of_nonneg_left (by linarith) (hlam_nn j)
    linarith [hcompl j]

/-- **Theorem 1.2**: consider CVOP with `X = {x | ∀ j, g j x ≤ 0}` described by eq. (1.3) where
each `f_i` and `g_j` is convex on `E`, and suppose the Slater condition holds. Then `x^* ∈ X` is a
weak Pareto minimizer of CVOP if and only if there exist `τ ∈ ℝ^m_+` with `τ ≠ 0` and `λ ∈ ℝ^k_+`
such that:
- `(i)` `0 ∈ ∑ i, τ_i • ∂ f_i(x^*) + ∑ j, λ_j • ∂ g_j(x^*)`,
- `(ii)` `λ_j * g_j(x^*) = 0` for all `j`. -/
theorem isWeaklyEfficient_iff_kkt_of_slater {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {xStar : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hslater : SatisfiesSlater g) (hxStar : xStar ∈ ineqFeasibleSet g) :
    Multiobjective.IsWeaklyEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) xStar ↔
      ∃ (τ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧ (∀ j, 0 ≤ lam j) ∧
        (∃ (u : ι → E) (ξ : κ → E),
          (∀ i, u i ∈ subdiff (f i) xStar) ∧ (∀ j, ξ j ∈ subdiff (g j) xStar) ∧
          (∑ i, τ i • u i) + (∑ j, lam j • ξ j) = 0) ∧
        (∀ j, lam j * g j xStar = 0) := by
  rw [isWeaklyEfficient_iff_zero_mem_sum_subdiff_add_normalCone (convex_ineqFeasibleSet hg) hf]
  constructor
  · rintro ⟨τ, hτ_nn, hτ_ne, u, hu, n, hn, hvn⟩
    rw [convexNormalCone_ineqFeasibleSet_eq_of_slater hg hslater hxStar] at hn
    obtain ⟨lam, ξ, hlam_nn, hξ, hcompl, rfl⟩ := hn
    exact ⟨τ, lam, hτ_nn, hτ_ne, hlam_nn, ⟨u, ξ, hu, hξ, hvn⟩, hcompl⟩
  · rintro ⟨τ, lam, hτ_nn, hτ_ne, hlam_nn, ⟨u, ξ, hu, hξ, hsum⟩, hcompl⟩
    refine ⟨τ, hτ_nn, hτ_ne, u, hu, ∑ j, lam j • ξ j, ?_, hsum⟩
    rw [convexNormalCone_ineqFeasibleSet_eq_of_slater hg hslater hxStar]
    exact ⟨lam, ξ, hlam_nn, hξ, hcompl, rfl⟩

/-- Smooth specialization of Theorem 1.2 when every `f_i` and `g_j` is differentiable at
`xStar`. -/
theorem isWeaklyEfficient_iff_kkt_smooth_of_slater {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {f : ι → E → ℝ} {g : κ → E → ℝ} {xStar : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) xStar)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) xStar)
    (hslater : SatisfiesSlater g) (hxStar : xStar ∈ ineqFeasibleSet g) :
    Multiobjective.IsWeaklyEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) xStar ↔
      ∃ (τ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ τ i) ∧ τ ≠ 0 ∧ (∀ j, 0 ≤ lam j) ∧
        (∑ i, τ i • gradient (f i) xStar) + (∑ j, lam j • gradient (g j) xStar) = 0 ∧
        (∀ j, lam j * g j xStar = 0) := by
  rw [isWeaklyEfficient_iff_kkt_of_slater hf hg hslater hxStar]
  refine exists_congr fun τ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨u, ξ, hu, hξ, hsum⟩
    have hu_eq : ∀ i, u i = gradient (f i) xStar :=
      fun i ↦ (mem_subdiff_iff_eq_gradient (hf i) (hdiff_f i)).1 (hu i)
    have hξ_eq : ∀ j, ξ j = gradient (g j) xStar :=
      fun j ↦ (mem_subdiff_iff_eq_gradient (hg j) (hdiff_g j)).1 (hξ j)
    simpa only [hu_eq, hξ_eq] using hsum
  · intro hsum
    exact ⟨fun i ↦ gradient (f i) xStar, fun j ↦ gradient (g j) xStar,
      fun i ↦ (mem_subdiff_iff_eq_gradient (hf i) (hdiff_f i)).2 rfl,
      fun j ↦ (mem_subdiff_iff_eq_gradient (hg j) (hdiff_g j)).2 rfl, hsum⟩

/-! ### Geoffrion Proper Minimizers and Strong KKT Conditions (Section 1, lines 93–105) -/

/-- **Strong KKT characterization of Geoffrion proper minimizers under Slater's condition**
(Section 1, Definition 1.3 and lines 99–105): for convex `f_i` and `g_j` satisfying Slater's
condition, `x^* ∈ X` is a Geoffrion proper minimizer of CVOP if and only if there exist strictly
positive weights `τ_i > 0` and multipliers `λ_j ≥ 0` satisfying the subdifferential strong KKT
conditions. -/
theorem isGeoffrionProperlyEfficient_iff_strong_kkt_of_slater {ι κ : Type*} [Fintype ι]
    [Fintype κ] {f : ι → E → ℝ} {g : κ → E → ℝ} {xStar : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hslater : SatisfiesSlater g) (hxStar : xStar ∈ ineqFeasibleSet g) :
    Multiobjective.IsGeoffrionProperlyEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) xStar ↔
      ∃ (τ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 < τ i) ∧ (∀ j, 0 ≤ lam j) ∧
        (∃ (u : ι → E) (ξ : κ → E),
          (∀ i, u i ∈ subdiff (f i) xStar) ∧ (∀ j, ξ j ∈ subdiff (g j) xStar) ∧
          (∑ i, τ i • u i) + (∑ j, lam j • ξ j) = 0) ∧
        (∀ j, lam j * g j xStar = 0) := by
  have hX : Convex ℝ (ineqFeasibleSet g) := convex_ineqFeasibleSet hg
  rw [Multiobjective.isGeoffrionProperlyEfficient_iff_exists_pos_weights_isMinOn hX
    (fun i ↦ (hf i).subset (subset_univ _) hX)]
  simp only [hxStar, true_and]
  constructor
  · rintro ⟨τ, hτ_pos, hmin⟩
    have hτ_nn : ∀ i, 0 ≤ τ i := fun i ↦ (hτ_pos i).le
    have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, τ i * f i z) :=
      convexOn_finset_sum_univ Finset.univ fun i _ ↦ (hf i).smul (hτ_nn i)
    obtain ⟨v, hv, n, hn, hvn⟩ :=
      (isMinOn_iff_zero_mem_subdiff_add_convexNormalCone hsum_conv hX).1 ⟨hxStar, hmin⟩
    obtain ⟨u, hu, rfl⟩ := (mem_subdiff_weighted_sum_iff hf hτ_nn).1 hv
    rw [convexNormalCone_ineqFeasibleSet_eq_of_slater hg hslater hxStar] at hn
    obtain ⟨lam, ξ, hlam_nn, hξ, hcompl, rfl⟩ := hn
    exact ⟨τ, lam, hτ_pos, hlam_nn, ⟨u, ξ, hu, hξ, hvn⟩, hcompl⟩
  · rintro ⟨τ, lam, hτ_pos, hlam_nn, ⟨u, ξ, hu, hξ, hsum⟩, hcompl⟩
    have hτ_nn : ∀ i, 0 ≤ τ i := fun i ↦ (hτ_pos i).le
    have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, τ i * f i z) :=
      convexOn_finset_sum_univ Finset.univ fun i _ ↦ (hf i).smul (hτ_nn i)
    have hv : (∑ i, τ i • u i) ∈ subdiff (fun z ↦ ∑ i, τ i * f i z) xStar :=
      (mem_subdiff_weighted_sum_iff hf hτ_nn).2 ⟨u, hu, rfl⟩
    have hn : (∑ j, lam j • ξ j) ∈ VariationalAnalysis.convexNormalCone (ineqFeasibleSet g) xStar :=
      (convexNormalCone_ineqFeasibleSet_eq_of_slater hg hslater hxStar).symm ▸
        ⟨lam, ξ, hlam_nn, hξ, hcompl, rfl⟩
    have hmin := (isMinOn_iff_zero_mem_subdiff_add_convexNormalCone hsum_conv hX).2
      ⟨∑ i, τ i • u i, hv, ∑ j, lam j • ξ j, hn, hsum⟩
    exact ⟨τ, hτ_pos, hmin.2⟩

/-- Smooth specialization of the strong KKT characterization of Geoffrion proper minimizers under
Slater's condition (Section 1, lines 99–105). -/
theorem isGeoffrionProperlyEfficient_iff_strong_kkt_smooth_of_slater {ι κ : Type*} [Fintype ι]
    [Fintype κ] {f : ι → E → ℝ} {g : κ → E → ℝ} {xStar : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) xStar)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) xStar)
    (hslater : SatisfiesSlater g) (hxStar : xStar ∈ ineqFeasibleSet g) :
    Multiobjective.IsGeoffrionProperlyEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) xStar ↔
      ∃ (τ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 < τ i) ∧ (∀ j, 0 ≤ lam j) ∧
        (∑ i, τ i • gradient (f i) xStar) + (∑ j, lam j • gradient (g j) xStar) = 0 ∧
        (∀ j, lam j * g j xStar = 0) := by
  rw [isGeoffrionProperlyEfficient_iff_strong_kkt_of_slater hf hg hslater hxStar]
  refine exists_congr fun τ ↦ exists_congr fun lam ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨u, ξ, hu, hξ, hsum⟩
    have hu_eq : ∀ i, u i = gradient (f i) xStar :=
      fun i ↦ (mem_subdiff_iff_eq_gradient (hf i) (hdiff_f i)).1 (hu i)
    have hξ_eq : ∀ j, ξ j = gradient (g j) xStar :=
      fun j ↦ (mem_subdiff_iff_eq_gradient (hg j) (hdiff_g j)).1 (hξ j)
    simpa only [hu_eq, hξ_eq] using hsum
  · intro hsum
    exact ⟨fun i ↦ gradient (f i) xStar, fun j ↦ gradient (g j) xStar,
      fun i ↦ (mem_subdiff_iff_eq_gradient (hf i) (hdiff_f i)).2 rfl,
      fun j ↦ (mem_subdiff_iff_eq_gradient (hg j) (hdiff_g j)).2 rfl, hsum⟩

/-- Unconditional sufficiency of smooth strong KKT conditions for Geoffrion proper efficiency
(and hence Pareto efficiency), without requiring Slater's condition. -/
theorem isGeoffrionProperlyEfficient_of_strong_kkt_smooth {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → E → ℝ} {g : κ → E → ℝ} {xStar : E}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (hdiff_f : ∀ i, DifferentiableAt ℝ (f i) xStar)
    (hdiff_g : ∀ j, DifferentiableAt ℝ (g j) xStar)
    (hxStar : xStar ∈ ineqFeasibleSet g)
    {τ : ι → ℝ} {lam : κ → ℝ} (hτ_pos : ∀ i, 0 < τ i) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hstat : (∑ i, τ i • gradient (f i) xStar) + (∑ j, lam j • gradient (g j) xStar) = 0)
    (hcompl : ∀ j, lam j * g j xStar = 0) :
    Multiobjective.IsGeoffrionProperlyEfficient (ineqFeasibleSet g) (fun x i ↦ f i x) xStar := by
  refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj hxStar hτ_pos ?_
  intro y hy
  change ∑ i, τ i * f i xStar ≤ ∑ i, τ i * f i y
  have hf_sub : ∀ i, f i xStar + ⟪gradient (f i) xStar, y - xStar⟫_ℝ ≤ f i y := fun i ↦
    (mem_subdiff_iff.1 ((mem_subdiff_iff_eq_gradient (hf i) (hdiff_f i)).2 rfl)) y
  have hg_sub : ∀ j, g j xStar + ⟪gradient (g j) xStar, y - xStar⟫_ℝ ≤ g j y := fun j ↦
    (mem_subdiff_iff.1 ((mem_subdiff_iff_eq_gradient (hg j) (hdiff_g j)).2 rfl)) y
  have hsum_f : ∑ i, τ i * f i xStar + ⟪∑ i, τ i • gradient (f i) xStar, y - xStar⟫_ℝ ≤
      ∑ i, τ i * f i y := by
    rw [sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_smul_left]
    nlinarith [hf_sub i, hτ_pos i]
  have hsum_g : ⟪∑ j, lam j • gradient (g j) xStar, y - xStar⟫_ℝ ≤ 0 := by
    rw [sum_inner]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [real_inner_smul_left]
    have hmul : lam j * (g j xStar + ⟪gradient (g j) xStar, y - xStar⟫_ℝ) ≤ lam j * 0 :=
      mul_le_mul_of_nonneg_left (by linarith [hg_sub j, hy j]) (hlam_nn j)
    linarith [hcompl j]
  have hinner0 : ⟪∑ i, τ i • gradient (f i) xStar, y - xStar⟫_ℝ +
      ⟪∑ j, lam j • gradient (g j) xStar, y - xStar⟫_ℝ = 0 := by
    rw [← inner_add_left, hstat, inner_zero_left]
  linarith

end SlaterKKT

end Papers.arxiv_1909_00710
