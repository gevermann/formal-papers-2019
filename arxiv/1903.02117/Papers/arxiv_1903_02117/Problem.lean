module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Ion Necoara, "Random
   minibatch subgradient algorithms for convex problems with functional constraints",
   arXiv:1903.02117 (v2), https://arxiv.org/abs/1903.02117, DOI:
   https://doi.org/10.1007/s00245-019-09609-7. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Problem Formulation, Regularity Assumptions, and Core Projection Lemmas

Problem formulation, standing assumptions, convex subdifferential calculus, constrained
first-order optimality, metric-projection properties, and preliminary descent and averaging
identities for random minibatch subgradient algorithms on `EuclideanSpace ℝ (Fin n)`, formalized
under standard Lean axioms.

## Main declarations

- **Positive part & feasible/optimal sets**: `posPart`, `posPart_def`, `posPart_nonneg`,
  `le_posPart`, `posPart_of_nonneg`, `posPart_of_nonpos`, `posPart_sq`, `posPart_sq_le`,
  `posPart_eq_zero_iff`, `posPart_pos_iff`, `abs_posPart_sub_le`, `feasibleSet`,
  `feasibleSet_def`, `mem_feasibleSet_iff`, `feasibleSet_subset_Y`, `mem_feasibleSet_g_le`,
  `optVal`, `optVal_def`, `optSet`, `optSet_def`, `mem_optSet_iff`.
- **Standing assumptions**: `IsProblemAssumption`, `isProblemAssumption_def`,
  `HasCondRegularity`, `hasCondRegularity_def`.
- **Convexity, continuity & subdifferential calculus**: `convexOn_univ_continuous`,
  `convexOn_univ_isSubdifferentiableOn`, `exists_mem_hilbertSubdiff_inner_nonneg_of_isMinOn`,
  `abs_sub_le_of_hasBoundedSubgradOn`, `convexOn_posPart`,
  `mem_hilbertSubdiff_of_mem_hilbertSubdiff_posPart`, `ne_zero_of_mem_hilbertSubdiff_posPart`,
  `norm_le_of_mem_hilbertSubdiff_posPart`.
- **Feasible geometry & optimality estimates**: `isClosed_feasibleSet`, `convex_feasibleSet`,
  `metricProj_feasibleSet_mem`, `infDist_feasibleSet_eq_norm`, `infDist_sq_feasibleSet_eq_norm_sq`,
  `infDist_sq_le_norm_sub_sq`, `norm_metricProj_feasibleSet_sub_le`,
  `norm_sub_le_of_stronglyConvexOn`, `isCompact_Y_of_isProblemAssumption`,
  `isCompact_feasibleSet_of_isProblemAssumption`, `IsProblemAssumption.nonempty_optSet`,
  `optVal_le_of_mem_feasibleSet`, `quadratic_growth_on_feasibleSet`, `eq_of_mem_optSet`,
  `norm_sub_opt_le_of_mem`, `posPart_g_le_mg_mul_infDist`.
- **Core projection, averaging & iterate inequalities**: `norm_metricProj_sub_sq_le`,
  `norm_avg_sub_sq_eq`, `lem_viter`, `IsProblemAssumption.lem_viter`, `lemma_basiter`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 145–358):
- Problem Eq. (1): `feasibleSet`, `optVal`, `optSet`.
- Assumption 1: `IsProblemAssumption`.
- Assumption 2: `HasCondRegularity`.
- Projection inequality Eq. (3): `norm_metricProj_sub_sq_le`.
- Iterate relation Lemma 2: `lem_viter`, `IsProblemAssumption.lem_viter`.
- Generic Polyak feasibility step Lemma 3: `lemma_basiter`.
- Variance/averaging identity Eq. (9): `norm_avg_sub_sq_eq`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace MeasureTheory

namespace Papers.arxiv_1903_02117

/-! ### 1. Positive part -/

section PosPart

/-- Positive part `a⁺ = max a 0` of a real scalar `a`. -/
def posPart (a : ℝ) : ℝ := max a 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (a : ℝ) : posPart a = max a 0 := rfl

/-- The positive part of any real number is nonnegative. -/
theorem posPart_nonneg (a : ℝ) : 0 ≤ posPart a := le_max_right a 0

/-- Any real number is bounded above by its positive part. -/
theorem le_posPart (a : ℝ) : a ≤ posPart a := le_max_left a 0

/-- For `0 ≤ a`, `posPart a = a`. -/
theorem posPart_of_nonneg {a : ℝ} (ha : 0 ≤ a) : posPart a = a := max_eq_left ha

/-- For `a ≤ 0`, `posPart a = 0`. -/
theorem posPart_of_nonpos {a : ℝ} (ha : a ≤ 0) : posPart a = 0 := max_eq_right ha

/-- Piecewise formula for `(posPart a) ^ 2`. -/
theorem posPart_sq (a : ℝ) : posPart a ^ 2 = if 0 ≤ a then a ^ 2 else 0 := by
  by_cases ha : 0 ≤ a
  · simp [posPart_def, ha]
  · simp [posPart_def, ha, (not_le.mp ha).le]

/-- The square of the positive part is at most the square of the scalar. -/
theorem posPart_sq_le (a : ℝ) : posPart a ^ 2 ≤ a ^ 2 := by
  rw [posPart_sq]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg a

/-- `posPart a = 0` holds if and only if `a ≤ 0`. -/
@[simp, grind =]
theorem posPart_eq_zero_iff {a : ℝ} : posPart a = 0 ↔ a ≤ 0 := max_eq_right_iff

/-- `0 < posPart a` holds if and only if `0 < a`. -/
@[simp, grind =]
theorem posPart_pos_iff {a : ℝ} : 0 < posPart a ↔ 0 < a := by
  rw [posPart_def, lt_max_iff]
  simp

/-- Non-expansiveness of the positive part on `ℝ`: `|posPart a - posPart b| ≤ |a - b|`. -/
theorem abs_posPart_sub_le (a b : ℝ) : |posPart a - posPart b| ≤ |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [posPart_of_nonneg ha, posPart_of_nonneg hb]
  · have hb' : b ≤ 0 := (not_le.mp hb).le
    rw [posPart_of_nonneg ha, posPart_of_nonpos hb', sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb'.trans ha))]
    linarith
  · have ha' : a ≤ 0 := (not_le.mp ha).le
    rw [posPart_of_nonpos ha', posPart_of_nonneg hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha'.trans hb))]
    linarith
  · simp [posPart_of_nonpos (not_le.mp ha).le, posPart_of_nonpos (not_le.mp hb).le]

end PosPart

/-! ### 2. Problem formulation and standing assumptions -/

section ProblemDef

/-- Feasible set `X = Y ∩ ⋂ ω : 𝒜, {x | g ω x ≤ 0}` for the constrained convex problem. -/
def feasibleSet {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Y ∩ ⋂ ω : 𝒜, {x | g ω x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibleSet Y g = Y ∩ ⋂ ω : 𝒜, {x | g ω x ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet Y g ↔ x ∈ Y ∧ ∀ ω, g ω x ≤ 0 := by
  simp [feasibleSet_def]

/-- The feasible set is contained in the base constraint set `Y`. -/
theorem feasibleSet_subset_Y {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) : feasibleSet Y g ⊆ Y :=
  Set.inter_subset_left

/-- Every point of `feasibleSet Y g` satisfies every functional constraint `g ω x ≤ 0`. -/
theorem mem_feasibleSet_g_le {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ feasibleSet Y g) (ω : 𝒜) : g ω x ≤ 0 :=
  (mem_feasibleSet_iff.mp hx).2 ω

/-- Optimal value `f* = inf_{x ∈ X} f x` of the constrained convex minimization problem. -/
noncomputable def optVal {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (f '' feasibleSet Y g)

/-- Definitional unfolding of `optVal`. -/
theorem optVal_def {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) :
    optVal Y f g = sInf (f '' feasibleSet Y g) := rfl

/-- Optimal solution set `X* = {x ∈ X | f x = f*}` of the constrained minimization problem. -/
def optSet {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ feasibleSet Y g | f x = optVal Y f g}

/-- Definitional unfolding of `optSet`. -/
theorem optSet_def {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) :
    optSet Y f g = {x ∈ feasibleSet Y g | f x = optVal Y f g} := rfl

/-- Membership characterization for `optSet`. -/
@[simp, grind =]
theorem mem_optSet_iff {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ optSet Y f g ↔ x ∈ feasibleSet Y g ∧ f x = optVal Y f g :=
  Iff.rfl

/-- Standing problem hypotheses (Assumption 1) on `(Y, f, g)` with strong convexity modulus
`μ > 0` of `f` on `Y` and uniform subgradient bounds `Mf > 0`, `Mg > 0` on `Y`. -/
def IsProblemAssumption {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ Mf Mg : ℝ) : Prop :=
  IsClosed Y ∧ Convex ℝ Y ∧ (feasibleSet Y g).Nonempty ∧
    0 < μ ∧ 0 < Mf ∧ 0 < Mg ∧
    ConvexOn ℝ Set.univ f ∧
    (∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff f x,
      f x + ⟪s, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y) ∧
    Optimization.HasBoundedSubgradOn Y f Mf ∧
    (∀ ω, ConvexOn ℝ Set.univ (g ω)) ∧
    (∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)

/-- Definitional unfolding of `IsProblemAssumption`. -/
theorem isProblemAssumption_def {n : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ Mf Mg : ℝ) :
    IsProblemAssumption Y f g μ Mf Mg =
      (IsClosed Y ∧ Convex ℝ Y ∧ (feasibleSet Y g).Nonempty ∧
        0 < μ ∧ 0 < Mf ∧ 0 < Mg ∧
        ConvexOn ℝ Set.univ f ∧
        (∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff f x,
          f x + ⟪s, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y) ∧
        Optimization.HasBoundedSubgradOn Y f Mf ∧
        (∀ ω, ConvexOn ℝ Set.univ (g ω)) ∧
        (∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)) := rfl

section ProblemAccessors

variable {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
  {μ Mf Mg : ℝ} (hAssump : IsProblemAssumption Y f g μ Mf Mg)

include hAssump

/-- Closedness of the base set `Y` from `IsProblemAssumption`. -/
theorem IsProblemAssumption.isClosed_Y : IsClosed Y := hAssump.1

/-- Convexity of the base set `Y` from `IsProblemAssumption`. -/
theorem IsProblemAssumption.convex_Y : Convex ℝ Y := hAssump.2.1

/-- Nonemptiness of the feasible set `feasibleSet Y g` from `IsProblemAssumption`. -/
theorem IsProblemAssumption.nonempty_feasibleSet : (feasibleSet Y g).Nonempty := hAssump.2.2.1

/-- Nonemptiness of the base set `Y` deduced from nonemptiness of `feasibleSet Y g`. -/
theorem IsProblemAssumption.nonempty_Y : Y.Nonempty :=
  hAssump.nonempty_feasibleSet.mono (feasibleSet_subset_Y Y g)

/-- Positivity of the strong convexity modulus `μ`. -/
theorem IsProblemAssumption.mu_pos : 0 < μ := hAssump.2.2.2.1

/-- Positivity of the objective subgradient norm bound `Mf`. -/
theorem IsProblemAssumption.mf_pos : 0 < Mf := hAssump.2.2.2.2.1

/-- Positivity of the constraint subgradient norm bound `Mg`. -/
theorem IsProblemAssumption.mg_pos : 0 < Mg := hAssump.2.2.2.2.2.1

/-- Global convexity of the objective `f` from `IsProblemAssumption`. -/
theorem IsProblemAssumption.convexOn_f : ConvexOn ℝ Set.univ f := hAssump.2.2.2.2.2.2.1

/-- `μ`-strong convexity of the objective `f` on `Y` from `IsProblemAssumption`. -/
theorem IsProblemAssumption.stronglyConvexOn_f :
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff f x,
      f x + ⟪s, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y :=
  hAssump.2.2.2.2.2.2.2.1

/-- Uniform `Mf`-boundedness of subgradients of `f` on `Y`. -/
theorem IsProblemAssumption.hasBoundedSubgradOn_f :
    Optimization.HasBoundedSubgradOn Y f Mf :=
  hAssump.2.2.2.2.2.2.2.2.1

/-- Global convexity of each functional constraint `g ω` from `IsProblemAssumption`. -/
theorem IsProblemAssumption.convexOn_g (ω : 𝒜) : ConvexOn ℝ Set.univ (g ω) :=
  hAssump.2.2.2.2.2.2.2.2.2.1 ω

/-- Uniform `Mg`-boundedness of subgradients of each `g ω` on `Y`. -/
theorem IsProblemAssumption.hasBoundedSubgradOn_g (ω : 𝒜) :
    Optimization.HasBoundedSubgradOn Y (g ω) Mg :=
  hAssump.2.2.2.2.2.2.2.2.2.2 ω

end ProblemAccessors

/-- Conditional linear regularity of the random constraint sampling `(ω k i)` relative to the
filtration `ℱ` with constant `c > 0`: for every `y ∈ Y`, `k ≥ 1`, and `i : Fin N`,
`dist(y, X) ^ 2 ≤ c * E[(g_{ω_k^i}^+(y)) ^ 2 | ℱ (k - 1)]` almost surely. -/
def HasCondRegularity {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (N : ℕ) (ω : ℕ → Fin N → Ω → 𝒜)
    (c : ℝ) : Prop :=
  0 < c ∧ ∀ y ∈ Y, ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
    (fun _ ↦ (Metric.infDist y (feasibleSet Y g)) ^ 2) ≤ᵐ[P]
      fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | ℱ (k - 1)] s

/-- Definitional unfolding of `HasCondRegularity`. -/
theorem hasCondRegularity_def {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (N : ℕ) (ω : ℕ → Fin N → Ω → 𝒜) (c : ℝ) :
    HasCondRegularity P ℱ Y g N ω c =
      (0 < c ∧ ∀ y ∈ Y, ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
        (fun _ ↦ (Metric.infDist y (feasibleSet Y g)) ^ 2) ≤ᵐ[P]
          fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | ℱ (k - 1)] s) := rfl

/-- Positivity of the regularity constant `c` in `HasCondRegularity`. -/
theorem HasCondRegularity.c_pos {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {N : ℕ} {ω : ℕ → Fin N → Ω → 𝒜} {c : ℝ}
    (hReg : HasCondRegularity P ℱ Y g N ω c) : 0 < c := hReg.1

/-- Pointwise a.e. conditional expectation regularity bound extracted from `HasCondRegularity`. -/
theorem HasCondRegularity.infDist_sq_ae_le {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {N : ℕ} {ω : ℕ → Fin N → Ω → 𝒜} {c : ℝ}
    (hReg : HasCondRegularity P ℱ Y g N ω c) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    (fun _ ↦ (Metric.infDist y (feasibleSet Y g)) ^ 2) ≤ᵐ[P]
      fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | ℱ (k - 1)] s :=
  hReg.2 y hy k hk i

end ProblemDef

/-! ### 3. Convexity, continuity, and subdifferential calculus -/

section SubdiffCalculus

/-- Every convex real function defined on the whole Euclidean space `EuclideanSpace ℝ (Fin n)`
is continuous. -/
theorem convexOn_univ_continuous {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ConvexOn ℝ Set.univ h) : Continuous h :=
  hh.locallyLipschitz.continuous

/-- Every convex real function defined on the whole Euclidean space `EuclideanSpace ℝ (Fin n)`
is subdifferentiable at every point. -/
theorem convexOn_univ_isSubdifferentiableOn {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ConvexOn ℝ Set.univ h) :
    Optimization.IsSubdifferentiableOn Set.univ h := by
  intro x _
  obtain ⟨p, hp⟩ := hh.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
  refine ⟨p, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  simpa only [real_inner_comm] using hp y (Set.mem_univ y)

/-- Constrained first-order optimality condition (Pshenichnyi–Rockafellar) for a globally convex
function `f` minimized over a convex set `X` at `xStar ∈ X`: there exists a subgradient
`s ∈ hilbertSubdiff f xStar` satisfying `0 ≤ ⟪s, y - xStar⟫_ℝ` for all `y ∈ X`. -/
theorem exists_mem_hilbertSubdiff_inner_nonneg_of_isMinOn {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X) (hf : ConvexOn ℝ Set.univ f)
    (hxStar : xStar ∈ X) (hxMin : IsMinOn f X xStar) :
    ∃ s ∈ Optimization.hilbertSubdiff f xStar, ∀ y ∈ X, 0 ≤ ⟪s, y - xStar⟫_ℝ := by
  let S₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | f p.1 < p.2}
  let S₂ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := X ×ˢ {f xStar}
  have hS₁_cvx : Convex ℝ S₁ := by
    intro p hp q hq a b ha hb hab
    change f (a • p.1 + b • q.1) < a * p.2 + b * q.2
    have hconv := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hconv
    change f p.1 < p.2 at hp
    change f q.1 < q.2 at hq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · nlinarith
    · nlinarith
  have hS₁_open : IsOpen S₁ :=
    isOpen_lt ((convexOn_univ_continuous hf).comp continuous_fst) continuous_snd
  have hS₂_cvx : Convex ℝ S₂ := hX.prod (convex_singleton (f xStar))
  have hdisj : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    have hle : f xStar ≤ f p.1 := hxMin hp2.1
    have heq : p.2 = f xStar := hp2.2
    change f p.1 < p.2 at hp1
    linarith
  obtain ⟨L, u, hLs, hLt⟩ := geometric_hahn_banach_open hS₁_cvx hS₁_open hS₂_cvx hdisj
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  let lam : ℝ := L (0, 1)
  have hL_split : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), L (x, r) = L₁ x + r * lam := by
    intro x r
    have hpair : (x, r) = (x, (0 : ℝ)) + r • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul]
    rfl
  have hlam_neg : lam < 0 := by
    have h1 : L (xStar, f xStar + 1) < u := hLs (xStar, f xStar + 1) (by simp [S₁])
    have h2 : u ≤ L (xStar, f xStar) := hLt (xStar, f xStar) ⟨hxStar, rfl⟩
    rw [hL_split] at h1 h2
    linarith
  set α : ℝ := -lam
  have hα_pos : 0 < α := by linarith
  have hL_le : ∀ x : EuclideanSpace ℝ (Fin n), L₁ x - α * f x ≤ u := by
    intro x
    by_contra hgt
    push Not at hgt
    set ε : ℝ := (L₁ x - α * f x - u) / (2 * α)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
    have hlt := hLs (x, f x + ε) (by change f x < f x + ε; linarith)
    rw [hL_split] at hlt
    have hαε : α * ε = (L₁ x - α * f x - u) / 2 := by
      dsimp [ε]
      field_simp [hα_pos.ne']
    nlinarith [show (f x + ε) * lam = -(α * f x) - α * ε by dsimp [α]; ring]
  have hu_eq : u = L₁ xStar - α * f xStar := by
    have h1 := hL_le xStar
    have h2 := hLt (xStar, f xStar) ⟨hxStar, rfl⟩
    rw [hL_split] at h2
    linarith [show f xStar * lam = -(α * f xStar) by dsimp [α]; ring]
  let g : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L₁
  have hg_inner : ∀ x : EuclideanSpace ℝ (Fin n), ⟪g, x⟫_ℝ = L₁ x := fun x ↦ by
    have h := congrArg (fun φ ↦ φ x)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply L₁)
    simpa only [g, InnerProductSpace.toDual_apply_apply] using h
  refine ⟨α⁻¹ • g, ?_, ?_⟩
  · rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    have h1 := hL_le y
    rw [hu_eq, ← hg_inner y, ← hg_inner xStar] at h1
    rw [real_inner_smul_left, inner_sub_right]
    have hmul : α⁻¹ * (⟪g, y⟫_ℝ - ⟪g, xStar⟫_ℝ) ≤ α⁻¹ * (α * (f y - f xStar)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul
    linarith
  · intro y hy
    have h2 := hLt (y, f xStar) ⟨hy, rfl⟩
    rw [hL_split, hu_eq, ← hg_inner y, ← hg_inner xStar] at h2
    have hge : 0 ≤ ⟪g, y⟫_ℝ - ⟪g, xStar⟫_ℝ := by
      linarith [show f xStar * lam = -(α * f xStar) by dsimp [α]; ring]
    rw [real_inner_smul_left, inner_sub_right]
    exact mul_nonneg (inv_nonneg.mpr hα_pos.le) hge

/-- A globally convex function with `M`-bounded subgradients on `Y` is `M`-Lipschitz on `Y`. -/
theorem abs_sub_le_of_hasBoundedSubgradOn {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hh : ConvexOn ℝ Set.univ h)
    (hb : Optimization.HasBoundedSubgradOn Y h M) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Y) (hy : y ∈ Y) : |h x - h y| ≤ M * ‖x - y‖ := by
  have hsub := convexOn_univ_isSubdifferentiableOn hh
  have hone : ∀ u ∈ Y, ∀ v ∈ Y, h u - h v ≤ M * ‖u - v‖ := fun u hu v _ ↦ by
    obtain ⟨s, hs⟩ := hsub u (Set.mem_univ u)
    have hle := Optimization.mem_hilbertSubdiff_iff.mp hs v
    have hcs : ⟪s, u - v⟫_ℝ ≤ ‖s‖ * ‖u - v‖ := real_inner_le_norm s (u - v)
    have hbd : ‖s‖ * ‖u - v‖ ≤ M * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (hb u hu s hs) (norm_nonneg _)
    have hneg : -⟪s, v - u⟫_ℝ = ⟪s, u - v⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  exact abs_sub_le_iff.mpr ⟨hone x hx y hy, norm_sub_rev x y ▸ hone y hy x hx⟩

/-- Composing a globally convex function with `posPart` yields a globally convex function. -/
theorem convexOn_posPart {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ConvexOn ℝ Set.univ h) : ConvexOn ℝ Set.univ (fun x ↦ posPart (h x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, posPart_def]
  refine max_le ?_ (by positivity)
  have hconv := hh.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hx : h x ≤ max (h x) 0 := le_max_left _ _
  have hy : h y ≤ max (h y) 0 := le_max_left _ _
  nlinarith

/-- Where `0 < h v` for a globally convex `h`, every subgradient of `posPart ∘ h` at `v` is also
a subgradient of `h` at `v`. -/
theorem mem_hilbertSubdiff_of_mem_hilbertSubdiff_posPart {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : 0 < h v)
    (hd : d ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (h x)) v) :
    d ∈ Optimization.hilbertSubdiff h v := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  have hcont : Continuous h := convexOn_univ_continuous hh
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < h x} :=
    isOpen_lt continuous_const hcont
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen v hv
  set t : ℝ := min 1 (r / (2 * (‖y - v‖ + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr_pos (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  set z : EuclideanSpace ℝ (Fin n) := (1 - t) • v + t • y
  have hz_sub : z - v = t • (y - v) := by dsimp [z]; module
  have hz_dist : dist z v < r := by
    rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ r / (2 * (‖y - v‖ + 1)) := min_le_right _ _
    have hmul : t * ‖y - v‖ ≤ (r / (2 * (‖y - v‖ + 1))) * ‖y - v‖ :=
      mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    have hden : 0 < ‖y - v‖ + 1 := by positivity
    have hfrac : (r / (2 * (‖y - v‖ + 1))) * ‖y - v‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact hmul.trans_lt hfrac
  have hz_pos : 0 < h z := hr_ball (Metric.mem_ball.mpr hz_dist)
  have hsub_z := Optimization.mem_hilbertSubdiff_iff.mp hd z
  rw [posPart_of_nonneg hv.le, posPart_of_nonneg hz_pos.le, hz_sub, real_inner_smul_right] at hsub_z
  have hconv := hh.2 (Set.mem_univ v) (Set.mem_univ y) (sub_nonneg.mpr ht_le_one) ht_pos.le
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv
  have ht_ineq : t * ⟪d, y - v⟫_ℝ ≤ t * (h y - h v) := by linarith
  have hdiv : ⟪d, y - v⟫_ℝ ≤ h y - h v := le_of_mul_le_mul_left ht_ineq ht_pos
  linarith

/-- If `h` attains a nonpositive value somewhere and `0 < h v`, then any subgradient of
`posPart ∘ h` at `v` is nonzero. -/
theorem ne_zero_of_mem_hilbertSubdiff_posPart {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hx₀ : ∃ x₀ : EuclideanSpace ℝ (Fin n), h x₀ ≤ 0)
    {v d : EuclideanSpace ℝ (Fin n)} (hv : 0 < h v)
    (hd : d ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (h x)) v) : d ≠ 0 := by
  rintro rfl
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hle := Optimization.mem_hilbertSubdiff_iff.mp hd x₀
  rw [inner_zero_left, add_zero, posPart_of_nonneg hv.le, posPart_of_nonpos hx₀] at hle
  linarith

/-- For a globally convex `h` with `Mg`-bounded subgradients on `Y`, if `v ∈ Y` and `0 < h v`,
then any subgradient `d` of `posPart ∘ h` at `v` satisfies `‖d‖ ≤ Mg`. -/
theorem norm_le_of_mem_hilbertSubdiff_posPart {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ} {Mg : ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hb : Optimization.HasBoundedSubgradOn Y h Mg)
    {v d : EuclideanSpace ℝ (Fin n)} (hvY : v ∈ Y) (hv : 0 < h v)
    (hd : d ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (h x)) v) : ‖d‖ ≤ Mg :=
  hb v hvY d (mem_hilbertSubdiff_of_mem_hilbertSubdiff_posPart hh hv hd)

end SubdiffCalculus

/-! ### 4. Feasible geometry, optimality bounds, and compactness -/

section FeasibleGeometry

variable {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}

/-- The feasible set `feasibleSet Y g` is closed when `Y` is closed and each `g ω` is globally
convex. -/
theorem isClosed_feasibleSet (hY : IsClosed Y) (hg : ∀ ω, ConvexOn ℝ Set.univ (g ω)) :
    IsClosed (feasibleSet Y g) := by
  rw [feasibleSet_def]
  refine hY.inter (isClosed_iInter fun ω ↦ ?_)
  exact isClosed_Iic.preimage (convexOn_univ_continuous (hg ω))

/-- The feasible set `feasibleSet Y g` is convex when `Y` is convex and each `g ω` is globally
convex. -/
theorem convex_feasibleSet (hY : Convex ℝ Y) (hg : ∀ ω, ConvexOn ℝ Set.univ (g ω)) :
    Convex ℝ (feasibleSet Y g) := by
  rw [feasibleSet_def]
  refine hY.inter (convex_iInter fun ω ↦ ?_)
  simpa using (hg ω).convex_le 0

/-- The metric projection onto `feasibleSet Y g` lies in `feasibleSet Y g`. -/
theorem metricProj_feasibleSet_mem (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hne : (feasibleSet Y g).Nonempty) (hg : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (feasibleSet Y g) x ∈ feasibleSet Y g :=
  Optimization.metricProj_mem hne (isClosed_feasibleSet hY_cl hg)
    (convex_feasibleSet hY_cvx hg) x

/-- Distance to `feasibleSet Y g` equals the norm of `x - Π_X[x]`. -/
theorem infDist_feasibleSet_eq_norm (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hne : (feasibleSet Y g).Nonempty) (hg : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (feasibleSet Y g) = ‖x - Optimization.metricProj (feasibleSet Y g) x‖ := by
  have hcl := isClosed_feasibleSet hY_cl hg
  have hcvx := convex_feasibleSet hY_cvx hg
  rw [Optimization.metricProj_eq_hilbertProjection hne hcl hcvx x,
    GameTheory.norm_sub_hilbertProjection_eq_iInf, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]

/-- Squared distance to `feasibleSet Y g` equals `‖x - Π_X[x]‖ ^ 2`. -/
theorem infDist_sq_feasibleSet_eq_norm_sq (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hne : (feasibleSet Y g).Nonempty) (hg : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (feasibleSet Y g) ^ 2 =
      ‖x - Optimization.metricProj (feasibleSet Y g) x‖ ^ 2 := by
  rw [infDist_feasibleSet_eq_norm hY_cl hY_cvx hne hg x]

/-- Squared distance to `feasibleSet Y g` is bounded above by `‖x - y‖ ^ 2` for any
feasible `y ∈ feasibleSet Y g`. -/
theorem infDist_sq_le_norm_sub_sq {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ feasibleSet Y g) :
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hle : Metric.infDist x (feasibleSet Y g) ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hy
  exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2

/-- For any feasible `y ∈ feasibleSet Y g`, `‖Π_X[x] - x‖ ≤ ‖y - x‖`. -/
theorem norm_metricProj_feasibleSet_sub_le (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hg : ∀ ω, ConvexOn ℝ Set.univ (g ω)) {x y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ feasibleSet Y g) :
    ‖Optimization.metricProj (feasibleSet Y g) x - x‖ ≤ ‖y - x‖ := by
  rw [norm_sub_rev, ← infDist_feasibleSet_eq_norm hY_cl hY_cvx ⟨y, hy⟩ hg x, norm_sub_rev y x]
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hy

/-- Diameter bound on `Y`: if `f` is globally convex, `μ`-strongly convex on `Y` (`μ > 0`), and
has `Mf`-bounded subgradients on `Y` (`0 < Mf`), then `‖x - y‖ ≤ 2 * Mf / μ` for all `x, y ∈ Y`. -/
theorem norm_sub_le_of_stronglyConvexOn {μ Mf : ℝ} (hμ : 0 < μ) (hMf : 0 < Mf)
    (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_sc : ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff f x,
      f x + ⟪s, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y)
    (hf_bd : Optimization.HasBoundedSubgradOn Y f Mf)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y) (hy : y ∈ Y) :
    ‖x - y‖ ≤ 2 * Mf / μ := by
  obtain ⟨sx, hsx⟩ := convexOn_univ_isSubdifferentiableOn hf_cvx x (Set.mem_univ x)
  obtain ⟨sy, hsy⟩ := convexOn_univ_isSubdifferentiableOn hf_cvx y (Set.mem_univ y)
  have h1 := hf_sc x hx y hy sx hsx
  have h2 := hf_sc y hy x hx sy hsy
  rw [norm_sub_rev y x] at h1
  have hneg : ⟪sx, y - x⟫_ℝ = -⟪sx, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hsum : μ * ‖x - y‖ ^ 2 ≤ ⟪sx - sy, x - y⟫_ℝ := by
    rw [inner_sub_left]; linarith
  have hcs : ⟪sx - sy, x - y⟫_ℝ ≤ ‖sx - sy‖ * ‖x - y‖ := real_inner_le_norm (sx - sy) (x - y)
  have hnorm_s : ‖sx - sy‖ ≤ 2 * Mf := by
    have htri := norm_sub_le sx sy
    linarith [hf_bd x hx sx hsx, hf_bd y hy sy hsy]
  have hupper : μ * ‖x - y‖ ^ 2 ≤ (2 * Mf) * ‖x - y‖ :=
    hsum.trans (hcs.trans (mul_le_mul_of_nonneg_right hnorm_s (norm_nonneg _)))
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hμ]
    have hdiv : μ * ‖x - y‖ ≤ 2 * Mf :=
      le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hupper) hpos
    linarith

/-- Under `IsProblemAssumption`, the closed constraint set `Y` is compact. -/
theorem isCompact_Y_of_isProblemAssumption {μ Mf Mg : ℝ}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) : IsCompact Y := by
  obtain ⟨x₀, hx₀⟩ := hAssump.nonempty_Y
  have hsub : Y ⊆ Metric.closedBall x₀ (2 * Mf / μ) := fun x hx ↦ by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      norm_sub_le_of_stronglyConvexOn hAssump.mu_pos hAssump.mf_pos hAssump.convexOn_f
        hAssump.stronglyConvexOn_f hAssump.hasBoundedSubgradOn_f hx hx₀
  exact (isCompact_closedBall x₀ (2 * Mf / μ)).of_isClosed_subset hAssump.isClosed_Y hsub

/-- Under `IsProblemAssumption`, the feasible set `feasibleSet Y g` is compact. -/
theorem isCompact_feasibleSet_of_isProblemAssumption {μ Mf Mg : ℝ}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) : IsCompact (feasibleSet Y g) :=
  (isCompact_Y_of_isProblemAssumption hAssump).of_isClosed_subset
    (isClosed_feasibleSet hAssump.isClosed_Y hAssump.convexOn_g) (feasibleSet_subset_Y Y g)

/-- Nonemptiness of the optimal solution set `optSet Y f g` under `IsProblemAssumption`, derived
from compactness of `feasibleSet Y g` and continuity of `f`. -/
theorem IsProblemAssumption.nonempty_optSet {μ Mf Mg : ℝ}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) : (optSet Y f g).Nonempty := by
  obtain ⟨xStar, hxStar, hxMin⟩ :=
    (isCompact_feasibleSet_of_isProblemAssumption hAssump).exists_isMinOn
      hAssump.nonempty_feasibleSet (convexOn_univ_continuous hAssump.convexOn_f).continuousOn
  have hbdd : BddBelow (f '' feasibleSet Y g) :=
    ⟨f xStar, by rintro _ ⟨z, hz, rfl⟩; exact hxMin hz⟩
  have hopt : f xStar = optVal Y f g := by
    rw [optVal_def]
    refine le_antisymm ?_ (csInf_le hbdd (Set.mem_image_of_mem f hxStar))
    exact le_csInf ⟨f xStar, Set.mem_image_of_mem f hxStar⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact hxMin hz)
  exact ⟨xStar, hxStar, hopt⟩

/-- Under `IsProblemAssumption`, the optimal value is at most `f x` for any feasible point
`x ∈ feasibleSet Y g`. -/
theorem optVal_le_of_mem_feasibleSet {μ Mf Mg : ℝ}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ feasibleSet Y g) : optVal Y f g ≤ f x := by
  have hbdd : BddBelow (f '' feasibleSet Y g) :=
    ((isCompact_feasibleSet_of_isProblemAssumption hAssump).image
      (convexOn_univ_continuous hAssump.convexOn_f)).bddBelow
  exact csInf_le hbdd (Set.mem_image_of_mem f hx)

/-- Quadratic growth of `f` on the feasible set `feasibleSet Y g` under `IsProblemAssumption`:
for `xStar ∈ optSet Y f g` and every `x ∈ feasibleSet Y g`,
`optVal Y f g + (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x`. -/
theorem quadratic_growth_on_feasibleSet {μ Mf Mg : ℝ}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ optSet Y f g) (hx : x ∈ feasibleSet Y g) :
    optVal Y f g + (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x := by
  have hxStar_feas : xStar ∈ feasibleSet Y g := (mem_optSet_iff.mp hxStar).1
  have hval : f xStar = optVal Y f g := (mem_optSet_iff.mp hxStar).2
  have hmin : IsMinOn f (feasibleSet Y g) xStar := fun y hy ↦ by
    rw [hval]; exact optVal_le_of_mem_feasibleSet hAssump hy
  obtain ⟨s, hs, hvi⟩ := exists_mem_hilbertSubdiff_inner_nonneg_of_isMinOn
    (convex_feasibleSet hAssump.convex_Y hAssump.convexOn_g) hAssump.convexOn_f hxStar_feas hmin
  have hsc := hAssump.stronglyConvexOn_f xStar (feasibleSet_subset_Y Y g hxStar_feas)
    x (feasibleSet_subset_Y Y g hx) s hs
  have hge := hvi x hx
  linarith

/-- Uniqueness of the optimal solution under `IsProblemAssumption`. -/
theorem eq_of_mem_optSet {μ Mf Mg : ℝ} (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ optSet Y f g) (hx₂ : x₂ ∈ optSet Y f g) :
    x₁ = x₂ := by
  have hq := quadratic_growth_on_feasibleSet hAssump hx₂ (mem_optSet_iff.mp hx₁).1
  have hval : f x₁ = optVal Y f g := (mem_optSet_iff.mp hx₁).2
  have hmu := hAssump.mu_pos
  have hsq_nonpos : (μ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero : ‖x₁ - x₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- Under `IsProblemAssumption`, every point `x ∈ Y` satisfies `‖x - xStar‖ ≤ 2 * Mf / μ`
for any optimal solution `xStar ∈ optSet Y f g`. -/
theorem norm_sub_opt_le_of_mem {μ Mf Mg : ℝ} (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {x xStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y) (hxStar : xStar ∈ optSet Y f g) :
    ‖x - xStar‖ ≤ 2 * Mf / μ :=
  norm_sub_le_of_stronglyConvexOn hAssump.mu_pos hAssump.mf_pos hAssump.convexOn_f
    hAssump.stronglyConvexOn_f hAssump.hasBoundedSubgradOn_f hx
    (feasibleSet_subset_Y Y g (mem_optSet_iff.mp hxStar).1)

/-- For any `y ∈ Y`, the positive violation `posPart (g ω y)` is bounded by
`Mg * Metric.infDist y (feasibleSet Y g)`. -/
theorem posPart_g_le_mg_mul_infDist (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hne : (feasibleSet Y g).Nonempty) (hg_cvx : ∀ ω', ConvexOn ℝ Set.univ (g ω'))
    {ω : 𝒜} {Mg : ℝ} (hg_bd : Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    posPart (g ω y) ≤ Mg * Metric.infDist y (feasibleSet Y g) := by
  obtain ⟨s, hs⟩ := convexOn_univ_isSubdifferentiableOn (hg_cvx ω) y (Set.mem_univ y)
  have hMg : 0 ≤ Mg := (norm_nonneg s).trans (hg_bd y hy s hs)
  rcases le_or_gt (g ω y) 0 with hnonpos | hpos
  · rw [posPart_of_nonpos hnonpos]
    exact mul_nonneg hMg Metric.infDist_nonneg
  · rw [posPart_of_nonneg hpos.le,
      infDist_feasibleSet_eq_norm hY_cl hY_cvx hne hg_cvx y]
    set p := Optimization.metricProj (feasibleSet Y g) y
    have hp_feas : p ∈ feasibleSet Y g :=
      metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx y
    have hgp : g ω p ≤ 0 := mem_feasibleSet_g_le hp_feas ω
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hs p
    have hcs : ⟪s, y - p⟫_ℝ ≤ ‖s‖ * ‖y - p‖ := real_inner_le_norm s (y - p)
    have hbd : ‖s‖ * ‖y - p‖ ≤ Mg * ‖y - p‖ :=
      mul_le_mul_of_nonneg_right (hg_bd y hy s hs) (norm_nonneg _)
    have hneg : -⟪s, p - y⟫_ℝ = ⟪s, y - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith

end FeasibleGeometry

/-! ### 5. Projection, averaging, and one-step iterate inequalities -/

section CoreInequalities

/-- Firm metric-projection inequality onto a closed convex set `Y`: for any `v` and any `y ∈ Y`,
`‖Π_Y[v] - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 - ‖Π_Y[v] - v‖ ^ 2`. -/
theorem norm_metricProj_sub_sq_le {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (v : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    ‖Optimization.metricProj Y v - y‖ ^ 2 ≤
      ‖v - y‖ ^ 2 - ‖Optimization.metricProj Y v - v‖ ^ 2 := by
  set p := Optimization.metricProj Y v
  have hvi : ⟪v - p, y - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero ⟨y, hy⟩ hY_cl hY_cvx v hy
  have hsplit : v - y = (v - p) - (y - p) := by abel
  have hsq : ‖v - y‖ ^ 2 = ‖v - p‖ ^ 2 - 2 * ⟪v - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real]
  rw [norm_sub_rev v p, norm_sub_rev y p] at hsq
  linarith

/-- Variance identity for empirical averages in `EuclideanSpace ℝ (Fin n)`: for `0 < N`, vectors
`u : Fin N → EuclideanSpace ℝ (Fin n)` with average `uBar = (1 / N) • ∑ i, u i`, and any `w`,
`‖uBar - w‖ ^ 2 = (1 / N) * ∑ i, ‖u i - w‖ ^ 2 - (1 / N) * ∑ j, ‖u j - uBar‖ ^ 2`. -/
theorem norm_avg_sub_sq_eq {n N : ℕ} (hN : 0 < N)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) :
    ‖(1 / (N : ℝ)) • (∑ i : Fin N, u i) - w‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖u i - w‖ ^ 2 -
        (1 / (N : ℝ)) * ∑ j : Fin N, ‖u j - (1 / (N : ℝ)) • (∑ i : Fin N, u i)‖ ^ 2 := by
  set uBar : EuclideanSpace ℝ (Fin n) := (1 / (N : ℝ)) • ∑ i : Fin N, u i
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_zero : ∑ i : Fin N, (u i - uBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp [uBar]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hN_ne, one_smul, sub_self]
  have hterm : ∀ i : Fin N,
      ‖u i - w‖ ^ 2 = ‖u i - uBar‖ ^ 2 + 2 * ⟪u i - uBar, uBar - w⟫_ℝ + ‖uBar - w‖ ^ 2 :=
    fun i ↦ by
      rw [show u i - w = (u i - uBar) + (uBar - w) by abel, norm_add_sq_real]
  have hsum : ∑ i : Fin N, ‖u i - w‖ ^ 2 =
      (∑ i : Fin N, ‖u i - uBar‖ ^ 2) + (N : ℝ) * ‖uBar - w‖ ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_zero,
      inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hdiv := congr_arg (fun r : ℝ ↦ (1 / (N : ℝ)) * r) hsum
  rw [mul_add, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul] at hdiv
  linarith

/-- One-step objective subgradient descent inequality (Lemma 2) with convex combination parameter
`ρ ∈ (0, 1)` balancing strong convexity of `f` on `Y` and suboptimality at `Π_X[xk]`. -/
theorem lem_viter {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf : ℝ}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (hne : (feasibleSet Y g).Nonempty)
    (hμ : 0 < μ) (hMf : 0 < Mf) (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_sc : ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff f x,
      f x + ⟪s, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y)
    (hf_bd : Optimization.HasBoundedSubgradOn Y f Mf) (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    {xk v sf xStar : EuclideanSpace ℝ (Fin n)} {α ρ : ℝ}
    (hxk : xk ∈ Y) (hsf : sf ∈ Optimization.hilbertSubdiff f xk) (hα : 0 ≤ α)
    (hv : v = Optimization.metricProj Y (xk - α • sf))
    (hxStar : xStar ∈ optSet Y f g) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖v - xStar‖ ^ 2 +
        2 * α * (1 - ρ) * (f (Optimization.metricProj (feasibleSet Y g) xk) - optVal Y f g) ≤
      (1 - α * ρ * μ) * ‖xk - xStar‖ ^ 2 +
        2 * α * Mf * ‖Optimization.metricProj (feasibleSet Y g) xk - xk‖ +
        α ^ 2 * Mf ^ 2 := by
  have hxStar_feas : xStar ∈ feasibleSet Y g := (mem_optSet_iff.mp hxStar).1
  have hxStar_Y : xStar ∈ Y := feasibleSet_subset_Y Y g hxStar_feas
  have hval_xStar : f xStar = optVal Y f g := (mem_optSet_iff.mp hxStar).2
  have hY_compact : IsCompact Y := by
    have hsub : Y ⊆ Metric.closedBall xStar (2 * Mf / μ) := fun x hx ↦ by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using
        norm_sub_le_of_stronglyConvexOn hμ hMf hf_cvx hf_sc hf_bd hx hxStar_Y
    exact (isCompact_closedBall xStar (2 * Mf / μ)).of_isClosed_subset hY_cl hsub
  have hX_compact : IsCompact (feasibleSet Y g) :=
    hY_compact.of_isClosed_subset (isClosed_feasibleSet hY_cl hg_cvx) (feasibleSet_subset_Y Y g)
  have hmin : IsMinOn f (feasibleSet Y g) xStar := fun y hy ↦ by
    rw [hval_xStar, optVal_def]
    exact csInf_le (hX_compact.image (convexOn_univ_continuous hf_cvx)).bddBelow
      (Set.mem_image_of_mem f hy)
  have hvk_rel : ‖v - xStar‖ ^ 2 ≤
      ‖xk - xStar‖ ^ 2 - 2 * α * (f xk - f xStar) + α ^ 2 * Mf ^ 2 := by
    have hproj_sq : ‖v - xStar‖ ^ 2 ≤ ‖(xk - xStar) - α • sf‖ ^ 2 := by
      rw [hv, show (xk - xStar) - α • sf = (xk - α • sf) - xStar by abel]
      have h := norm_metricProj_sub_sq_le hY_cl hY_cvx (xk - α • sf) hxStar_Y
      linarith [sq_nonneg ‖Optimization.metricProj Y (xk - α • sf) - (xk - α • sf)‖]
    have hexpand : ‖(xk - xStar) - α • sf‖ ^ 2 =
        ‖xk - xStar‖ ^ 2 - 2 * α * ⟪sf, xk - xStar⟫_ℝ + α ^ 2 * ‖sf‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα, real_inner_smul_right,
        real_inner_comm (xk - xStar) sf]
      ring
    have hsub_f := Optimization.mem_hilbertSubdiff_iff.mp hsf xStar
    have hinner_ge : f xk - f xStar ≤ ⟪sf, xk - xStar⟫_ℝ := by
      have hneg : -⟪sf, xStar - xk⟫_ℝ = ⟪sf, xk - xStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith
    have hsf_sq : ‖sf‖ ^ 2 ≤ Mf ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hf_bd xk hxk sf hsf) 2
    nlinarith [sq_nonneg α]
  set px := Optimization.metricProj (feasibleSet Y g) xk
  have hpx_mem : px ∈ feasibleSet Y g := metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx xk
  have hpx_Y : px ∈ Y := feasibleSet_subset_Y Y g hpx_mem
  obtain ⟨sStar, hsStar, hvi⟩ := exists_mem_hilbertSubdiff_inner_nonneg_of_isMinOn
    (convex_feasibleSet hY_cvx hg_cvx) hf_cvx hxStar_feas hmin
  have hsplit1 : (μ / 2) * ‖xk - xStar‖ ^ 2 - Mf * ‖px - xk‖ ≤ f xk - f xStar := by
    have hsc := hf_sc xStar hxStar_Y xk hxk sStar hsStar
    have hdecom : ⟪sStar, xk - xStar⟫_ℝ = ⟪sStar, px - xStar⟫_ℝ + ⟪sStar, xk - px⟫_ℝ := by
      rw [← inner_add_right, show (px - xStar) + (xk - px) = xk - xStar by abel]
    have hopt_nn : 0 ≤ ⟪sStar, px - xStar⟫_ℝ := hvi px hpx_mem
    have hneg : -⟪sStar, xk - px⟫_ℝ = ⟪sStar, px - xk⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hcs : ⟪sStar, px - xk⟫_ℝ ≤ ‖sStar‖ * ‖px - xk‖ := real_inner_le_norm sStar (px - xk)
    have hbd : ‖sStar‖ * ‖px - xk‖ ≤ Mf * ‖px - xk‖ :=
      mul_le_mul_of_nonneg_right (hf_bd xStar hxStar_Y sStar hsStar) (norm_nonneg _)
    linarith
  obtain ⟨sp, hsp⟩ := convexOn_univ_isSubdifferentiableOn hf_cvx px (Set.mem_univ px)
  have hsplit2 : f px - f xStar - Mf * ‖px - xk‖ ≤ f xk - f xStar := by
    have hsub_p := Optimization.mem_hilbertSubdiff_iff.mp hsp xk
    have hcs : ⟪sp, px - xk⟫_ℝ ≤ ‖sp‖ * ‖px - xk‖ := real_inner_le_norm sp (px - xk)
    have hbd : ‖sp‖ * ‖px - xk‖ ≤ Mf * ‖px - xk‖ :=
      mul_le_mul_of_nonneg_right (hf_bd px hpx_Y sp hsp) (norm_nonneg _)
    have hneg : -⟪sp, xk - px⟫_ℝ = ⟪sp, px - xk⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  have hcomb : (ρ * μ / 2) * ‖xk - xStar‖ ^ 2 + (1 - ρ) * (f px - f xStar) -
      Mf * ‖px - xk‖ ≤ f xk - f xStar := by
    have h1 := mul_le_mul_of_nonneg_left hsplit1 hρ.1.le
    have h2 := mul_le_mul_of_nonneg_left hsplit2 (sub_nonneg.mpr hρ.2.le)
    linarith
  rw [hval_xStar] at hvk_rel hcomb
  nlinarith

/-- Convenience wrapper for `lem_viter` under `IsProblemAssumption`. -/
theorem IsProblemAssumption.lem_viter {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ Mf Mg : ℝ} (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {xk v sf xStar : EuclideanSpace ℝ (Fin n)} {α ρ : ℝ}
    (hxk : xk ∈ Y) (hsf : sf ∈ Optimization.hilbertSubdiff f xk) (hα : 0 ≤ α)
    (hv : v = Optimization.metricProj Y (xk - α • sf))
    (hxStar : xStar ∈ optSet Y f g) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖v - xStar‖ ^ 2 +
        2 * α * (1 - ρ) * (f (Optimization.metricProj (feasibleSet Y g) xk) - optVal Y f g) ≤
      (1 - α * ρ * μ) * ‖xk - xStar‖ ^ 2 +
        2 * α * Mf * ‖Optimization.metricProj (feasibleSet Y g) xk - xk‖ +
        α ^ 2 * Mf ^ 2 :=
  Papers.arxiv_1903_02117.lem_viter hAssump.isClosed_Y hAssump.convex_Y
    hAssump.nonempty_feasibleSet hAssump.mu_pos hAssump.mf_pos hAssump.convexOn_f
    hAssump.stronglyConvexOn_f hAssump.hasBoundedSubgradOn_f
    hAssump.convexOn_g hxk hsf hα hv hxStar hρ

/-- Generic Polyak feasibility-step contraction onto a closed convex set `Z`: for
`y = Π_Z[v - β * (g⁺(v) / ‖d‖ ^ 2) • d]` with `d ∈ ∂g⁺(v)`, `d ≠ 0`, `β > 0`, and `zBar ∈ Z`
satisfying `g⁺(zBar) = 0`, we have
`‖y - zBar‖ ^ 2 ≤ ‖v - zBar‖ ^ 2 - β * (2 - β) * ((g⁺(v)) ^ 2 / ‖d‖ ^ 2)`. -/
theorem lemma_basiter {n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hZ_cl : IsClosed Z) (hZ_cvx : Convex ℝ Z)
    {v y d zBar : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hd : d ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g x)) v) (hd0 : d ≠ 0)
    (hβ : 0 < β) (hy : y = Optimization.metricProj Z (v - (β * (posPart (g v) / ‖d‖ ^ 2)) • d))
    (hz : zBar ∈ Z) (hgz : posPart (g zBar) = 0) :
    ‖y - zBar‖ ^ 2 ≤
      ‖v - zBar‖ ^ 2 - β * (2 - β) * ((posPart (g v)) ^ 2 / ‖d‖ ^ 2) := by
  set t : ℝ := β * (posPart (g v) / ‖d‖ ^ 2)
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_norm_pos
  have ht_nonneg : 0 ≤ t := mul_nonneg hβ.le (div_nonneg (posPart_nonneg _) hd_sq_pos.le)
  have hproj_sq : ‖y - zBar‖ ^ 2 ≤ ‖(v - t • d) - zBar‖ ^ 2 := by
    rw [hy]
    have h := norm_metricProj_sub_sq_le hZ_cl hZ_cvx (v - t • d) hz
    linarith [sq_nonneg ‖Optimization.metricProj Z (v - t • d) - (v - t • d)‖]
  have hexpand : ‖(v - t • d) - zBar‖ ^ 2 =
      ‖v - zBar‖ ^ 2 - 2 * t * ⟪v - zBar, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
    rw [show (v - t • d) - zBar = (v - zBar) - t • d by abel, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg ht_nonneg, real_inner_smul_right]
    ring
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hd zBar
  rw [hgz] at hsub
  have hinner_ge : posPart (g v) ≤ ⟪v - zBar, d⟫_ℝ := by
    have hneg : -⟪d, zBar - v⟫_ℝ = ⟪v - zBar, d⟫_ℝ := by
      rw [← inner_neg_right, neg_sub, real_inner_comm]
    linarith
  have hmul_inner : 2 * t * posPart (g v) ≤ 2 * t * ⟪v - zBar, d⟫_ℝ :=
    mul_le_mul_of_nonneg_left hinner_ge (by positivity)
  have halg : -2 * t * posPart (g v) + t ^ 2 * ‖d‖ ^ 2 =
      -(β * (2 - β) * ((posPart (g v)) ^ 2 / ‖d‖ ^ 2)) := by
    dsimp [t]
    field_simp [hd_sq_pos.ne']
    ring
  linarith

end CoreInequalities

end Papers.arxiv_1903_02117
