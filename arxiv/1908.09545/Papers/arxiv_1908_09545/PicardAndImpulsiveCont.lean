module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Picard Operators, Impulsive Piecewise Continuity, and Semigroup Growth Bounds

Foundational definitions and lemmas from Section 2 of Pallavi U. Shikhare, Kishor D. Kucche, and
J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential
Equations* (`main.tex`, lines 128–179):

1. **Picard operators and contraction data dependence**: `IsPicardOperator` (with `_def` and
   `_iff`), `IsPicardOperator.of_contractingWith`, `contractingWith_dist_fixedPoint_le`, and
   `contractingWith_existsUnique_fixedPt_and_dist_le`.
2. **Impulsive piecewise continuous functions**: `IsImpulsiveContOn` (with `_def` and `_iff`),
   `IsImpulsiveContOn.of_continuousOn`, closure under restriction, jump-set enlargement,
   congruence, algebraic operations (`add`, `neg`, `sub`, `const_smul`, `smul`, `norm`), norm
   boundedness on compact intervals (`IsImpulsiveContOn.exists_bound_norm_Icc`), Bochner
   measurability and integrability (`IsImpulsiveContOn.aestronglyMeasurable_Icc`,
   `IsImpulsiveContOn.integrableOn_Icc`), and closure under uniform convergence
   (`IsImpulsiveContOn.of_tendstoUniformlyOn`).
3. **$C_0$-semigroup exponential growth bounds**:
   `stronglyContinuousSemigroup_existsGrowthBound_nonneg` and
   `stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`.

## Main declarations

- `Papers.arxiv_1908_09545.IsPicardOperator`, `isPicardOperator_def`, `isPicardOperator_iff`,
  `IsPicardOperator.of_contractingWith`, `contractingWith_dist_fixedPoint_le`,
  `contractingWith_existsUnique_fixedPt_and_dist_le`
- `Papers.arxiv_1908_09545.IsImpulsiveContOn`, `isImpulsiveContOn_def`, `isImpulsiveContOn_iff`,
  `IsImpulsiveContOn.of_continuousOn`, `IsImpulsiveContOn.exists_bound_norm_Icc`,
  `IsImpulsiveContOn.aestronglyMeasurable_Icc`, `IsImpulsiveContOn.integrableOn_Icc`,
  `IsImpulsiveContOn.of_tendstoUniformlyOn`
- `Papers.arxiv_1908_09545.stronglyContinuousSemigroup_existsGrowthBound_nonneg`,
  `stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`

## Source correspondence

-  (Section 2, Definition 2.1): `IsPicardOperator`,
  `IsPicardOperator.of_contractingWith`.
-  (Section 2, Theorem 2.1): `contractingWith_dist_fixedPoint_le`,
  `contractingWith_existsUnique_fixedPt_and_dist_le`.
- Section 2, `PC` space: `IsImpulsiveContOn` and its algebraic/measure-theoretic API.
-  (Section 2, Theorem 2.4):
  `stronglyContinuousSemigroup_existsGrowthBound_nonneg`,
  `stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`.

## Formalization Notes

In `main.tex` (Section 2):
-  assumes `\rho > 0`; `0 \le \rho` already follows from the distance bound and
  positivity is unneeded in the proof, so `contractingWith_existsUnique_fixedPt_and_dist_le` omits
  `0 < \rho`.
-/

public section

namespace Papers.arxiv_1908_09545

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

/-! ### 1. Picard operators and contraction data dependence -/

section PicardOperators

/-- A self-map `A : X → X` on a metric space is a *Picard operator* if it has a unique fixed point
`w` to which every Picard orbit `n ↦ A^[n] w₀` converges. -/
def IsPicardOperator {X : Type*} [MetricSpace X] (A : X → X) : Prop :=
  ∃ w : X, (∀ v : X, A v = v ↔ v = w) ∧
    ∀ w₀ : X, Filter.Tendsto (fun n : ℕ ↦ A^[n] w₀) Filter.atTop (𝓝 w)

/-- Definitional unfolding of `IsPicardOperator`. -/
theorem isPicardOperator_def {X : Type*} [MetricSpace X] (A : X → X) :
    IsPicardOperator A ↔
      ∃ w : X, (∀ v : X, A v = v ↔ v = w) ∧
        ∀ w₀ : X, Filter.Tendsto (fun n : ℕ ↦ A^[n] w₀) Filter.atTop (𝓝 w) :=
  Iff.rfl

@[simp, grind =]
theorem isPicardOperator_iff {X : Type*} [MetricSpace X] (A : X → X) :
    IsPicardOperator A ↔
      ∃ w : X, (∀ v : X, A v = v ↔ v = w) ∧
        ∀ w₀ : X, Filter.Tendsto (fun n : ℕ ↦ A^[n] w₀) Filter.atTop (𝓝 w) :=
  Iff.rfl

/-- Every contraction on a nonempty complete metric space is a Picard operator. -/
theorem IsPicardOperator.of_contractingWith {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {α : ℝ≥0} {A : X → X} (hA : ContractingWith α A) :
    IsPicardOperator A := by
  refine ⟨hA.fixedPoint A, fun v ↦ ⟨fun hv ↦ hA.fixedPoint_unique hv, ?_⟩,
    fun w₀ ↦ hA.tendsto_iterate_fixedPoint w₀⟩
  rintro rfl
  exact hA.fixedPoint_isFixedPt

/-- Quantitative data-dependence estimate for fixed points: if `A` is an `α`-contraction and
`dist (A w) (B w) ≤ ρ` uniformly on `Y`, then any fixed points `wA` of `A` and `wB` of `B`
satisfy `dist wA wB ≤ ρ / (1 - α)`. -/
theorem contractingWith_dist_fixedPoint_le {Y : Type*} [MetricSpace Y] {A B : Y → Y} {α : ℝ≥0}
    (hA : ContractingWith α A) {wA wB : Y} (hwA : A wA = wA) (hwB : B wB = wB)
    {ρ : ℝ} (hρ : ∀ w : Y, dist (A w) (B w) ≤ ρ) :
    dist wA wB ≤ ρ / (1 - (α : ℝ)) := by
  have hle : dist wA wB ≤ (α : ℝ) * dist wA wB + ρ :=
    calc dist wA wB = dist (A wA) (B wB) := by rw [hwA, hwB]
      _ ≤ dist (A wA) (A wB) + dist (A wB) (B wB) := dist_triangle _ _ _
      _ ≤ (α : ℝ) * dist wA wB + ρ := add_le_add (hA.dist_le_mul wA wB) (hρ wB)
  have hmul : (1 - (α : ℝ)) * dist wA wB ≤ ρ := by linarith
  exact (le_div_iff₀ hA.one_sub_K_pos).2 (by linarith)

/-- Existence and uniqueness of the fixed point of a contraction `A` on a nonempty complete metric
space, together with its Picard-operator property and distance estimate to any fixed point of a
`ρ`-close operator `B`. -/
theorem contractingWith_existsUnique_fixedPt_and_dist_le {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [Nonempty Y] {A B : Y → Y} {α : ℝ≥0}
    (hA : ContractingWith α A) {wB : Y} (hwB : B wB = wB)
    {ρ : ℝ} (hρ : ∀ w : Y, dist (A w) (B w) ≤ ρ) :
    ∃ wA : Y, (∀ v : Y, A v = v ↔ v = wA) ∧ IsPicardOperator A ∧
      dist wA wB ≤ ρ / (1 - (α : ℝ)) := by
  refine ⟨hA.fixedPoint A, fun v ↦ ⟨fun hv ↦ hA.fixedPoint_unique hv, ?_⟩,
    IsPicardOperator.of_contractingWith hA,
    contractingWith_dist_fixedPoint_le hA hA.fixedPoint_isFixedPt hwB hρ⟩
  rintro rfl
  exact hA.fixedPoint_isFixedPt

end PicardOperators

/-! ### 2. Impulsive piecewise continuous functions -/

/-- A function `u : ℝ → X` is *impulsive piecewise continuous* on `J` with impulse set `S` if it
is continuous within `J` at every `t ∈ J \ S`, and at every `t ∈ J ∩ S` it is left-continuous
within `J ∩ Iic t` and has a finite right limit within `J ∩ Ioi t`. -/
def IsImpulsiveContOn {X : Type*} [TopologicalSpace X] (J S : Set ℝ) (u : ℝ → X) : Prop :=
  (∀ t ∈ J, t ∉ S → ContinuousWithinAt u J t) ∧
    (∀ t ∈ J, t ∈ S → ContinuousWithinAt u (J ∩ Set.Iic t) t ∧
      ∃ l : X, Filter.Tendsto u (𝓝[J ∩ Set.Ioi t] t) (𝓝 l))

/-- Definitional unfolding of `IsImpulsiveContOn`. -/
theorem isImpulsiveContOn_def {X : Type*} [TopologicalSpace X] (J S : Set ℝ) (u : ℝ → X) :
    IsImpulsiveContOn J S u ↔
      (∀ t ∈ J, t ∉ S → ContinuousWithinAt u J t) ∧
        (∀ t ∈ J, t ∈ S → ContinuousWithinAt u (J ∩ Set.Iic t) t ∧
          ∃ l : X, Filter.Tendsto u (𝓝[J ∩ Set.Ioi t] t) (𝓝 l)) :=
  Iff.rfl

@[simp, grind =]
theorem isImpulsiveContOn_iff {X : Type*} [TopologicalSpace X] (J S : Set ℝ) (u : ℝ → X) :
    IsImpulsiveContOn J S u ↔
      (∀ t ∈ J, t ∉ S → ContinuousWithinAt u J t) ∧
        (∀ t ∈ J, t ∈ S → ContinuousWithinAt u (J ∩ Set.Iic t) t ∧
          ∃ l : X, Filter.Tendsto u (𝓝[J ∩ Set.Ioi t] t) (𝓝 l)) :=
  Iff.rfl

namespace IsImpulsiveContOn

/-- Any function continuous on `J` is impulsive piecewise continuous on `J` for any impulse
set `S`. -/
theorem of_continuousOn {X : Type*} [TopologicalSpace X]
    {J S : Set ℝ} {u : ℝ → X} (hu : ContinuousOn u J) :
    IsImpulsiveContOn J S u :=
  ⟨fun t ht _ ↦ hu t ht, fun t ht _ ↦
    ⟨(hu t ht).mono Set.inter_subset_left, u t, (hu t ht).mono Set.inter_subset_left⟩⟩

section Topological

variable {X : Type*} [TopologicalSpace X] {J J' S S' : Set ℝ} {u v : ℝ → X}

/-- Continuity within `J` at a non-impulse point `t ∈ J \ S`. -/
theorem continuousWithinAt_of_notMem (hu : IsImpulsiveContOn J S u) {t : ℝ}
    (ht : t ∈ J) (htS : t ∉ S) : ContinuousWithinAt u J t :=
  hu.1 t ht htS

/-- Left continuity within `J ∩ Iic t` at an impulse point `t ∈ J ∩ S`. -/
theorem continuousWithinAt_left_of_mem (hu : IsImpulsiveContOn J S u) {t : ℝ}
    (ht : t ∈ J) (htS : t ∈ S) : ContinuousWithinAt u (J ∩ Set.Iic t) t :=
  (hu.2 t ht htS).1

/-- Existence of a right limit within `J ∩ Ioi t` at an impulse point `t ∈ J ∩ S`. -/
theorem exists_tendsto_right_of_mem (hu : IsImpulsiveContOn J S u) {t : ℝ}
    (ht : t ∈ J) (htS : t ∈ S) :
    ∃ l : X, Filter.Tendsto u (𝓝[J ∩ Set.Ioi t] t) (𝓝 l) :=
  (hu.2 t ht htS).2

/-- An impulsive piecewise continuous function on `J` with impulse set `S` is continuous on
`J \ S`. -/
theorem continuousOn_diff (hu : IsImpulsiveContOn J S u) : ContinuousOn u (J \ S) :=
  fun _ ht ↦ (hu.continuousWithinAt_of_notMem ht.1 ht.2).mono Set.sdiff_subset

/-- Restriction to an arbitrary subset `J' ⊆ J`. -/
theorem mono (hu : IsImpulsiveContOn J S u) (hJ : J' ⊆ J) : IsImpulsiveContOn J' S u := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem (hJ ht) htS).mono hJ,
    fun t ht htS ↦ ⟨(hu.continuousWithinAt_left_of_mem (hJ ht) htS).mono
      (Set.inter_subset_inter_left (Set.Iic t) hJ), ?_⟩⟩
  obtain ⟨l, hl⟩ := hu.exists_tendsto_right_of_mem (hJ ht) htS
  exact ⟨l, hl.mono_left (nhdsWithin_mono t (Set.inter_subset_inter_left (Set.Ioi t) hJ))⟩

/-- Enlarging the permitted impulse set preserves `IsImpulsiveContOn`. -/
theorem mono_jumps (hu : IsImpulsiveContOn J S u) (hS : S ⊆ S') : IsImpulsiveContOn J S' u := by
  refine ⟨fun t ht htS' ↦ hu.continuousWithinAt_of_notMem ht (fun h ↦ htS' (hS h)),
    fun t ht _ ↦ ?_⟩
  by_cases htS : t ∈ S
  · exact ⟨hu.continuousWithinAt_left_of_mem ht htS, hu.exists_tendsto_right_of_mem ht htS⟩
  · have hcont := hu.continuousWithinAt_of_notMem ht htS
    exact ⟨hcont.mono Set.inter_subset_left, u t, hcont.mono Set.inter_subset_left⟩

/-- Congruence on `J` preserves `IsImpulsiveContOn`. -/
theorem congr (hu : IsImpulsiveContOn J S u) (huv : Set.EqOn v u J) :
    IsImpulsiveContOn J S v := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).congr (fun _ hx ↦ huv hx)
    (huv ht), fun t ht htS ↦ ⟨(hu.continuousWithinAt_left_of_mem ht htS).congr
      (fun _ hx ↦ huv hx.1) (huv ht), ?_⟩⟩
  obtain ⟨l, hl⟩ := hu.exists_tendsto_right_of_mem ht htS
  exact ⟨l, hl.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (huv hx.1).symm)⟩

end Topological

section Algebraic

/-- Sum of two impulsive piecewise continuous functions. -/
theorem add {X : Type*} [TopologicalSpace X] [Add X] [ContinuousAdd X]
    {J S : Set ℝ} {u v : ℝ → X}
    (hu : IsImpulsiveContOn J S u) (hv : IsImpulsiveContOn J S v) :
    IsImpulsiveContOn J S (u + v) := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).add
    (hv.continuousWithinAt_of_notMem ht htS), fun t ht htS ↦ ?_⟩
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  obtain ⟨lv, hlv⟩ := hv.exists_tendsto_right_of_mem ht htS
  exact ⟨(hu.continuousWithinAt_left_of_mem ht htS).add
    (hv.continuousWithinAt_left_of_mem ht htS), lu + lv, hlu.add hlv⟩

/-- Negation of an impulsive piecewise continuous function. -/
theorem neg {X : Type*} [TopologicalSpace X] [Neg X] [ContinuousNeg X]
    {J S : Set ℝ} {u : ℝ → X} (hu : IsImpulsiveContOn J S u) :
    IsImpulsiveContOn J S (-u) := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).neg, fun t ht htS ↦ ?_⟩
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  exact ⟨(hu.continuousWithinAt_left_of_mem ht htS).neg, -lu, hlu.neg⟩

/-- Difference of two impulsive piecewise continuous functions. -/
theorem sub {X : Type*} [TopologicalSpace X] [Sub X] [ContinuousSub X]
    {J S : Set ℝ} {u v : ℝ → X}
    (hu : IsImpulsiveContOn J S u) (hv : IsImpulsiveContOn J S v) :
    IsImpulsiveContOn J S (u - v) := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).sub
    (hv.continuousWithinAt_of_notMem ht htS), fun t ht htS ↦ ?_⟩
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  obtain ⟨lv, hlv⟩ := hv.exists_tendsto_right_of_mem ht htS
  exact ⟨(hu.continuousWithinAt_left_of_mem ht htS).sub
    (hv.continuousWithinAt_left_of_mem ht htS), lu - lv, hlu.sub hlv⟩

/-- Constant scalar multiple of an impulsive piecewise continuous function. -/
theorem const_smul {𝕜 X : Type*} [TopologicalSpace X] [SMul 𝕜 X] [ContinuousConstSMul 𝕜 X]
    {J S : Set ℝ} {u : ℝ → X} (hu : IsImpulsiveContOn J S u) (c : 𝕜) :
    IsImpulsiveContOn J S (fun t ↦ c • u t) := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).const_smul c,
    fun t ht htS ↦ ?_⟩
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  exact ⟨(hu.continuousWithinAt_left_of_mem ht htS).const_smul c, c • lu, hlu.const_smul c⟩

/-- Pointwise scalar product of two impulsive piecewise continuous functions. -/
theorem smul {𝕜 X : Type*} [TopologicalSpace 𝕜] [TopologicalSpace X] [SMul 𝕜 X]
    [ContinuousSMul 𝕜 X] {J S : Set ℝ} {c : ℝ → 𝕜} {u : ℝ → X}
    (hc : IsImpulsiveContOn J S c) (hu : IsImpulsiveContOn J S u) :
    IsImpulsiveContOn J S (fun t ↦ c t • u t) := by
  refine ⟨fun t ht htS ↦ (hc.continuousWithinAt_of_notMem ht htS).smul
    (hu.continuousWithinAt_of_notMem ht htS), fun t ht htS ↦ ?_⟩
  obtain ⟨lc, hlc⟩ := hc.exists_tendsto_right_of_mem ht htS
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  exact ⟨(hc.continuousWithinAt_left_of_mem ht htS).smul
    (hu.continuousWithinAt_left_of_mem ht htS), lc • lu, hlc.smul hlu⟩

/-- Norm of an impulsive piecewise continuous function. -/
theorem norm {X : Type*} [SeminormedAddCommGroup X] {J S : Set ℝ} {u : ℝ → X}
    (hu : IsImpulsiveContOn J S u) :
    IsImpulsiveContOn J S (fun t ↦ ‖u t‖) := by
  refine ⟨fun t ht htS ↦ (hu.continuousWithinAt_of_notMem ht htS).norm, fun t ht htS ↦ ?_⟩
  obtain ⟨lu, hlu⟩ := hu.exists_tendsto_right_of_mem ht htS
  exact ⟨(hu.continuousWithinAt_left_of_mem ht htS).norm, ‖lu‖, hlu.norm⟩

end Algebraic

section BoundsAndMeasure

/-- Every impulsive piecewise continuous function on a compact interval `[a, b]` is bounded in
norm on `[a, b]`, without requiring finiteness or countability of `S`. -/
theorem exists_bound_norm_Icc {X : Type*} [SeminormedAddCommGroup X] {a b : ℝ} {S : Set ℝ}
    {u : ℝ → X} (hu : IsImpulsiveContOn (Set.Icc a b) S u) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ C := by
  classical
  have hlocal : ∀ t : ℝ,
      ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ,
        t ∈ Set.Icc a b → ∀ s ∈ Metric.ball t δ ∩ Set.Icc a b, ‖u s‖ ≤ M := by
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · by_cases htS : t ∈ S
      · obtain ⟨δ₁, hδ₁, h₁⟩ :=
          Metric.tendsto_nhdsWithin_nhds.mp (hu.continuousWithinAt_left_of_mem ht htS).norm
            1 one_pos
        obtain ⟨l, hl⟩ := hu.exists_tendsto_right_of_mem ht htS
        obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl.norm 1 one_pos
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (‖u t‖ + 1) (‖l‖ + 1),
          fun _ s ⟨hsB, hsI⟩ ↦ ?_⟩
        rw [Metric.mem_ball] at hsB
        rcases le_or_gt s t with hst | hst
        · have hd := h₁ ⟨hsI, hst⟩ (lt_of_lt_of_le hsB (min_le_left _ _))
          rw [Real.dist_eq, abs_lt] at hd
          exact le_trans (by linarith) (le_max_left _ _)
        · have hd := h₂ ⟨hsI, hst⟩ (lt_of_lt_of_le hsB (min_le_right _ _))
          rw [Real.dist_eq, abs_lt] at hd
          exact le_trans (by linarith) (le_max_right _ _)
      · obtain ⟨δ, hδ, h⟩ :=
          Metric.tendsto_nhdsWithin_nhds.mp (hu.continuousWithinAt_of_notMem ht htS).norm
            1 one_pos
        refine ⟨δ, hδ, ‖u t‖ + 1, fun _ s ⟨hsB, hsI⟩ ↦ ?_⟩
        have hd := h hsI (Metric.mem_ball.mp hsB)
        rw [Real.dist_eq, abs_lt] at hd
        linarith
    · exact ⟨1, one_pos, 0, fun h ↦ absurd h ht⟩
  choose δ hδ M hM using hlocal
  have hcover : Set.Icc a b ⊆ ⋃ t ∈ Set.Icc a b, Metric.ball t (δ t) :=
    fun t ht ↦ Set.mem_biUnion ht (Metric.mem_ball_self (hδ t))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ ↦ Metric.isOpen_ball) hcover
  refine ⟨∑ t ∈ hF_fin.toFinset, max (M t) 0, fun s hs ↦ ?_⟩
  obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.mp (hF_cov hs)
  have htFin : t ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr htF
  have hle : ‖u s‖ ≤ max (M t) 0 := (hM t (hF_sub htF) s ⟨hst, hs⟩).trans (le_max_left _ _)
  exact hle.trans (Finset.single_le_sum (fun x _ ↦ le_max_right (M x) 0) htFin)

/-- An impulsive piecewise continuous function on `[a, b]` with countably many discontinuities in
`[a, b]` is almost everywhere strongly measurable with respect to Lebesgue measure on `[a, b]`. -/
theorem aestronglyMeasurable_Icc {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {a b : ℝ} {S : Set ℝ}
    {u : ℝ → X} (hu : IsImpulsiveContOn (Set.Icc a b) S u)
    (hS : (S ∩ Set.Icc a b).Countable) :
    AEStronglyMeasurable u (volume.restrict (Set.Icc a b)) := by
  have heq : Set.Icc a b \ S = Set.Icc a b \ (S ∩ Set.Icc a b) := by ext t; simp
  have hm : MeasurableSet (Set.Icc a b \ S) := by
    rw [heq]; exact measurableSet_Icc.diff hS.measurableSet
  have hae : (Set.Icc a b \ S : Set ℝ) =ᵐ[volume] Set.Icc a b := by
    rw [heq]; exact sdiff_null_ae_eq_self (hS.measure_zero volume)
  rw [← Measure.restrict_congr_set hae]
  exact hu.continuousOn_diff.aestronglyMeasurable hm

/-- An impulsive piecewise continuous function into a normed group on `[a, b]` with countably
many discontinuities in `[a, b]` is Bochner integrable on `[a, b]`. -/
theorem integrableOn_Icc {X : Type*} [NormedAddCommGroup X] {a b : ℝ} {S : Set ℝ}
    {u : ℝ → X} (hu : IsImpulsiveContOn (Set.Icc a b) S u)
    (hS : (S ∩ Set.Icc a b).Countable) :
    IntegrableOn u (Set.Icc a b) := by
  obtain ⟨C, hC⟩ := hu.exists_bound_norm_Icc
  exact ⟨hu.aestronglyMeasurable_Icc hS,
    .restrict_of_bounded (C := C) isCompact_Icc.measure_lt_top
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hC))⟩

/-- The uniform limit on `J` of impulsive piecewise continuous functions with impulse set `S`
into a complete metric space is again impulsive piecewise continuous on `J` with impulse set
`S`. -/
theorem of_tendstoUniformlyOn {X : Type*} [MetricSpace X] [CompleteSpace X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {J S : Set ℝ} {F : ι → ℝ → X} {u : ℝ → X}
    (hlim : TendstoUniformlyOn F u l J) (hF : ∀ i, IsImpulsiveContOn J S (F i)) :
    IsImpulsiveContOn J S u := by
  classical
  have hcont_within : ∀ {K : Set ℝ} {t : ℝ}, K ⊆ J → t ∈ K →
      (∀ i, ContinuousWithinAt (F i) K t) → ContinuousWithinAt u K t := by
    intro K t hKJ htK hcF
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hlim (ε / 3) (by positivity)).exists
    obtain ⟨δ, hδ, hFi⟩ := Metric.continuousWithinAt_iff.mp (hcF i) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun y hyK hyd ↦ ?_⟩
    have h1 : dist (u y) (F i y) < ε / 3 := hi y (hKJ hyK)
    have h2 : dist (F i y) (F i t) < ε / 3 := hFi hyK hyd
    have h3 : dist (F i t) (u t) < ε / 3 := by rw [dist_comm]; exact hi t (hKJ htK)
    calc dist (u y) (u t)
        ≤ dist (u y) (F i y) + dist (F i y) (u t) := dist_triangle _ _ _
      _ ≤ dist (u y) (F i y) + (dist (F i y) (F i t) + dist (F i t) (u t)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring
  refine ⟨fun t ht htS ↦ hcont_within Set.Subset.rfl ht
    (fun i ↦ (hF i).continuousWithinAt_of_notMem ht htS), fun t ht htS ↦ ?_⟩
  refine ⟨hcont_within Set.inter_subset_left ⟨ht, le_rfl⟩
    (fun i ↦ (hF i).continuousWithinAt_left_of_mem ht htS), ?_⟩
  rcases eq_or_neBot (𝓝[J ∩ Set.Ioi t] t) with hbot | _
  · exact ⟨u t, by simp [hbot]⟩
  · choose L hL using fun i ↦ (hF i).exists_tendsto_right_of_mem ht htS
    have hcauchy : Cauchy (Filter.map L l) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.NeBot.map inferInstance L, fun ε hε ↦ ?_⟩
      let s : Set ι := {i | ∀ y ∈ J, dist (u y) (F i y) < ε / 3}
      have hs : s ∈ l := Metric.tendstoUniformlyOn_iff.mp hlim (ε / 3) (by positivity)
      refine ⟨L '' s, Filter.image_mem_map hs, ?_⟩
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      have hdist_ev : ∀ᶠ y in 𝓝[J ∩ Set.Ioi t] t, dist (F i y) (F j y) ≤ 2 * (ε / 3) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have h1 : dist (F i y) (u y) < ε / 3 := by rw [dist_comm]; exact hi y hy.1
        have h2 : dist (u y) (F j y) < ε / 3 := hj y hy.1
        exact (dist_triangle (F i y) (u y) (F j y)).trans (by linarith)
      have hle : dist (L i) (L j) ≤ 2 * (ε / 3) :=
        le_of_tendsto ((hL i).dist (hL j)) hdist_ev
      linarith
    obtain ⟨l₀, hl₀⟩ := CompleteSpace.complete hcauchy
    refine ⟨l₀, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hL_ev := (Metric.tendsto_nhds.mp hl₀) (ε / 3) (by positivity)
    have hu_ev := Metric.tendstoUniformlyOn_iff.mp hlim (ε / 3) (by positivity)
    obtain ⟨i, hiL, hiU⟩ := (hL_ev.and hu_ev).exists
    have hFi := (Metric.tendsto_nhds.mp (hL i)) (ε / 3) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hFi] with y hy hFy
    have h1 : dist (u y) (F i y) < ε / 3 := hiU y hy.1
    calc dist (u y) l₀
        ≤ dist (u y) (F i y) + dist (F i y) l₀ := dist_triangle _ _ _
      _ ≤ dist (u y) (F i y) + (dist (F i y) (L i) + dist (L i) l₀) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add hFy hiL)
      _ = ε := by ring

end BoundsAndMeasure

end IsImpulsiveContOn

/-! ### 3. C₀-semigroup exponential growth bounds -/

section SemigroupGrowth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every $C_0$-semigroup on a Banach space admits an exponential growth bound `(ω, M)` with
`ω ≥ 0` and `M ≥ 1`. -/
theorem stronglyContinuousSemigroup_existsGrowthBound_nonneg
    (S : StronglyContinuousSemigroup X) :
    ∃ ω ≥ 0, ∃ M ≥ 1, S.HasGrowthBound ω M := by
  obtain ⟨ω, M, hω, hb⟩ := S.existsGrowthBound_ge_omega 0
  exact ⟨ω, hω, M, hb.one_le, hb⟩

/-- Every $C_0$-semigroup on a Banach space is uniformly bounded in operator norm on every compact
interval `[0, b]` (`b ≥ 0`) by a constant `M ≥ 1`. -/
theorem stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc
    (S : StronglyContinuousSemigroup X) (b : ℝ) (hb : 0 ≤ b) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M := by
  obtain ⟨ω, hω, M, hM1, hbound⟩ := stronglyContinuousSemigroup_existsGrowthBound_nonneg S
  refine ⟨M * Real.exp (ω * b), ?_, fun t ht ↦ ?_⟩
  · have hexp : 1 ≤ Real.exp (ω * b) := Real.one_le_exp (mul_nonneg hω hb)
    nlinarith
  · exact (hbound.bound t ht.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hω))
        (zero_le_one.trans hM1))

end SemigroupGrowth

end Papers.arxiv_1908_09545

end
