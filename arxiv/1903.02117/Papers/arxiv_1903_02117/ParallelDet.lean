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

public import Papers.arxiv_1903_02117.Problem
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef

/-!
# Parallel Minibatch Subgradient Algorithm: Deterministic Step Analysis and Linear Example

Deterministic one-step descent inequalities, minibatch total variation and overlap parameters,
trajectory specification, and the linear-inequality spectral bound for the parallel random
minibatch subgradient method on `EuclideanSpace ℝ (Fin n)`, formalized under standard Lean axioms.

## Main declarations

- **Parallel updates & trajectory**: `IsParallelFeasStep`, `isParallelFeasStep_def`,
  `isParallelFeasStep_iff`, `IsParallelFeasStep.dk_spec`, `IsParallelFeasStep.zk_eq`,
  `IsParallelFeasStep.xk_eq`, `IsParallelFeasStep.dk_ne_zero`,
  `IsParallelFeasStep.zk_eq_of_posPart_eq_zero`, `IsParallelFeasStep.x_mem_Y`,
  `IsParallelFeasStep.dk_norm_le`, `IsParallelTraj`, `isParallelTraj_def`, `isParallelTraj_iff`,
  `IsParallelTraj.x0_mem`, `IsParallelTraj.sf_mem`, `IsParallelTraj.v_eq`,
  `IsParallelTraj.feasStep`, `IsParallelTraj.x_meas`, `IsParallelTraj.v_meas`,
  `IsParallelTraj.g_meas`, `IsParallelTraj.x_mem_Y`, `IsParallelTraj.v_mem_Y`.
- **Total variation & overlap parameter**: `minibatchTotalVar`, `minibatchTotalVar_def`,
  `minibatchTotalVar_nonneg`, `minibatchTotalVar_eq`, `stepOverlapCoeff`, `stepOverlapCoeff_def`,
  `stepOverlapCoeff_nonneg`, `stepOverlapCoeff_le_one`,
  `norm_avg_grad_sq_eq_stepOverlapCoeff_mul`, `norm_avg_grad_sq_le_mul`,
  `minibatchTotalVar_ge_of_stepOverlapCoeff_le`.
- **Deterministic convergence lemmas**: `lem_xiter_point`, `lem_xiter`, `lem_xiter1_point`,
  `lem_xiter1`, `lem_mainiter`, `IsParallelTraj.lem_mainiter`.
- **Linear inequality example**: `linearConstraint`, `linearConstraint_def`,
  `convexOn_linearConstraint`, `hilbertSubdiff_linearConstraint_eq_singleton`,
  `hasBoundedSubgradOn_linearConstraint`, `dk_eq_of_isParallelFeasStep_linearConstraint`,
  `rowMatrix`, `rowMatrix_def`, `gramMatrix`, `gramMatrix_def`, `gramMatrix_eq_mul_transpose`,
  `isHermitian_gramMatrix`, `trace_gramMatrix_eq_card`, `eigenvalues_gramMatrix_nonneg`,
  `rank_gramMatrix_eq_rank_rowMatrix`, `maxEigGram`, `maxEigGram_def`,
  `norm_sum_smul_sq_le_maxEigGram`, `stepOverlapCoeff_linear_le_maxEig_div`,
  `maxEigGram_div_pos_of_two_le_rank`, `maxEigGram_div_lt_one_of_two_le_rank`, `eq_LNlin`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 195–232, 360–486,
and 679–700):
- Parallel method Eqs. (2a)–(2c): `IsParallelFeasStep`, `IsParallelTraj`.
- Minibatch total variation `V_N(v_k)`: `minibatchTotalVar`, `minibatchTotalVar_eq`.
- Overlap coefficient Eq. (13): `stepOverlapCoeff`.
- Feasibility contraction Eq. (12) and Lemma 4: `lem_xiter_point`, `lem_xiter`.
- Overlap-dependent feasibility contraction Lemma 5: `lem_xiter1_point`, `lem_xiter1`.
- Combined deterministic one-step recurrence Lemma 6: `lem_mainiter`.
- Linear inequality example Section 2.3 and Eq. (27): `linearConstraint`, `rowMatrix`,
  `gramMatrix`, `maxEigGram`, `stepOverlapCoeff_linear_le_maxEig_div`,
  `maxEigGram_div_lt_one_of_two_le_rank`, `eq_LNlin`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix MeasureTheory

namespace Papers.arxiv_1903_02117

/-! ### 1. Parallel feasibility step and trajectory -/

section ParallelUpdates

/-- Single parallel minibatch feasibility update from `vk` to `xk` using sampled constraint
indices `ωk : Fin N → 𝒜`, Polyak subgradient directions `dk`, individual projections `zk`,
stepsize `β`, and final metric projection onto `Y`. -/
def IsParallelFeasStep {n N : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) (vk xk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (zk dk : Fin N → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin N,
    if 0 < posPart (g (ωk i) vk) then
      dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) vk
    else dk i ≠ 0) ∧
    (∀ i : Fin N, zk i = vk - (β * posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i) ∧
    xk = Optimization.metricProj Y ((1 / (N : ℝ)) • ∑ i : Fin N, zk i)

/-- Definitional unfolding of `IsParallelFeasStep`. -/
theorem isParallelFeasStep_def {n N : ℕ} {𝒜 : Type*}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (vk xk : EuclideanSpace ℝ (Fin n)) (ωk : Fin N → 𝒜)
    (zk dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    IsParallelFeasStep Y g β vk xk ωk zk dk =
      ((∀ i : Fin N,
        if 0 < posPart (g (ωk i) vk) then
          dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) vk
        else dk i ≠ 0) ∧
        (∀ i : Fin N, zk i = vk - (β * posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i) ∧
        xk = Optimization.metricProj Y ((1 / (N : ℝ)) • ∑ i : Fin N, zk i)) := rfl

/-- Characterization of `IsParallelFeasStep`. -/
@[simp, grind =]
theorem isParallelFeasStep_iff {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)} :
    IsParallelFeasStep Y g β vk xk ωk zk dk ↔
      (∀ i : Fin N,
        if 0 < posPart (g (ωk i) vk) then
          dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) vk
        else dk i ≠ 0) ∧
        (∀ i : Fin N, zk i = vk - (β * posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i) ∧
        xk = Optimization.metricProj Y ((1 / (N : ℝ)) • ∑ i : Fin N, zk i) := Iff.rfl

section FeasStepAccessors

variable {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} {vk xk : EuclideanSpace ℝ (Fin n)}
  {ωk : Fin N → 𝒜} {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
  (hStep : IsParallelFeasStep Y g β vk xk ωk zk dk)

include hStep

/-- Direction specification for each minibatch index `i` in `IsParallelFeasStep`. -/
theorem IsParallelFeasStep.dk_spec (i : Fin N) :
    if 0 < posPart (g (ωk i) vk) then
      dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) vk
    else dk i ≠ 0 :=
  hStep.1 i

/-- Individual feasibility update formula for `zk i` in `IsParallelFeasStep`. -/
theorem IsParallelFeasStep.zk_eq (i : Fin N) :
    zk i = vk - (β * posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i :=
  hStep.2.1 i

/-- Averaged projected update formula for `xk` in `IsParallelFeasStep`. -/
theorem IsParallelFeasStep.xk_eq :
    xk = Optimization.metricProj Y ((1 / (N : ℝ)) • ∑ i : Fin N, zk i) :=
  hStep.2.2

/-- When `posPart (g (ωk i) vk) = 0`, the individual feasibility iterate satisfies `zk i = vk`. -/
theorem IsParallelFeasStep.zk_eq_of_posPart_eq_zero {i : Fin N}
    (h0 : posPart (g (ωk i) vk) = 0) : zk i = vk := by
  simp [hStep.zk_eq i, h0]

/-- When `feasibleSet Y g` is nonempty, every direction `dk i` in `IsParallelFeasStep` is
nonzero. -/
theorem IsParallelFeasStep.dk_ne_zero (hne : (feasibleSet Y g).Nonempty) (i : Fin N) :
    dk i ≠ 0 := by
  have hspec := hStep.dk_spec i
  split_ifs at hspec with hpos
  · obtain ⟨y, hy⟩ := hne
    exact ne_zero_of_mem_hilbertSubdiff_posPart ⟨y, mem_feasibleSet_g_le hy (ωk i)⟩
      (posPart_pos_iff.mp hpos) hspec
  · exact hspec

/-- For `vk ∈ Y` and violated constraint `0 < posPart (g (ωk i) vk)`, `‖dk i‖ ≤ Mg` under
convexity and bounded subgradients of `g (ωk i)` on `Y`. -/
theorem IsParallelFeasStep.dk_norm_le {i : Fin N} {Mg : ℝ}
    (hg_cvx : ConvexOn ℝ Set.univ (g (ωk i)))
    (hg_bd : Optimization.HasBoundedSubgradOn Y (g (ωk i)) Mg) (hvk : vk ∈ Y)
    (hpos : 0 < posPart (g (ωk i) vk)) : ‖dk i‖ ≤ Mg := by
  have hspec := hStep.dk_spec i
  simp only [hpos, ↓reduceIte] at hspec
  exact norm_le_of_mem_hilbertSubdiff_posPart hg_cvx hg_bd hvk (posPart_pos_iff.mp hpos) hspec

/-- The post-feasibility iterate `xk` belongs to `Y` when `Y` is nonempty, closed, and convex. -/
theorem IsParallelFeasStep.x_mem_Y (hne : Y.Nonempty) (hY_cl : IsClosed Y)
    (hY_cvx : Convex ℝ Y) : xk ∈ Y := by
  rw [hStep.xk_eq]
  exact Optimization.metricProj_mem hne hY_cl hY_cvx _

end FeasStepAccessors

/-- Random parallel minibatch projection trajectory `(x, v, ω, z, d)` adapted to a filtration
`ℱ` on probability space `(Ω, m₀, P)`. -/
def IsParallelTraj {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin N → Ω → 𝒜)
    (z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ s, x 0 s ∈ Y) ∧
    (∀ u ∈ Y, sf u ∈ Optimization.hilbertSubdiff f u) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ s,
      v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ s,
      IsParallelFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun i ↦ z k i s)
        (fun i ↦ d k i s)) ∧
    (∀ k : ℕ, AEStronglyMeasurable[ℱ k] (x k) P) ∧
    (∀ k : ℕ, 1 ≤ k → AEStronglyMeasurable[ℱ (k - 1)] (v k) P) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ∀ y ∈ Y, AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P)

/-- Definitional unfolding of `IsParallelTraj`. -/
theorem isParallelTraj_def {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin N → Ω → 𝒜)
    (z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)) :
    IsParallelTraj P ℱ Y f g α β sf x v ω z d =
      ((∀ s, x 0 s ∈ Y) ∧
        (∀ u ∈ Y, sf u ∈ Optimization.hilbertSubdiff f u) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s))) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          IsParallelFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun i ↦ z k i s)
            (fun i ↦ d k i s)) ∧
        (∀ k : ℕ, AEStronglyMeasurable[ℱ k] (x k) P) ∧
        (∀ k : ℕ, 1 ≤ k → AEStronglyMeasurable[ℱ (k - 1)] (v k) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ∀ y ∈ Y,
          AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P)) := rfl

/-- Characterization of `IsParallelTraj`. -/
@[simp, grind =]
theorem isParallelTraj_iff {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
    {z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)} :
    IsParallelTraj P ℱ Y f g α β sf x v ω z d ↔
      (∀ s, x 0 s ∈ Y) ∧
        (∀ u ∈ Y, sf u ∈ Optimization.hilbertSubdiff f u) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s))) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          IsParallelFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun i ↦ z k i s)
            (fun i ↦ d k i s)) ∧
        (∀ k : ℕ, AEStronglyMeasurable[ℱ k] (x k) P) ∧
        (∀ k : ℕ, 1 ≤ k → AEStronglyMeasurable[ℱ (k - 1)] (v k) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ∀ y ∈ Y,
          AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P) := Iff.rfl

section TrajAccessors

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
  {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
  {α : ℕ → ℝ} {β : ℝ} {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}
  (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)

include hTraj

/-- Initial point membership `x 0 s ∈ Y` from `IsParallelTraj`. -/
theorem IsParallelTraj.x0_mem (s : Ω) : x 0 s ∈ Y := hTraj.1 s

/-- Subgradient selection `sf u ∈ ∂f(u)` on `Y` from `IsParallelTraj`. -/
theorem IsParallelTraj.sf_mem {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Y) :
    sf u ∈ Optimization.hilbertSubdiff f u :=
  hTraj.2.1 u hu

/-- Objective projected subgradient update equation for `k ≥ 1` from `IsParallelTraj`. -/
theorem IsParallelTraj.v_eq {k : ℕ} (hk : 1 ≤ k) (s : Ω) :
    v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s)) :=
  hTraj.2.2.1 k hk s

/-- Parallel feasibility step predicate at iteration `k ≥ 1` and sample `s` from
`IsParallelTraj`. -/
theorem IsParallelTraj.feasStep {k : ℕ} (hk : 1 ≤ k) (s : Ω) :
    IsParallelFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun i ↦ z k i s)
      (fun i ↦ d k i s) :=
  hTraj.2.2.2.1 k hk s

/-- Measurability of `x k` with respect to `ℱ k` from `IsParallelTraj`. -/
theorem IsParallelTraj.x_meas (k : ℕ) : AEStronglyMeasurable[ℱ k] (x k) P :=
  hTraj.2.2.2.2.1 k

/-- Pre-measurability of `v k` with respect to `ℱ (k - 1)` for `k ≥ 1` from `IsParallelTraj`. -/
theorem IsParallelTraj.v_meas {k : ℕ} (hk : 1 ≤ k) :
    AEStronglyMeasurable[ℱ (k - 1)] (v k) P :=
  hTraj.2.2.2.2.2.1 k hk

/-- Sample-wise measurability of `g (ω k i ·) y` for `k ≥ 1` and `y ∈ Y` from `IsParallelTraj`. -/
theorem IsParallelTraj.g_meas {k : ℕ} (hk : 1 ≤ k) (i : Fin N)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P :=
  hTraj.2.2.2.2.2.2 k hk i y hy

/-- Every iterate `x k s` belongs to `Y` when `Y` is closed and convex. -/
theorem IsParallelTraj.x_mem_Y (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (k : ℕ) (s : Ω) :
    x k s ∈ Y := by
  cases k with
  | zero => exact hTraj.x0_mem s
  | succ m =>
    exact (hTraj.feasStep (Nat.succ_pos m) s).x_mem_Y ⟨x 0 s, hTraj.x0_mem s⟩ hY_cl hY_cvx

/-- Every intermediate iterate `v k s` (`k ≥ 1`) belongs to `Y` when `Y` is closed and convex. -/
theorem IsParallelTraj.v_mem_Y (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) {k : ℕ}
    (hk : 1 ≤ k) (s : Ω) : v k s ∈ Y := by
  rw [hTraj.v_eq hk s]
  exact Optimization.metricProj_mem ⟨x 0 s, hTraj.x0_mem s⟩ hY_cl hY_cvx _

end TrajAccessors

end ParallelUpdates

/-! ### 2. Minibatch total variation and overlap parameter -/

section VariationAndOverlap

private lemma norm_smul_div_norm_sq_sq {n : ℕ} (a : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    ‖(a / ‖d‖ ^ 2) • d‖ ^ 2 = a ^ 2 / ‖d‖ ^ 2 := by
  by_cases hd : d = 0
  · simp [hd]
  · have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, div_mul_eq_mul_div,
      show (‖d‖ ^ 2) ^ 2 = ‖d‖ ^ 2 * ‖d‖ ^ 2 by ring, mul_div_mul_right _ _ hdn.ne']

/-- Total variation `V_N(v_k)` of the normalized Polyak constraint step directions over a
minibatch of size `N`. -/
noncomputable def minibatchTotalVar {n N : ℕ} {𝒜 : Type*}
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    ‖(posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i -
      (1 / (N : ℝ)) • ∑ j : Fin N, (posPart (g (ωk j) vk) / ‖dk j‖ ^ 2) • dk j‖ ^ 2

/-- Definitional unfolding of `minibatchTotalVar`. -/
theorem minibatchTotalVar_def {n N : ℕ} {𝒜 : Type*}
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    minibatchTotalVar g vk ωk dk =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖(posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i -
          (1 / (N : ℝ)) • ∑ j : Fin N, (posPart (g (ωk j) vk) / ‖dk j‖ ^ 2) • dk j‖ ^ 2 := rfl

/-- The minibatch total variation `minibatchTotalVar` is always nonnegative. -/
theorem minibatchTotalVar_nonneg {n N : ℕ} {𝒜 : Type*}
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ minibatchTotalVar g vk ωk dk := by
  rw [minibatchTotalVar_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Variance decomposition for `minibatchTotalVar`: difference between the average squared step
norm and the squared norm of the average step. -/
theorem minibatchTotalVar_eq {n N : ℕ} {𝒜 : Type*} (hN : 0 < N)
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    minibatchTotalVar g vk ωk dk =
      (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 -
        ‖(1 / (N : ℝ)) • ∑ i : Fin N, (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖ ^ 2 := by
  let u : Fin N → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i
  have havg := norm_avg_sub_sq_eq hN u 0
  simp only [sub_zero] at havg
  have hnorm_sum :
      ∑ i : Fin N, ‖u i‖ ^ 2 =
        ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact norm_smul_div_norm_sq_sq (posPart (g (ωk i) vk)) (dk i)
  rw [minibatchTotalVar_def, ← hnorm_sum]
  change (1 / (N : ℝ)) * ∑ i : Fin N, ‖u i - (1 / (N : ℝ)) • ∑ j : Fin N, u j‖ ^ 2 =
    (1 / (N : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 - ‖(1 / (N : ℝ)) • ∑ i : Fin N, u i‖ ^ 2
  linarith

/-- Stepwise minibatch overlap coefficient `L_N^k` measuring the ratio of squared norm of the
average step to the average squared step norm (evaluating to `0` when all violations vanish). -/
noncomputable def stepOverlapCoeff {n N : ℕ} {𝒜 : Type*}
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(1 / (N : ℝ)) • ∑ i : Fin N, (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖ ^ 2 /
    ((1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2)

/-- Definitional unfolding of `stepOverlapCoeff`. -/
theorem stepOverlapCoeff_def {n N : ℕ} {𝒜 : Type*}
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    stepOverlapCoeff g vk ωk dk =
      ‖(1 / (N : ℝ)) • ∑ i : Fin N, (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖ ^ 2 /
        ((1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2) := rfl

/-- The overlap coefficient `stepOverlapCoeff` is nonnegative. -/
theorem stepOverlapCoeff_nonneg {n N : ℕ} {𝒜 : Type*}
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ stepOverlapCoeff g vk ωk dk := by
  rw [stepOverlapCoeff_def]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Jensen bound `stepOverlapCoeff ≤ 1` for `0 < N`. -/
theorem stepOverlapCoeff_le_one {n N : ℕ} {𝒜 : Type*} (hN : 0 < N)
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    stepOverlapCoeff g vk ωk dk ≤ 1 := by
  rw [stepOverlapCoeff_def]
  have hvar_nn : 0 ≤ minibatchTotalVar g vk ωk dk := minibatchTotalVar_nonneg g vk ωk dk
  rw [minibatchTotalVar_eq hN] at hvar_nn
  have hden_nn :
      0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact div_le_one_of_le₀ (by linarith) hden_nn

/-- Factoring the squared norm of the average step via `stepOverlapCoeff`. -/
theorem norm_avg_grad_sq_eq_stepOverlapCoeff_mul {n N : ℕ} {𝒜 : Type*} (hN : 0 < N)
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (vk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    ‖(1 / (N : ℝ)) • ∑ i : Fin N, (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖ ^ 2 =
      stepOverlapCoeff g vk ωk dk *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2) := by
  set num := ‖(1 / (N : ℝ)) • ∑ i : Fin N, (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖ ^ 2
  set den := (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2
  have hvar_nn : 0 ≤ minibatchTotalVar g vk ωk dk := minibatchTotalVar_nonneg g vk ωk dk
  rw [minibatchTotalVar_eq hN] at hvar_nn
  change num = (num / den) * den
  rcases eq_or_lt_of_le (mul_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _) :
        0 ≤ ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2)) with hden0 | hden_pos
  · have hden0' : den = 0 := hden0.symm
    have hnum0 : num = 0 := le_antisymm (by linarith [sq_nonneg (‖(1 / (N : ℝ)) • ∑ i : Fin N,
      (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖)]) (sq_nonneg _)
    simp [hnum0, hden0']
  · exact (div_mul_cancel₀ num hden_pos.ne').symm

/-- Upper bound on the squared norm of the average step when `stepOverlapCoeff ≤ L`. -/
theorem norm_avg_grad_sq_le_mul {n N : ℕ} {𝒜 : Type*} (hN : 0 < N)
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {vk : EuclideanSpace ℝ (Fin n)}
    {ωk : Fin N → 𝒜} {dk : Fin N → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : stepOverlapCoeff g vk ωk dk ≤ L) :
    ‖(1 / (N : ℝ)) • ∑ i : Fin N, (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i‖ ^ 2 ≤
      L * ((1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2) := by
  rw [norm_avg_grad_sq_eq_stepOverlapCoeff_mul hN]
  exact mul_le_mul_of_nonneg_right hL
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Lower bound on `minibatchTotalVar` in terms of `1 - L` when `stepOverlapCoeff ≤ L`. -/
theorem minibatchTotalVar_ge_of_stepOverlapCoeff_le {n N : ℕ} {𝒜 : Type*} (hN : 0 < N)
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {vk : EuclideanSpace ℝ (Fin n)}
    {ωk : Fin N → 𝒜} {dk : Fin N → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : stepOverlapCoeff g vk ωk dk ≤ L) :
    (1 - L) * ((1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2) ≤
      minibatchTotalVar g vk ωk dk := by
  rw [minibatchTotalVar_eq hN]
  have hbd := norm_avg_grad_sq_le_mul hN hL
  linarith

end VariationAndOverlap

/-! ### 3. Deterministic convergence lemmas -/

section DeterministicLemmas

/-- Pointwise parallel feasibility-step inequality relative to any feasible vector
`y ∈ feasibleSet Y g`. -/
theorem lem_xiter_point {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {vk xk y : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hStep : IsParallelFeasStep Y g β vk xk ωk zk dk) (hβ : 0 < β)
    (hy : y ∈ feasibleSet Y g) :
    ‖xk - y‖ ^ 2 ≤
      ‖vk - y‖ ^ 2 -
        (β * (2 - β) / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 -
        β ^ 2 * minibatchTotalVar g vk ωk dk := by
  set zBar : EuclideanSpace ℝ (Fin n) := (1 / (N : ℝ)) • ∑ i : Fin N, zk i
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hproj_xk : ‖xk - y‖ ^ 2 ≤ ‖zBar - y‖ ^ 2 := by
    rw [hStep.xk_eq]
    have h := norm_metricProj_sub_sq_le hY_cl hY_cvx zBar (feasibleSet_subset_Y Y g hy)
    linarith [sq_nonneg ‖Optimization.metricProj Y zBar - zBar‖]
  have havg : ‖zBar - y‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖zk i - y‖ ^ 2 -
        (1 / (N : ℝ)) * ∑ i : Fin N, ‖zk i - zBar‖ ^ 2 :=
    norm_avg_sub_sq_eq hN zk y
  have hzi_bound : ∀ i : Fin N,
      ‖zk i - y‖ ^ 2 ≤ ‖vk - y‖ ^ 2 - β * (2 - β) * ((posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2) :=
    fun i ↦ by
      by_cases hpos : 0 < posPart (g (ωk i) vk)
      · have hspec := hStep.dk_spec i
        simp only [hpos, ↓reduceIte] at hspec
        have hd0 : dk i ≠ 0 := hStep.dk_ne_zero ⟨y, hy⟩ i
        have hz_proj : zk i = Optimization.metricProj Set.univ
            (vk - (β * (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2)) • dk i) := by
          rw [Optimization.metricProj_eq_self (Set.mem_univ _), hStep.zk_eq i, mul_div_assoc]
        exact lemma_basiter isClosed_univ convex_univ hspec hd0 hβ hz_proj (Set.mem_univ y)
          (posPart_of_nonpos (mem_feasibleSet_g_le hy (ωk i)))
      · have h0 : posPart (g (ωk i) vk) = 0 :=
          le_antisymm (not_lt.mp hpos) (posPart_nonneg _)
        rw [hStep.zk_eq_of_posPart_eq_zero h0, h0]
        simp
  have hsum_zi :
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖zk i - y‖ ^ 2 ≤
        ‖vk - y‖ ^ 2 -
          (β * (2 - β) / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 := by
    have hsum_le : ∑ i : Fin N, ‖zk i - y‖ ^ 2 ≤
        ∑ i : Fin N, (‖vk - y‖ ^ 2 - β * (2 - β) * ((posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ hzi_bound i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (N : ℝ))
    rw [mul_sub, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul] at hmul
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  let u : Fin N → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (posPart (g (ωk i) vk) / ‖dk i‖ ^ 2) • dk i
  let uBar : EuclideanSpace ℝ (Fin n) := (1 / (N : ℝ)) • ∑ j : Fin N, u j
  have hzBar_eq : zBar = vk - β • uBar := by
    dsimp [zBar, uBar, u]
    have hsum_z : ∑ i : Fin N, zk i = (N : ℝ) • vk - β • ∑ i : Fin N, u i := by
      have hcongr : ∑ i : Fin N, zk i = ∑ i : Fin N, (vk - β • u i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hStep.zk_eq i, mul_div_assoc, smul_smul]
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul, ← Finset.smul_sum]
    rw [hsum_z, smul_sub, smul_smul, one_div_mul_cancel hN_ne, one_smul, smul_smul, smul_smul,
      mul_comm (1 / (N : ℝ)) β]
  have hvar_eq :
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖zk i - zBar‖ ^ 2 = β ^ 2 * minibatchTotalVar g vk ωk dk := by
    have hcongr :
        ∑ i : Fin N, ‖zk i - zBar‖ ^ 2 = ∑ i : Fin N, β ^ 2 * ‖u i - uBar‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiff : zk i - zBar = (-β) • (u i - uBar) := by
        rw [hStep.zk_eq i, hzBar_eq]
        dsimp [u]
        rw [mul_div_assoc, smul_smul]
        module
      rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hβ.le, mul_pow]
    rw [hcongr, ← Finset.mul_sum, minibatchTotalVar_def]
    change (1 / (N : ℝ)) * (β ^ 2 * ∑ i : Fin N, ‖u i - uBar‖ ^ 2) =
      β ^ 2 * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖u i - uBar‖ ^ 2)
    ring
  linarith

/-- Parallel feasibility-step distance contraction `dist^2(x_k, X) ≤ dist^2(v_k, X) - ...`
involving the minibatch total variation `minibatchTotalVar`. -/
theorem lem_xiter {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hne : (feasibleSet Y g).Nonempty) (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hStep : IsParallelFeasStep Y g β vk xk ωk zk dk) (hβ : 0 < β) :
    Metric.infDist xk (feasibleSet Y g) ^ 2 ≤
      Metric.infDist vk (feasibleSet Y g) ^ 2 -
        (β * (2 - β) / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 -
        β ^ 2 * minibatchTotalVar g vk ωk dk := by
  set p := Optimization.metricProj (feasibleSet Y g) vk
  have hp_mem : p ∈ feasibleSet Y g := metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx vk
  have hpoint := lem_xiter_point hN hY_cl hY_cvx hStep hβ hp_mem
  have hleft : Metric.infDist xk (feasibleSet Y g) ^ 2 ≤ ‖xk - p‖ ^ 2 :=
    infDist_sq_le_norm_sub_sq hp_mem
  have hright : Metric.infDist vk (feasibleSet Y g) ^ 2 = ‖vk - p‖ ^ 2 :=
    infDist_sq_feasibleSet_eq_norm_sq hY_cl hY_cvx hne hg_cvx vk
  linarith

/-- Pointwise parallel feasibility-step contraction with overlap upper bound `L ∈ (0, 1]` and
stepsize `β ∈ (0, 2 / L)`. -/
theorem lem_xiter1_point {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg β L : ℝ}
    {vk xk y : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hg_bd : ∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    (hStep : IsParallelFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hL : L ∈ Set.Ioc (0 : ℝ) 1) (hL_ge : stepOverlapCoeff g vk ωk dk ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) (hy : y ∈ feasibleSet Y g) :
    ‖xk - y‖ ^ 2 ≤
      ‖vk - y‖ ^ 2 -
        (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 := by
  have hbase := lem_xiter_point hN hY_cl hY_cvx hStep hβ.1 hy
  have hvar := minibatchTotalVar_ge_of_stepOverlapCoeff_le hN hL_ge
  have hvar_mul := mul_le_mul_of_nonneg_left hvar (sq_nonneg β)
  have hcoeff_pos : 0 < β * (2 - β * L) := by
    have hβL : β * L < 2 := (lt_div_iff₀ hL.1).mp hβ.2
    exact mul_pos hβ.1 (sub_pos.mpr hβL)
  have hterm_le :
      ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / Mg ^ 2 ≤
        ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hpos : 0 < posPart (g (ωk i) vk)
    · have hdk_le : ‖dk i‖ ≤ Mg :=
        hStep.dk_norm_le (hg_cvx (ωk i)) (hg_bd (ωk i)) hvk hpos
      have hdk_ne : dk i ≠ 0 := hStep.dk_ne_zero ⟨y, hy⟩ i
      have hdk_sq_pos : 0 < ‖dk i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdk_ne)
      have hsq_le : ‖dk i‖ ^ 2 ≤ Mg ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdk_le 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) hdk_sq_pos hsq_le
    · have h0 : posPart (g (ωk i) vk) = 0 :=
        le_antisymm (not_lt.mp hpos) (posPart_nonneg _)
      simp [h0]
  have hsum_le :
      (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 ≤
        (β * (2 - β * L) / (N : ℝ)) *
          ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 := by
    rw [← Finset.sum_div] at hterm_le
    have hmul := mul_le_mul_of_nonneg_left hterm_le (div_nonneg hcoeff_pos.le (Nat.cast_nonneg N))
    calc
      (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 =
          (β * (2 - β * L) / (N : ℝ)) * ((∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2) / Mg ^ 2) := by
        ring
      _ ≤ (β * (2 - β * L) / (N : ℝ)) *
          ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 := hmul
  have halg :
      (β * (2 - β) / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 +
          β ^ 2 * ((1 - L) * ((1 / (N : ℝ)) *
            ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2)) =
        (β * (2 - β * L) / (N : ℝ)) *
          ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 / ‖dk i‖ ^ 2 := by
    ring
  linarith

/-- Parallel feasibility-step distance contraction in terms of `dist^2(·, X)` with overlap upper
bound `L ∈ (0, 1]` and `β ∈ (0, 2 / L)`. -/
theorem lem_xiter1 {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg β L : ℝ}
    {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hne : (feasibleSet Y g).Nonempty) (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hg_bd : ∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    (hStep : IsParallelFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hL : L ∈ Set.Ioc (0 : ℝ) 1) (hL_ge : stepOverlapCoeff g vk ωk dk ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    Metric.infDist xk (feasibleSet Y g) ^ 2 ≤
      Metric.infDist vk (feasibleSet Y g) ^ 2 -
        (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) * ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 := by
  set p := Optimization.metricProj (feasibleSet Y g) vk
  have hp_mem : p ∈ feasibleSet Y g := metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx vk
  have hpoint := lem_xiter1_point hN hY_cl hY_cvx hg_cvx hg_bd hStep hvk hL hL_ge hβ hp_mem
  have hleft : Metric.infDist xk (feasibleSet Y g) ^ 2 ≤ ‖xk - p‖ ^ 2 :=
    infDist_sq_le_norm_sub_sq hp_mem
  have hright : Metric.infDist vk (feasibleSet Y g) ^ 2 = ‖vk - p‖ ^ 2 :=
    infDist_sq_feasibleSet_eq_norm_sq hY_cl hY_cvx hne hg_cvx vk
  linarith

/-- Combined deterministic one-step recurrence (Lemma 6) relating consecutive intermediate
iterates `vk` and `vk1`, combining objective descent at `ρ = 1 / 2`, feasibility contraction with
overlap bound `L`, and Young's inequality with parameter `η > 0`. -/
theorem lem_mainiter {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ Mf Mg α β L η : ℝ}
    {vk xk vk1 sf_xk xStar : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hN : 0 < N)
    (hStep : IsParallelFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hsf : sf_xk ∈ Optimization.hilbertSubdiff f xk)
    (hvk1 : vk1 = Optimization.metricProj Y (xk - α • sf_xk))
    (hxStar : xStar ∈ optSet Y f g) (hα_nn : 0 ≤ α) (hα_small : 0 < 1 - α * μ / 2)
    (hL : L ∈ Set.Ioc (0 : ℝ) 1) (hL_ge : stepOverlapCoeff g vk ωk dk ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) (hη : 0 < η) :
    ‖vk1 - xStar‖ ^ 2 + α * (f (Optimization.metricProj (feasibleSet Y g) xk) - optVal Y f g) ≤
      (1 - α * μ / 2) * ‖vk - xStar‖ ^ 2 -
        (1 - α * μ / 2) * (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) *
          ∑ i : Fin N, (posPart (g (ωk i) vk)) ^ 2 +
        η * ‖Optimization.metricProj (feasibleSet Y g) xk - xk‖ ^ 2 +
        α ^ 2 * (1 + 1 / η) * Mf ^ 2 := by
  have hxk : xk ∈ Y :=
    hStep.x_mem_Y hAssump.nonempty_Y hAssump.isClosed_Y hAssump.convex_Y
  have hv := hAssump.lem_viter hxk hsf hα_nn hvk1 hxStar (ρ := 1 / 2) (by norm_num)
  have hx := lem_xiter1_point hN hAssump.isClosed_Y hAssump.convex_Y
    hAssump.convexOn_g hAssump.hasBoundedSubgradOn_g hStep hvk hL hL_ge hβ
    (mem_optSet_iff.mp hxStar).1
  have hx_mul := mul_le_mul_of_nonneg_left hx hα_small.le
  set px := Optimization.metricProj (feasibleSet Y g) xk
  have hyoung : 2 * α * Mf * ‖px - xk‖ ≤
      η * ‖px - xk‖ ^ 2 + α ^ 2 * (1 / η) * Mf ^ 2 := by
    have hsq : 0 ≤ (α * Mf - η * ‖px - xk‖) ^ 2 := sq_nonneg _
    have hdiv : η * (2 * α * Mf * ‖px - xk‖) ≤
        η * (η * ‖px - xk‖ ^ 2 + α ^ 2 * (1 / η) * Mf ^ 2) := by
      have hmul_id :
          η * (η * ‖px - xk‖ ^ 2 + α ^ 2 * (1 / η) * Mf ^ 2) =
            η ^ 2 * ‖px - xk‖ ^ 2 + α ^ 2 * Mf ^ 2 := by
        field_simp [hη.ne']
      linarith [show (α * Mf - η * ‖px - xk‖) ^ 2 =
        α ^ 2 * Mf ^ 2 - η * (2 * α * Mf * ‖px - xk‖) + η ^ 2 * ‖px - xk‖ ^ 2 by ring]
    exact le_of_mul_le_mul_left hdiv hη
  have hv' :
      ‖vk1 - xStar‖ ^ 2 + α * (f px - optVal Y f g) ≤
        (1 - α * μ / 2) * ‖xk - xStar‖ ^ 2 + 2 * α * Mf * ‖px - xk‖ + α ^ 2 * Mf ^ 2 := by
    nlinarith
  nlinarith

/-- Specialization of `lem_mainiter` along a trajectory `IsParallelTraj` at step `k ≥ 1` and
sample point `s : Ω`. -/
theorem IsParallelTraj.lem_mainiter {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ Mf Mg β L η : ℝ} {α : ℕ → ℝ}
    {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
    {z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hN : 0 < N)
    (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) (s : Ω) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ optSet Y f g) (hα_nn : 0 ≤ α k) (hα_small : 0 < 1 - α k * μ / 2)
    (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) (hη : 0 < η) :
    ‖v (k + 1) s - xStar‖ ^ 2 +
        α k * (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ≤
      (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
        (1 - α k * μ / 2) * (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) *
          ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2 +
        η * ‖Optimization.metricProj (feasibleSet Y g) (x k s) - x k s‖ ^ 2 +
        α k ^ 2 * (1 + 1 / η) * Mf ^ 2 :=
  Papers.arxiv_1903_02117.lem_mainiter hAssump hN (hTraj.feasStep hk s)
    (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk s)
    (hTraj.sf_mem (hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s))
    (by simpa [Nat.add_sub_cancel] using hTraj.v_eq (Nat.le_add_left 1 k) s)
    hxStar hα_nn hα_small hL hL_ge hβ hη

end DeterministicLemmas

/-! ### 4. Linear inequality example -/

section LinearConstraints

/-- Affine linear functional `x ↦ ⟪a, x⟫_ℝ + b` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearConstraint {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪a, x⟫_ℝ + b

/-- Definitional unfolding of `linearConstraint`. -/
theorem linearConstraint_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : linearConstraint a b x = ⟪a, x⟫_ℝ + b := rfl

/-- Every affine functional `linearConstraint a b` is globally convex. -/
theorem convexOn_linearConstraint {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ConvexOn ℝ Set.univ (linearConstraint a b) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ _ _ ht ↦ ?_⟩
  simp only [linearConstraint_def, smul_eq_mul, inner_add_right, real_inner_smul_right]
  linear_combination -b * ht

/-- The global Hilbert subdifferential of `linearConstraint a b` at any point is `{a}`. -/
theorem hilbertSubdiff_linearConstraint_eq_singleton {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hilbertSubdiff (linearConstraint a b) x = {a} := by
  ext s
  rw [Set.mem_singleton_iff, Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro hs
    have hself := hs (x + (s - a))
    simp only [linearConstraint_def, add_sub_cancel_left, inner_add_right] at hself
    have hnorm : ‖s - a‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      linarith
    have hzero : s - a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))
    exact sub_eq_zero.mp hzero
  · rintro rfl y
    simp only [linearConstraint_def, inner_sub_right]
    linarith

/-- Any `linearConstraint a b` has `M`-bounded subgradients on `Y` whenever `‖a‖ ≤ M`. -/
theorem hasBoundedSubgradOn_linearConstraint {n : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (b M : ℝ)
    (ha : ‖a‖ ≤ M) : Optimization.HasBoundedSubgradOn Y (linearConstraint a b) M := by
  intro x _ s hs
  rw [hilbertSubdiff_linearConstraint_eq_singleton, Set.mem_singleton_iff] at hs
  rwa [hs]

/-- In a parallel feasibility step for linear constraints `g ω x = ⟪a ω, x⟫_ℝ + b ω`, every
violated constraint `0 < posPart (g (ωk i) vk)` forces `dk i = a (ωk i)`. -/
theorem dk_eq_of_isParallelFeasStep_linearConstraint {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {a : 𝒜 → EuclideanSpace ℝ (Fin n)} {b : 𝒜 → ℝ}
    {β : ℝ} {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hStep : IsParallelFeasStep Y (fun ω x ↦ linearConstraint (a ω) (b ω) x) β vk xk ωk zk dk)
    {i : Fin N} (hpos : 0 < posPart (linearConstraint (a (ωk i)) (b (ωk i)) vk)) :
    dk i = a (ωk i) := by
  have hspec := hStep.dk_spec i
  simp only [hpos, ↓reduceIte] at hspec
  have hg_sub := mem_hilbertSubdiff_of_mem_hilbertSubdiff_posPart
    (convexOn_linearConstraint (a (ωk i)) (b (ωk i))) (posPart_pos_iff.mp hpos) hspec
  rwa [hilbertSubdiff_linearConstraint_eq_singleton, Set.mem_singleton_iff] at hg_sub

/-- Matrix whose `i`-th row is the coordinate vector of `v i : EuclideanSpace ℝ (Fin n)`. -/
def rowMatrix {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ v i j)

/-- Definitional unfolding of `rowMatrix`. -/
theorem rowMatrix_def {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) :
    rowMatrix v = Matrix.of (fun i j ↦ v i j) := rfl

/-- Gram matrix `G_{i j} = ⟪v i, v j⟫_ℝ` associated with a tuple of vectors
`v : Fin N → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gramMatrix {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fun i j ↦ ⟪v i, v j⟫_ℝ)

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) :
    gramMatrix v = Matrix.of (fun i j ↦ ⟪v i, v j⟫_ℝ) := rfl

/-- Factorization `gramMatrix v = rowMatrix v * (rowMatrix v)ᵀ`. -/
theorem gramMatrix_eq_mul_transpose {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) :
    gramMatrix v = rowMatrix v * (rowMatrix v)ᵀ := by
  ext i j
  simp [gramMatrix_def, rowMatrix_def, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- The Gram matrix `gramMatrix v` is real symmetric (Hermitian). -/
theorem isHermitian_gramMatrix {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) :
    (gramMatrix v).IsHermitian := by
  ext i j
  simp [gramMatrix_def, real_inner_comm]

/-- When every vector `v i` is unit-norm, the trace of `gramMatrix v` equals `N`. -/
theorem trace_gramMatrix_eq_card {n N : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i : Fin N, ‖v i‖ = 1) : (gramMatrix v).trace = (N : ℝ) := by
  simp [Matrix.trace, gramMatrix_def, hv]

/-- All eigenvalues of `gramMatrix v` are nonnegative. -/
theorem eigenvalues_gramMatrix_nonneg {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n))
    (i : Fin N) : 0 ≤ (isHermitian_gramMatrix v).eigenvalues i := by
  have hpsd : (gramMatrix v).PosSemidef := by
    refine ⟨isHermitian_gramMatrix v, fun x ↦ ?_⟩
    have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * gramMatrix v i j * xj) =
          ‖∑ i ∈ x.support, x i • v i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_trivial, gramMatrix_def, Matrix.of_apply, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [hsum]
    exact sq_nonneg _
  exact hpsd.eigenvalues_nonneg i

/-- The rank of `gramMatrix v` equals the rank of `rowMatrix v`. -/
theorem rank_gramMatrix_eq_rank_rowMatrix {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) :
    (gramMatrix v).rank = (rowMatrix v).rank := by
  rw [gramMatrix_eq_mul_transpose, Matrix.rank_self_mul_transpose]

/-- Largest eigenvalue `λ_max(gramMatrix v)` of the Gram matrix for `0 < N`. -/
noncomputable def maxEigGram {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) (hN : 0 < N) :
    ℝ :=
  (isHermitian_gramMatrix v).eigenvalues₀ (Fin.mk 0 (by simpa [Fintype.card_fin] using hN))

/-- Definitional unfolding of `maxEigGram`. -/
theorem maxEigGram_def {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) (hN : 0 < N) :
    maxEigGram v hN =
      (isHermitian_gramMatrix v).eigenvalues₀
        (Fin.mk 0 (by simpa [Fintype.card_fin] using hN)) := rfl

private lemma eigenvalues_le_maxEigGram {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n))
    (hN : 0 < N) (i : Fin N) : (isHermitian_gramMatrix v).eigenvalues i ≤ maxEigGram v hN := by
  rw [Matrix.IsHermitian.eigenvalues, maxEigGram_def]
  exact (isHermitian_gramMatrix v).eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- Rayleigh-quotient upper bound for the Gram matrix:
`‖∑ i, x i • v i‖ ^ 2 ≤ maxEigGram v hN * ∑ i, (x i) ^ 2`. -/
theorem norm_sum_smul_sq_le_maxEigGram {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n))
    (hN : 0 < N) (x : Fin N → ℝ) :
    ‖∑ i : Fin N, x i • v i‖ ^ 2 ≤ maxEigGram v hN * ∑ i : Fin N, (x i) ^ 2 := by
  let hG := isHermitian_gramMatrix v
  let b := hG.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  let Gx : EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanLin (gramMatrix v) xE
  have hinner_vec : ⟪xE, Gx⟫_ℝ = ‖∑ i : Fin N, x i • v i‖ ^ 2 := by
    have hGx_apply : ∀ i : Fin N, Gx i = ∑ j : Fin N, ⟪v i, v j⟫_ℝ * x j := fun i ↦ by
      change (gramMatrix v *ᵥ x) i = _
      simp [Matrix.mulVec, dotProduct, gramMatrix_def]
    calc
      ⟪xE, Gx⟫_ℝ = ∑ i : Fin N, Gx i * xE i := by rw [PiLp.inner_apply]; simp
      _ = ∑ i : Fin N, (∑ j : Fin N, ⟪v i, v j⟫_ℝ * x j) * x i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [hGx_apply i, xE]
      _ = ∑ i : Fin N, ∑ j : Fin N, ⟪x i • v i, x j • v j⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      _ = ⟪∑ i : Fin N, x i • v i, ∑ j : Fin N, x j • v j⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm
      _ = ‖∑ i : Fin N, x i • v i‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hGx_expand : Gx = ∑ j : Fin N, (b.repr xE j * hG.eigenvalues j) • b j := by
    have hxE : xE = ∑ j : Fin N, b.repr xE j • b j := (b.sum_repr xE).symm
    conv_lhs => dsimp [Gx]; rw [hxE, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, show Matrix.toEuclideanLin (gramMatrix v) (b j) = hG.eigenvalues j • b j by
      apply PiLp.ext; intro i; exact congrFun (hG.mulVec_eigenvectorBasis j) i, smul_smul]
  have hinner_eig : ⟪xE, Gx⟫_ℝ = ∑ j : Fin N, hG.eigenvalues j * (b.repr xE j) ^ 2 := by
    rw [hGx_expand]
    nth_rw 1 [(b.sum_repr xE).symm]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]
      ring
    · intro j _ hj
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hj.symm, mul_zero,
        mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm_xE : ∑ j : Fin N, (b.repr xE j) ^ 2 = ∑ i : Fin N, (x i) ^ 2 := by
    have h1 : ‖b.repr xE‖ ^ 2 = ∑ j : Fin N, (b.repr xE j) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (b.repr xE)
    have h2 : ‖xE‖ ^ 2 = ∑ i : Fin N, (x i) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, xE] using EuclideanSpace.norm_sq_eq xE
    rw [← h1, b.repr.norm_map, h2]
  calc
    ‖∑ i : Fin N, x i • v i‖ ^ 2 = ⟪xE, Gx⟫_ℝ := hinner_vec.symm
    _ = ∑ j : Fin N, hG.eigenvalues j * (b.repr xE j) ^ 2 := hinner_eig
    _ ≤ ∑ j : Fin N, maxEigGram v hN * (b.repr xE j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigGram v hN j) (sq_nonneg _)
    _ = maxEigGram v hN * ∑ i : Fin N, (x i) ^ 2 := by
      rw [← Finset.mul_sum, hnorm_xE]

/-- Spectral upper bound on `stepOverlapCoeff` for unit-norm linear inequality constraints:
`stepOverlapCoeff g vk ωk dk ≤ maxEigGram (fun i ↦ a (ωk i)) hN / N`. -/
theorem stepOverlapCoeff_linear_le_maxEig_div {n N : ℕ} {𝒜 : Type*} (hN : 0 < N)
    (a : 𝒜 → EuclideanSpace ℝ (Fin n)) (b : 𝒜 → ℝ)
    (ha_norm : ∀ ω, ‖a ω‖ = 1)
    {vk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hdk : ∀ i : Fin N,
      0 < posPart (linearConstraint (a (ωk i)) (b (ωk i)) vk) → dk i = a (ωk i)) :
    stepOverlapCoeff (fun ω x ↦ linearConstraint (a ω) (b ω) x) vk ωk dk ≤
      maxEigGram (fun i ↦ a (ωk i)) hN / (N : ℝ) := by
  let v : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ a (ωk i)
  let x : Fin N → ℝ := fun i ↦ posPart (linearConstraint (a (ωk i)) (b (ωk i)) vk)
  have hmax_nn : 0 ≤ maxEigGram v hN := by
    have heig0 : 0 ≤ (isHermitian_gramMatrix v).eigenvalues (Fin.mk 0 hN) :=
      eigenvalues_gramMatrix_nonneg v _
    have hle := eigenvalues_le_maxEigGram v hN (Fin.mk 0 hN)
    exact heig0.trans hle
  have hsum_dir :
      ∑ i : Fin N, (x i / ‖dk i‖ ^ 2) • dk i = ∑ i : Fin N, x i • v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpos : 0 < x i
    · rw [hdk i hpos, ha_norm (ωk i)]
      simp [v]
    · have h0 : x i = 0 := le_antisymm (not_lt.mp hpos) (posPart_nonneg _)
      simp [h0]
  have hsum_den :
      ∑ i : Fin N, (x i) ^ 2 / ‖dk i‖ ^ 2 = ∑ i : Fin N, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpos : 0 < x i
    · rw [hdk i hpos, ha_norm (ωk i)]
      simp
    · have h0 : x i = 0 := le_antisymm (not_lt.mp hpos) (posPart_nonneg _)
      simp [h0]
  rw [stepOverlapCoeff_def]
  change ‖(1 / (N : ℝ)) • ∑ i : Fin N, (x i / ‖dk i‖ ^ 2) • dk i‖ ^ 2 /
      ((1 / (N : ℝ)) * ∑ i : Fin N, (x i) ^ 2 / ‖dk i‖ ^ 2) ≤
    maxEigGram v hN / (N : ℝ)
  rw [hsum_dir, hsum_den, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)), mul_pow]
  have hray := norm_sum_smul_sq_le_maxEigGram v hN x
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i) :
      0 ≤ ∑ i : Fin N, (x i) ^ 2) with hs0 | hs_pos
  · have hsum0 : ∑ i : Fin N, (x i) ^ 2 = 0 := hs0.symm
    have hnorm0 : ‖∑ i : Fin N, x i • v i‖ ^ 2 = 0 :=
      le_antisymm (hray.trans (by simp [hsum0])) (sq_nonneg _)
    simp only [hsum0, hnorm0, mul_zero, div_zero]
    exact div_nonneg hmax_nn (Nat.cast_nonneg N)
  · have hden_pos : 0 < (1 / (N : ℝ)) * ∑ i : Fin N, (x i) ^ 2 := mul_pos (by positivity) hs_pos
    rw [div_le_iff₀ hden_pos]
    have hmul : (1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, x i • v i‖ ^ 2 ≤
        (1 / (N : ℝ)) ^ 2 * (maxEigGram v hN * ∑ i : Fin N, (x i) ^ 2) :=
      mul_le_mul_of_nonneg_left hray (sq_nonneg _)
    have hid :
        (1 / (N : ℝ)) ^ 2 * (maxEigGram v hN * ∑ i : Fin N, (x i) ^ 2) =
          maxEigGram v hN / (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, (x i) ^ 2) := by
      ring
    linarith

private lemma exists_second_pos_eigenvalue {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n))
    (hN : 0 < N) (hrank : 2 ≤ (rowMatrix v).rank) :
    ∃ j : Fin N,
      j ≠ (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
          (Fin.mk 0 (by simpa [Fintype.card_fin] using hN)) ∧
        0 < (isHermitian_gramMatrix v).eigenvalues j := by
  let hG := isHermitian_gramMatrix v
  let i₀ : Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
      (Fin.mk 0 (by simpa [Fintype.card_fin] using hN))
  have hcard : 2 ≤ Fintype.card {i : Fin N // hG.eigenvalues i ≠ 0} := by
    rw [← hG.rank_eq_card_non_zero_eigs, rank_gramMatrix_eq_rank_rowMatrix]
    exact hrank
  have hnot_sub : ¬ Subsingleton {i : Fin N // hG.eigenvalues i ≠ 0} := by
    intro hsub
    have hle : Fintype.card {i : Fin N // hG.eigenvalues i ≠ 0} ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  rw [not_subsingleton_iff_nontrivial] at hnot_sub
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hnot_sub.exists_pair_ne
  by_cases ha0 : a = i₀
  · have hb0 : b ≠ i₀ := fun h ↦ hab (Subtype.ext (ha0.trans h.symm))
    exact ⟨b, hb0, lt_of_le_of_ne (eigenvalues_gramMatrix_nonneg v b) hb.symm⟩
  · exact ⟨a, ha0, lt_of_le_of_ne (eigenvalues_gramMatrix_nonneg v a) ha.symm⟩

/-- Positivity of `maxEigGram v hN / N` when `2 ≤ (rowMatrix v).rank`. -/
theorem maxEigGram_div_pos_of_two_le_rank {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n))
    (hN : 0 < N) (hrank : 2 ≤ (rowMatrix v).rank) : 0 < maxEigGram v hN / (N : ℝ) := by
  obtain ⟨j, _, hj⟩ := exists_second_pos_eigenvalue v hN hrank
  have hj_le := eigenvalues_le_maxEigGram v hN j
  exact div_pos (hj.trans_le hj_le) (Nat.cast_pos.mpr hN)

/-- Strict inequality `maxEigGram v hN / N < 1` whenever all vectors `v i` are unit-norm and
`rowMatrix v` has rank at least `2`. -/
theorem maxEigGram_div_lt_one_of_two_le_rank {n N : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hv : ∀ i : Fin N, ‖v i‖ = 1) (hrank : 2 ≤ (rowMatrix v).rank) :
    maxEigGram v hN / (N : ℝ) < 1 := by
  let hG := isHermitian_gramMatrix v
  let i₀ : Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
      (Fin.mk 0 (by simpa [Fintype.card_fin] using hN))
  have hi₀_eq : hG.eigenvalues i₀ = maxEigGram v hN := by
    dsimp [i₀, Matrix.IsHermitian.eigenvalues, maxEigGram]
    rw [Equiv.symm_apply_apply]
  obtain ⟨j, hj_ne, hj_pos⟩ := exists_second_pos_eigenvalue v hN hrank
  have htrace : ∑ i : Fin N, hG.eigenvalues i = (N : ℝ) := by
    have htr : (gramMatrix v).trace = ∑ i : Fin N, hG.eigenvalues i := by
      simpa using hG.trace_eq_sum_eigenvalues
    rw [← htr, trace_gramMatrix_eq_card hv]
  have hsub_le :
      hG.eigenvalues i₀ + hG.eigenvalues j ≤ ∑ i : Fin N, hG.eigenvalues i := by
    have hsub : ({i₀, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ ↦ eigenvalues_gramMatrix_nonneg v i)
    rwa [Finset.sum_pair hj_ne.symm] at hsum_sub
  have hmax_lt : maxEigGram v hN < (N : ℝ) := by linarith
  exact (div_lt_one (Nat.cast_pos.mpr hN)).mpr hmax_lt

/-- Full-row-rank linear-constraint corollary: for `m` unit-norm constraints whose row matrix has
full row rank `m` and minibatch size `N ≥ 2` (`N ≤ m`), the worst-case normalized Gram eigenvalue
`L_N = max_{J : Fin N ↪ Fin m} λ_max(A_J A_Jᵀ) / N` lies in `(0, 1)` and bounds
`stepOverlapCoeff` for every injective sample `ωk`. -/
theorem eq_LNlin {n m N : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (ha_norm : ∀ ω : Fin m, ‖a ω‖ = 1) (ha_rank : (rowMatrix a).rank = m)
    (hN2 : 2 ≤ N) (hJ : Nonempty (Fin N ↪ Fin m)) :
    0 < (⨆ J : Fin N ↪ Fin m, maxEigGram (a ∘ J) (by omega) / (N : ℝ)) ∧
      (⨆ J : Fin N ↪ Fin m, maxEigGram (a ∘ J) (by omega) / (N : ℝ)) < 1 ∧
      ∀ (b : Fin m → ℝ) (vk : EuclideanSpace ℝ (Fin n)) (ωk : Fin N → Fin m)
        (dk : Fin N → EuclideanSpace ℝ (Fin n)),
        Function.Injective ωk →
        (∀ i : Fin N,
          0 < posPart (linearConstraint (a (ωk i)) (b (ωk i)) vk) → dk i = a (ωk i)) →
        stepOverlapCoeff (fun ω x ↦ linearConstraint (a ω) (b ω) x) vk ωk dk ≤
          ⨆ J : Fin N ↪ Fin m, maxEigGram (a ∘ J) (by omega) / (N : ℝ) := by
  have hN : 0 < N := by omega
  let _ : Finite (Fin N ↪ Fin m) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Nonempty (Fin N ↪ Fin m) := hJ
  have hli : LinearIndependent ℝ (rowMatrix a).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, ha_rank, Fintype.card_fin]
  have hrank_sub : ∀ J : Fin N ↪ Fin m, 2 ≤ (rowMatrix (a ∘ J)).rank := fun J ↦ by
    have hli_J : LinearIndependent ℝ (rowMatrix (a ∘ J)).row := by
      change LinearIndependent ℝ ((rowMatrix a).row ∘ J)
      exact hli.comp J J.injective
    have hr := hli_J.rank_matrix
    rw [Fintype.card_fin] at hr
    omega
  let F : (Fin N ↪ Fin m) → ℝ := fun J ↦ maxEigGram (a ∘ J) hN / (N : ℝ)
  have hF_bdd : BddAbove (Set.range F) := (Set.finite_range F).bddAbove
  obtain ⟨J₀⟩ := hJ
  have hpos : 0 < ⨆ J : Fin N ↪ Fin m, F J := by
    have h0 := maxEigGram_div_pos_of_two_le_rank (a ∘ J₀) hN (hrank_sub J₀)
    exact h0.trans_le (le_ciSup hF_bdd J₀)
  have hlt : (⨆ J : Fin N ↪ Fin m, F J) < 1 := by
    obtain ⟨Jmax, hJmax⟩ := Finite.exists_max F
    have hsup_le : (⨆ J : Fin N ↪ Fin m, F J) ≤ F Jmax := ciSup_le hJmax
    have hmax_lt := maxEigGram_div_lt_one_of_two_le_rank hN (fun i ↦ ha_norm (Jmax i))
      (hrank_sub Jmax)
    exact hsup_le.trans_lt hmax_lt
  refine ⟨hpos, hlt, fun b vk ωk dk hωk hdk ↦ ?_⟩
  let J : Fin N ↪ Fin m := ⟨ωk, hωk⟩
  have hstep := stepOverlapCoeff_linear_le_maxEig_div hN a b ha_norm hdk
  exact hstep.trans (le_ciSup hF_bdd J)

end LinearConstraints

end Papers.arxiv_1903_02117
