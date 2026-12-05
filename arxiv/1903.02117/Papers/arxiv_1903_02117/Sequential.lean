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
public import Papers.arxiv_1903_02117.ParallelConv
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Sequential Minibatch Subgradient Algorithm: Deterministic and Stochastic Convergence Rates

Deterministic step bounds, substep conditional regularity, conditional contraction, geometric-sum
lower bounds, and optimal `O(1 / t + 1 / (√b_N^s * t))` suboptimality and `O(1 / (√b_N^s * t))`
feasibility rates for the sequential random minibatch projection algorithm on
`EuclideanSpace ℝ (Fin n)`, formalized under standard Lean axioms.

## Main declarations

- **Sequential updates & substep regularity**: `IsSequentialFeasStep`, `isSequentialFeasStep_def`,
  `isSequentialFeasStep_iff`, `IsSequentialFeasStep.z0_eq`, `IsSequentialFeasStep.dk_spec`,
  `IsSequentialFeasStep.zsucc_eq`, `IsSequentialFeasStep.xk_eq`, `IsSequentialFeasStep.z_mem_Y`,
  `IsSequentialFeasStep.dk_ne_zero`, `IsSequentialFeasStep.dk_norm_le`,
  `IsSequentialFeasStep.x_mem_Y`, `HasSeqCondRegularity`, `hasSeqCondRegularity_def`,
  `hasSeqCondRegularity_iff`, `HasSeqCondRegularity.c_pos`, `HasSeqCondRegularity.le_left`,
  `HasSeqCondRegularity.le_m0`, `HasSeqCondRegularity.infDist_sq_ae_le`,
  `hasSeqCondRegularity_of_indep`, `IsSequentialTraj`, `isSequentialTraj_def`,
  `isSequentialTraj_iff`, and trajectory accessors.
- **Deterministic sequential step & main iterate bounds**: `lem_xiter_sequential_step_point`,
  `lem_xiter_sequential_step`, `lem_xiter_sequential_point`, `lem_xiter_sequential`,
  `seq_det_mainiter`, `IsSequentialTraj.seq_det_mainiter`.
- **Conditional contraction & recurrence**: `seq_condExp_substep_le`,
  `condExp_infDist_xk_le_pow_mul`, `condExp_seq_sum_posPart_sq_ge`, `seq_condExp_recurrence`.
- **Weighted recurrence & convergence rates**: `seq_weighted_recurrence`, `theorem_seq_explicit`,
  `theorem_seq`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 707–890):
- Sequential method Eqs. (28a)–(28c): `IsSequentialFeasStep`, `IsSequentialTraj`.
- Substep distance & iterate bounds Lemma 7: `lem_xiter_sequential_step_point`,
  `lem_xiter_sequential_step`, `lem_xiter_sequential_point`, `lem_xiter_sequential`.
- Deterministic recurrence Eq. (30): `seq_det_mainiter`.
- Conditional contraction, geometric sum, & conditional recurrence (Eqs. (31)–(33)):
  `seq_condExp_substep_le`, `condExp_infDist_xk_le_pow_mul`, `condExp_seq_sum_posPart_sq_ge`,
  `seq_condExp_recurrence`.
- Weighted recurrence Eq. (35) & Theorem 3: `seq_weighted_recurrence`, `theorem_seq_explicit`,
  `theorem_seq`.

## Formalization notes

In `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 707–890):
- Line 735 writes `g_{\omega_k^i}^+(v_k) > 0` where `g_{\omega_k^i}^+(z_k^{i-1}) > 0` is intended
  for `d_k^i ∈ ∂ g_{\omega_k^i}^+(z_k^{i-1})`.
- Lines 783–791 invoke Assumption 2 (`ℱ_{k-1}`-conditional regularity) for
  `(ℱ_{k-1}, z_k^{i-1})`-conditional regularity and omit the exponent `2` on `dist(z_k^{i-1}, X)`
  in lines 786 and 791 (and `| ℱ_{k-1}` on line 790). `HasSeqCondRegularity` makes substep
  regularity explicit and `hasSeqCondRegularity_of_indep` derives it from `HasCondRegularity`
  under substep independence.
- Lines 837–849 state `1 - γ_k ≥ 1 / 3` for all `k ≥ 1` with `γ_k = 2 / (k + 1)`, failing at
  `k = 1` (`γ_1 = 1`, `1 - γ_1 = 0`). Combining a direct `k = 1` bound `(38 / 3) * (Mf ^ 2 / μ ^ 2)`
  with `k ≥ 2` telescoping via `weighted_avg_recurrence_from_two` proves `theorem_seq` for all
  `t ≥ 1`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_1903_02117

/-! ### 1. Sequential feasibility step, conditional regularity, and trajectory -/

section SequentialUpdates

/-- Single sequential minibatch feasibility update from `vk` to `xk` via intermediate projected
iterates `zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)` with `zk 0 = vk`, `xk = zk (Fin.last N)`,
sampled constraints `ωk`, and Polyak subgradient directions `dk`. -/
def IsSequentialFeasStep {n N : ℕ} {𝒜 : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) (vk xk : EuclideanSpace ℝ (Fin n))
    (ωk : Fin N → 𝒜) (zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (dk : Fin N → EuclideanSpace ℝ (Fin n)) : Prop :=
  zk 0 = vk ∧
    (∀ i : Fin N,
      if 0 < posPart (g (ωk i) (zk i.castSucc)) then
        dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) (zk i.castSucc)
      else dk i ≠ 0) ∧
    (∀ i : Fin N,
      zk i.succ = Optimization.metricProj Y
        (zk i.castSucc - (β * posPart (g (ωk i) (zk i.castSucc)) / ‖dk i‖ ^ 2) • dk i)) ∧
    xk = zk (Fin.last N)

/-- Definitional unfolding of `IsSequentialFeasStep`. -/
theorem isSequentialFeasStep_def {n N : ℕ} {𝒜 : Type*}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (vk xk : EuclideanSpace ℝ (Fin n)) (ωk : Fin N → 𝒜)
    (zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (dk : Fin N → EuclideanSpace ℝ (Fin n)) :
    IsSequentialFeasStep Y g β vk xk ωk zk dk =
      (zk 0 = vk ∧
        (∀ i : Fin N,
          if 0 < posPart (g (ωk i) (zk i.castSucc)) then
            dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) (zk i.castSucc)
          else dk i ≠ 0) ∧
        (∀ i : Fin N,
          zk i.succ = Optimization.metricProj Y
            (zk i.castSucc - (β * posPart (g (ωk i) (zk i.castSucc)) / ‖dk i‖ ^ 2) • dk i)) ∧
        xk = zk (Fin.last N)) := rfl

/-- Characterization of `IsSequentialFeasStep`. -/
@[simp, grind =]
theorem isSequentialFeasStep_iff {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {dk : Fin N → EuclideanSpace ℝ (Fin n)} :
    IsSequentialFeasStep Y g β vk xk ωk zk dk ↔
      zk 0 = vk ∧
        (∀ i : Fin N,
          if 0 < posPart (g (ωk i) (zk i.castSucc)) then
            dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) (zk i.castSucc)
          else dk i ≠ 0) ∧
        (∀ i : Fin N,
          zk i.succ = Optimization.metricProj Y
            (zk i.castSucc - (β * posPart (g (ωk i) (zk i.castSucc)) / ‖dk i‖ ^ 2) • dk i)) ∧
        xk = zk (Fin.last N) := Iff.rfl

section FeasStepAccessors

variable {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} {vk xk : EuclideanSpace ℝ (Fin n)}
  {ωk : Fin N → 𝒜} {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
  {dk : Fin N → EuclideanSpace ℝ (Fin n)}
  (hStep : IsSequentialFeasStep Y g β vk xk ωk zk dk)

include hStep

/-- Initial substep equality `zk 0 = vk` from `IsSequentialFeasStep`. -/
theorem IsSequentialFeasStep.z0_eq : zk 0 = vk := hStep.1

/-- Substep direction specification for index `i : Fin N` from `IsSequentialFeasStep`. -/
theorem IsSequentialFeasStep.dk_spec (i : Fin N) :
    if 0 < posPart (g (ωk i) (zk i.castSucc)) then
      dk i ∈ Optimization.hilbertSubdiff (fun x ↦ posPart (g (ωk i) x)) (zk i.castSucc)
    else dk i ≠ 0 :=
  hStep.2.1 i

/-- Projected substep update equation for `zk i.succ` from `IsSequentialFeasStep`. -/
theorem IsSequentialFeasStep.zsucc_eq (i : Fin N) :
    zk i.succ = Optimization.metricProj Y
      (zk i.castSucc - (β * posPart (g (ωk i) (zk i.castSucc)) / ‖dk i‖ ^ 2) • dk i) :=
  hStep.2.2.1 i

/-- Final substep equality `xk = zk (Fin.last N)` from `IsSequentialFeasStep`. -/
theorem IsSequentialFeasStep.xk_eq : xk = zk (Fin.last N) := hStep.2.2.2

/-- Every intermediate substep iterate `zk j` lies in `Y` when `vk ∈ Y` and `Y` is closed and
convex. -/
theorem IsSequentialFeasStep.z_mem_Y (hvk : vk ∈ Y) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (j : Fin (N + 1)) : zk j ∈ Y := by
  induction j using Fin.cases with
  | zero => rw [hStep.z0_eq]; exact hvk
  | succ i =>
    rw [hStep.zsucc_eq i]
    exact Optimization.metricProj_mem ⟨vk, hvk⟩ hY_cl hY_cvx _

/-- When `feasibleSet Y g` is nonempty, every direction `dk i` in `IsSequentialFeasStep` is
nonzero. -/
theorem IsSequentialFeasStep.dk_ne_zero (hne : (feasibleSet Y g).Nonempty) (i : Fin N) :
    dk i ≠ 0 := by
  have hspec := hStep.dk_spec i
  split_ifs at hspec with hpos
  · obtain ⟨y, hy⟩ := hne
    exact ne_zero_of_mem_hilbertSubdiff_posPart ⟨y, mem_feasibleSet_g_le hy (ωk i)⟩
      (posPart_pos_iff.mp hpos) hspec
  · exact hspec

/-- For `zk i.castSucc ∈ Y` and violated constraint `0 < posPart (g (ωk i) (zk i.castSucc))`,
`‖dk i‖ ≤ Mg` under convexity and bounded subgradients of `g (ωk i)` on `Y`. -/
theorem IsSequentialFeasStep.dk_norm_le {i : Fin N} {Mg : ℝ}
    (hg_cvx : ConvexOn ℝ Set.univ (g (ωk i)))
    (hg_bd : Optimization.HasBoundedSubgradOn Y (g (ωk i)) Mg)
    (hzk : zk i.castSucc ∈ Y) (hpos : 0 < posPart (g (ωk i) (zk i.castSucc))) :
    ‖dk i‖ ≤ Mg := by
  have hspec := hStep.dk_spec i
  simp only [hpos, ↓reduceIte] at hspec
  exact norm_le_of_mem_hilbertSubdiff_posPart hg_cvx hg_bd hzk (posPart_pos_iff.mp hpos) hspec

/-- The post-feasibility iterate `xk` belongs to `Y` when `vk ∈ Y` and `Y` is closed and
convex. -/
theorem IsSequentialFeasStep.x_mem_Y (hvk : vk ∈ Y) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) :
    xk ∈ Y := by
  rw [hStep.xk_eq]
  exact hStep.z_mem_Y hvk hY_cl hY_cvx (Fin.last N)

end FeasStepAccessors

/-- Sequential conditional linear regularity relative to substep σ-algebras `𝒢 k i` sandwiched
between `ℱ (k - 1)` and `m₀`: for every `y ∈ Y`, `1 ≤ k`, and `i : Fin N`,
`dist(y, X) ^ 2 ≤ c * E[(g_{ω_k^i}^+(y)) ^ 2 | 𝒢 k i]` almost surely. -/
def HasSeqCondRegularity {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (𝒢 : ℕ → Fin N → MeasurableSpace Ω)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : ℕ → Fin N → Ω → 𝒜) (c : ℝ) : Prop :=
  0 < c ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ℱ (k - 1) ≤ 𝒢 k i ∧ 𝒢 k i ≤ m₀) ∧
    (∀ y ∈ Y, ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
      (fun _ ↦ Metric.infDist y (feasibleSet Y g) ^ 2) ≤ᵐ[P]
        fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | 𝒢 k i] s)

/-- Definitional unfolding of `HasSeqCondRegularity`. -/
theorem hasSeqCondRegularity_def {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (𝒢 : ℕ → Fin N → MeasurableSpace Ω)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : ℕ → Fin N → Ω → 𝒜) (c : ℝ) :
    HasSeqCondRegularity P ℱ 𝒢 Y g ω c =
      (0 < c ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ℱ (k - 1) ≤ 𝒢 k i ∧ 𝒢 k i ≤ m₀) ∧
        (∀ y ∈ Y, ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
          (fun _ ↦ Metric.infDist y (feasibleSet Y g) ^ 2) ≤ᵐ[P]
            fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | 𝒢 k i] s)) := rfl

/-- Characterization of `HasSeqCondRegularity`. -/
@[simp, grind =]
theorem hasSeqCondRegularity_iff {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {ω : ℕ → Fin N → Ω → 𝒜} {c : ℝ} :
    HasSeqCondRegularity P ℱ 𝒢 Y g ω c ↔
      0 < c ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ℱ (k - 1) ≤ 𝒢 k i ∧ 𝒢 k i ≤ m₀) ∧
        (∀ y ∈ Y, ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
          (fun _ ↦ Metric.infDist y (feasibleSet Y g) ^ 2) ≤ᵐ[P]
            fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | 𝒢 k i] s) := Iff.rfl

section SeqRegAccessors

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
  {ω : ℕ → Fin N → Ω → 𝒜} {c : ℝ} (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c)

include hReg

/-- Positivity of the regularity constant `c` in `HasSeqCondRegularity`. -/
theorem HasSeqCondRegularity.c_pos : 0 < c := hReg.1

/-- Lower σ-algebra inclusion `ℱ (k - 1) ≤ 𝒢 k i` from `HasSeqCondRegularity`. -/
theorem HasSeqCondRegularity.le_left {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    ℱ (k - 1) ≤ 𝒢 k i :=
  (hReg.2.1 k hk i).1

/-- Ambient σ-algebra inclusion `𝒢 k i ≤ m₀` from `HasSeqCondRegularity`. -/
theorem HasSeqCondRegularity.le_m0 {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    𝒢 k i ≤ m₀ :=
  (hReg.2.1 k hk i).2

/-- Pointwise `P`-a.e. conditional regularity bound from `HasSeqCondRegularity`. -/
theorem HasSeqCondRegularity.infDist_sq_ae_le {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    (fun _ ↦ Metric.infDist y (feasibleSet Y g) ^ 2) ≤ᵐ[P]
      fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) y)) ^ 2 | 𝒢 k i] s :=
  hReg.2.2 y hy k hk i

end SeqRegAccessors

/-- When each random constraint draw `ω k i` is independent of the substep σ-algebra `𝒢 k i`
(with `ℱ (k - 1) ≤ 𝒢 k i ≤ m₀`), filtration-level regularity `HasCondRegularity` implies
substep conditional regularity `HasSeqCondRegularity`. -/
theorem hasSeqCondRegularity_of_indep {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {ω : ℕ → Fin N → Ω → 𝒜} {c : ℝ}
    (hReg : HasCondRegularity P ℱ Y g N ω c) [IsProbabilityMeasure P]
    [m𝒜 : MeasurableSpace 𝒜]
    (h𝒢 : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ℱ (k - 1) ≤ 𝒢 k i ∧ 𝒢 k i ≤ m₀)
    (hIndep : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
      Measurable (ω k i) ∧ ProbabilityTheory.Indep (𝒢 k i) (m𝒜.comap (ω k i)) P)
    (hg_meas : ∀ y ∈ Y, ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N,
      AEStronglyMeasurable (fun a ↦ (posPart (g a y)) ^ 2) (P.map (ω k i))) :
    HasSeqCondRegularity P ℱ 𝒢 Y g ω c := by
  refine hasSeqCondRegularity_iff.mpr ⟨hReg.c_pos, h𝒢, fun y hy k hk i ↦ ?_⟩
  let H : Ω → ℝ := fun t ↦ (posPart (g (ω k i t) y)) ^ 2
  have hce_eq : P[H | ℱ (k - 1)] =ᵐ[P] P[H | 𝒢 k i] := by
    by_cases hInt : Integrable H P
    · set μ₀ : ℝ := ∫ t, H t ∂P
      have hce_G : (fun _ : Ω ↦ μ₀) =ᵐ[P] P[H | 𝒢 k i] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (h𝒢 k hk i).2 hInt
          (fun s _ _ ↦ (integrable_const μ₀).integrableOn) (fun s hs _ ↦ ?_)
          aestronglyMeasurable_const
        rw [setIntegral_const, smul_eq_mul]
        exact ((hIndep k hk i).2.setIntegral_eq_mul (h𝒢 k hk i).2
          (hIndep k hk i).1.aemeasurable hs (hg_meas y hy k hk i)).symm
      have hce_tower : P[P[H | 𝒢 k i] | ℱ (k - 1)] =ᵐ[P] P[H | ℱ (k - 1)] :=
        condExp_condExp_of_le (h𝒢 k hk i).1 (h𝒢 k hk i).2
      have hce_const : P[P[H | 𝒢 k i] | ℱ (k - 1)] =ᵐ[P] fun _ : Ω ↦ μ₀ := by
        refine (condExp_congr_ae hce_G.symm).trans ?_
        rw [condExp_const (ℱ.le (k - 1)) μ₀]
      exact (hce_tower.symm.trans hce_const).trans hce_G
    · rw [condExp_of_not_integrable hInt, condExp_of_not_integrable hInt]
  filter_upwards [hReg.infDist_sq_ae_le hy hk i, hce_eq] with s hs hEq
  simpa only [H, hEq] using hs

/-- Random sequential minibatch projection trajectory `(x, v, ω, z, d)` adapted to filtration
`ℱ` and substep σ-algebras `𝒢` on probability space `(Ω, m₀, P)`. -/
def IsSequentialTraj {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (𝒢 : ℕ → Fin N → MeasurableSpace Ω)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℕ → ℝ) (β : ℝ)
    (sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin N → Ω → 𝒜)
    (z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ s, x 0 s ∈ Y) ∧
    (∀ u ∈ Y, sf u ∈ Optimization.hilbertSubdiff f u) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ s,
      v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ s,
      IsSequentialFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun j ↦ z k j s)
        (fun i ↦ d k i s)) ∧
    (∀ k : ℕ, AEStronglyMeasurable[ℱ k] (x k) P) ∧
    (∀ k : ℕ, 1 ≤ k → AEStronglyMeasurable[ℱ (k - 1)] (v k) P) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, AEStronglyMeasurable[𝒢 k i] (z k i.castSucc) P) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N + 1), AEStronglyMeasurable (z k j) P) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ∀ y ∈ Y, AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P)

/-- Definitional unfolding of `IsSequentialTraj`. -/
theorem isSequentialTraj_def {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (ℱ : Filtration ℕ m₀) (𝒢 : ℕ → Fin N → MeasurableSpace Ω)
    (Y : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℕ → ℝ) (β : ℝ)
    (sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin N → Ω → 𝒜)
    (z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)) :
    IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d =
      ((∀ s, x 0 s ∈ Y) ∧
        (∀ u ∈ Y, sf u ∈ Optimization.hilbertSubdiff f u) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s))) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          IsSequentialFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun j ↦ z k j s)
            (fun i ↦ d k i s)) ∧
        (∀ k : ℕ, AEStronglyMeasurable[ℱ k] (x k) P) ∧
        (∀ k : ℕ, 1 ≤ k → AEStronglyMeasurable[ℱ (k - 1)] (v k) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, AEStronglyMeasurable[𝒢 k i] (z k i.castSucc) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N + 1), AEStronglyMeasurable (z k j) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ∀ y ∈ Y,
          AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P)) := rfl

/-- Characterization of `IsSequentialTraj`. -/
@[simp, grind =]
theorem isSequentialTraj_iff {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℕ → ℝ} {β : ℝ}
    {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
    {z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)}
    {d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)} :
    IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d ↔
      (∀ s, x 0 s ∈ Y) ∧
        (∀ u ∈ Y, sf u ∈ Optimization.hilbertSubdiff f u) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s))) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ s,
          IsSequentialFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun j ↦ z k j s)
            (fun i ↦ d k i s)) ∧
        (∀ k : ℕ, AEStronglyMeasurable[ℱ k] (x k) P) ∧
        (∀ k : ℕ, 1 ≤ k → AEStronglyMeasurable[ℱ (k - 1)] (v k) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, AEStronglyMeasurable[𝒢 k i] (z k i.castSucc) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N + 1), AEStronglyMeasurable (z k j) P) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, ∀ y ∈ Y,
          AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P) := Iff.rfl

section SeqTrajAccessors

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℕ → ℝ} {β : ℝ}
  {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)}
  {d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}
  (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)

include hTraj

/-- Initial point membership `x 0 s ∈ Y` from `IsSequentialTraj`. -/
theorem IsSequentialTraj.x0_mem (s : Ω) : x 0 s ∈ Y := hTraj.1 s

/-- Subgradient selection `sf u ∈ ∂f(u)` on `Y` from `IsSequentialTraj`. -/
theorem IsSequentialTraj.sf_mem {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Y) :
    sf u ∈ Optimization.hilbertSubdiff f u :=
  hTraj.2.1 u hu

/-- Objective projected subgradient update equation for `k ≥ 1` from `IsSequentialTraj`. -/
theorem IsSequentialTraj.v_eq {k : ℕ} (hk : 1 ≤ k) (s : Ω) :
    v k s = Optimization.metricProj Y (x (k - 1) s - α (k - 1) • sf (x (k - 1) s)) :=
  hTraj.2.2.1 k hk s

/-- Sequential feasibility step predicate at iteration `k ≥ 1` and sample `s`. -/
theorem IsSequentialTraj.feasStep {k : ℕ} (hk : 1 ≤ k) (s : Ω) :
    IsSequentialFeasStep Y g β (v k s) (x k s) (fun i ↦ ω k i s) (fun j ↦ z k j s)
      (fun i ↦ d k i s) :=
  hTraj.2.2.2.1 k hk s

/-- Measurability of `x k` with respect to `ℱ k` from `IsSequentialTraj`. -/
theorem IsSequentialTraj.x_meas (k : ℕ) : AEStronglyMeasurable[ℱ k] (x k) P :=
  hTraj.2.2.2.2.1 k

/-- Pre-measurability of `v k` with respect to `ℱ (k - 1)` for `k ≥ 1` from `IsSequentialTraj`. -/
theorem IsSequentialTraj.v_meas {k : ℕ} (hk : 1 ≤ k) :
    AEStronglyMeasurable[ℱ (k - 1)] (v k) P :=
  hTraj.2.2.2.2.2.1 k hk

/-- Measurability of substep iterate `z k i.castSucc` with respect to `𝒢 k i`. -/
theorem IsSequentialTraj.z_castSucc_meas {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    AEStronglyMeasurable[𝒢 k i] (z k i.castSucc) P :=
  hTraj.2.2.2.2.2.2.1 k hk i

/-- Ambient measurability of substep iterate `z k j` with respect to `P`. -/
theorem IsSequentialTraj.z_meas {k : ℕ} (hk : 1 ≤ k) (j : Fin (N + 1)) :
    AEStronglyMeasurable (z k j) P :=
  hTraj.2.2.2.2.2.2.2.1 k hk j

/-- Sample-wise measurability of `g (ω k i ·) y` for `k ≥ 1` and `y ∈ Y`. -/
theorem IsSequentialTraj.g_meas {k : ℕ} (hk : 1 ≤ k) (i : Fin N)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    AEStronglyMeasurable (fun s ↦ g (ω k i s) y) P :=
  hTraj.2.2.2.2.2.2.2.2 k hk i y hy

/-- Every intermediate iterate `v k s` (`k ≥ 1`) belongs to `Y` when `Y` is closed and convex. -/
theorem IsSequentialTraj.v_mem_Y (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) {k : ℕ}
    (hk : 1 ≤ k) (s : Ω) : v k s ∈ Y := by
  rw [hTraj.v_eq hk s]
  exact Optimization.metricProj_mem ⟨x 0 s, hTraj.x0_mem s⟩ hY_cl hY_cvx _

/-- Every substep iterate `z k j s` (`k ≥ 1`) belongs to `Y` when `Y` is closed and convex. -/
theorem IsSequentialTraj.z_mem_Y (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) {k : ℕ}
    (hk : 1 ≤ k) (j : Fin (N + 1)) (s : Ω) : z k j s ∈ Y :=
  (hTraj.feasStep hk s).z_mem_Y (hTraj.v_mem_Y hY_cl hY_cvx hk s) hY_cl hY_cvx j

/-- Every iterate `x k s` belongs to `Y` when `Y` is closed and convex. -/
theorem IsSequentialTraj.x_mem_Y (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (k : ℕ) (s : Ω) :
    x k s ∈ Y := by
  cases k with
  | zero => exact hTraj.x0_mem s
  | succ m =>
    exact (hTraj.feasStep (Nat.succ_pos m) s).x_mem_Y
      (hTraj.v_mem_Y hY_cl hY_cvx (Nat.succ_pos m) s) hY_cl hY_cvx

end SeqTrajAccessors

end SequentialUpdates

/-! ### 2. Deterministic sequential step bounds and main iterate inequality -/

section SequentialDet

/-- Pointwise single-substep sequential contraction relative to any feasible `y ∈ feasibleSet Y g`:
`‖zk i.succ - y‖ ^ 2 ≤ ‖zk i.castSucc - y‖ ^ 2 - (β * (2 - β) / Mg ^ 2) * g^+^2`. -/
theorem lem_xiter_sequential_step_point {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg β : ℝ}
    {vk xk y : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hg_bd : ∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    (hStep : IsSequentialFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ feasibleSet Y g) (i : Fin N) :
    ‖zk i.succ - y‖ ^ 2 ≤
      ‖zk i.castSucc - y‖ ^ 2 -
        (β * (2 - β) / Mg ^ 2) * (posPart (g (ωk i) (zk i.castSucc))) ^ 2 := by
  by_cases hpos : 0 < posPart (g (ωk i) (zk i.castSucc))
  · have hspec := hStep.dk_spec i
    simp only [hpos, ↓reduceIte] at hspec
    have hd0 : dk i ≠ 0 := hStep.dk_ne_zero ⟨y, hy⟩ i
    have hz_proj : zk i.succ = Optimization.metricProj Y
        (zk i.castSucc - (β * (posPart (g (ωk i) (zk i.castSucc)) / ‖dk i‖ ^ 2)) • dk i) := by
      rw [hStep.zsucc_eq i, mul_div_assoc]
    have hbas := lemma_basiter hY_cl hY_cvx hspec hd0 hβ.1 hz_proj
      (feasibleSet_subset_Y Y g hy) (posPart_of_nonpos (mem_feasibleSet_g_le hy (ωk i)))
    have hzk_mem : zk i.castSucc ∈ Y := hStep.z_mem_Y hvk hY_cl hY_cvx i.castSucc
    have hdk_le : ‖dk i‖ ≤ Mg := hStep.dk_norm_le (hg_cvx (ωk i)) (hg_bd (ωk i)) hzk_mem hpos
    have hdk_sq_pos : 0 < ‖dk i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    have hdiv : (posPart (g (ωk i) (zk i.castSucc))) ^ 2 / Mg ^ 2 ≤
        (posPart (g (ωk i) (zk i.castSucc))) ^ 2 / ‖dk i‖ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hdk_sq_pos
        (pow_le_pow_left₀ (norm_nonneg _) hdk_le 2)
    have hcoeff : 0 < β * (2 - β) := mul_pos hβ.1 (sub_pos.mpr hβ.2)
    have hmul := mul_le_mul_of_nonneg_left hdiv hcoeff.le
    rw [show β * (2 - β) * ((posPart (g (ωk i) (zk i.castSucc))) ^ 2 / Mg ^ 2) =
      (β * (2 - β) / Mg ^ 2) * (posPart (g (ωk i) (zk i.castSucc))) ^ 2 by ring] at hmul
    linarith
  · have h0 : posPart (g (ωk i) (zk i.castSucc)) = 0 :=
      le_antisymm (not_lt.mp hpos) (posPart_nonneg _)
    have hproj_eq : zk i.succ = Optimization.metricProj Y (zk i.castSucc) := by
      rw [hStep.zsucc_eq i, h0, mul_zero, zero_div, zero_smul, sub_zero]
    have hproj := norm_metricProj_sub_sq_le hY_cl hY_cvx (zk i.castSucc)
      (feasibleSet_subset_Y Y g hy)
    rw [← hproj_eq] at hproj
    have hsq_nn : 0 ≤ ‖zk i.succ - zk i.castSucc‖ ^ 2 := sq_nonneg _
    rw [h0]
    linarith

/-- Single-substep sequential feasibility distance contraction `dist^2(zk i.succ, X) ≤
dist^2(zk i.castSucc, X) - (β * (2 - β) / Mg ^ 2) * (g_{ωk i}^+(zk i.castSucc)) ^ 2`. -/
theorem lem_xiter_sequential_step {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg β : ℝ}
    {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (hne : (feasibleSet Y g).Nonempty)
    (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hg_bd : ∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    (hStep : IsSequentialFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) (i : Fin N) :
    Metric.infDist (zk i.succ) (feasibleSet Y g) ^ 2 ≤
      Metric.infDist (zk i.castSucc) (feasibleSet Y g) ^ 2 -
        (β * (2 - β) / Mg ^ 2) * (posPart (g (ωk i) (zk i.castSucc))) ^ 2 := by
  set p := Optimization.metricProj (feasibleSet Y g) (zk i.castSucc)
  have hp_mem : p ∈ feasibleSet Y g :=
    metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx (zk i.castSucc)
  have hpt := lem_xiter_sequential_step_point hY_cl hY_cvx hg_cvx hg_bd hStep hvk hβ hp_mem i
  have hleft : Metric.infDist (zk i.succ) (feasibleSet Y g) ^ 2 ≤ ‖zk i.succ - p‖ ^ 2 :=
    infDist_sq_le_norm_sub_sq hp_mem
  have hright : Metric.infDist (zk i.castSucc) (feasibleSet Y g) ^ 2 = ‖zk i.castSucc - p‖ ^ 2 :=
    infDist_sq_feasibleSet_eq_norm_sq hY_cl hY_cvx hne hg_cvx (zk i.castSucc)
  linarith

/-- Full-cycle pointwise sequential contraction relative to any feasible `y ∈ feasibleSet Y g`:
`‖xk - y‖ ^ 2 ≤ ‖vk - y‖ ^ 2 - (β * (2 - β) / Mg ^ 2) * ∑ i, (g_{ωk i}^+(zk i.castSucc)) ^ 2`. -/
theorem lem_xiter_sequential_point {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg β : ℝ}
    {vk xk y : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hg_bd : ∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    (hStep : IsSequentialFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) (hy : y ∈ feasibleSet Y g) :
    ‖xk - y‖ ^ 2 ≤
      ‖vk - y‖ ^ 2 -
        (β * (2 - β) / Mg ^ 2) * ∑ i : Fin N, (posPart (g (ωk i) (zk i.castSucc))) ^ 2 := by
  have hstep_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    lem_xiter_sequential_step_point hY_cl hY_cvx hg_cvx hg_bd hStep hvk hβ hy i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hstep_sum
  let F : Fin (N + 1) → ℝ := fun j ↦ ‖zk j - y‖ ^ 2
  have htele : ∑ i : Fin N, F i.castSucc - ∑ i : Fin N, F i.succ = F 0 - F (Fin.last N) := by
    linarith [Fin.sum_univ_succ F, Fin.sum_univ_castSucc F]
  change ∑ i : Fin N, F i.succ ≤
      ∑ i : Fin N, F i.castSucc -
        (β * (2 - β) / Mg ^ 2) * ∑ i : Fin N, (posPart (g (ωk i) (zk i.castSucc))) ^ 2
    at hstep_sum
  have hF0 : F 0 = ‖vk - y‖ ^ 2 := by dsimp [F]; rw [hStep.z0_eq]
  have hFL : F (Fin.last N) = ‖xk - y‖ ^ 2 := by dsimp [F]; rw [hStep.xk_eq]
  linarith

/-- Full-cycle sequential feasibility distance contraction:
`dist^2(xk, X) ≤ dist^2(vk, X) - (β * (2 - β) / Mg ^ 2) * ∑ i, (g_{ωk i}^+(zk i.castSucc)) ^ 2`. -/
theorem lem_xiter_sequential {n N : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg β : ℝ}
    {vk xk : EuclideanSpace ℝ (Fin n)} {ωk : Fin N → 𝒜}
    {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (hne : (feasibleSet Y g).Nonempty)
    (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω))
    (hg_bd : ∀ ω, Optimization.HasBoundedSubgradOn Y (g ω) Mg)
    (hStep : IsSequentialFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    Metric.infDist xk (feasibleSet Y g) ^ 2 ≤
      Metric.infDist vk (feasibleSet Y g) ^ 2 -
        (β * (2 - β) / Mg ^ 2) * ∑ i : Fin N, (posPart (g (ωk i) (zk i.castSucc))) ^ 2 := by
  set p := Optimization.metricProj (feasibleSet Y g) vk
  have hp_mem : p ∈ feasibleSet Y g := metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx vk
  have hpt := lem_xiter_sequential_point hY_cl hY_cvx hg_cvx hg_bd hStep hvk hβ hp_mem
  have hleft : Metric.infDist xk (feasibleSet Y g) ^ 2 ≤ ‖xk - p‖ ^ 2 :=
    infDist_sq_le_norm_sub_sq hp_mem
  have hright : Metric.infDist vk (feasibleSet Y g) ^ 2 = ‖vk - p‖ ^ 2 :=
    infDist_sq_feasibleSet_eq_norm_sq hY_cl hY_cvx hne hg_cvx vk
  linarith

/-- Deterministic one-step recurrence for the sequential minibatch algorithm combining objective
descent (`ρ = 1 / 2`) and full-cycle sequential feasibility contraction. -/
theorem seq_det_mainiter {n N : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ Mf Mg α β : ℝ} {vk xk vk1 sf_xk xStar : EuclideanSpace ℝ (Fin n)}
    {ωk : Fin N → 𝒜} {zk : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {dk : Fin N → EuclideanSpace ℝ (Fin n)}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hStep : IsSequentialFeasStep Y g β vk xk ωk zk dk) (hvk : vk ∈ Y)
    (hsf : sf_xk ∈ Optimization.hilbertSubdiff f xk)
    (hvk1 : vk1 = Optimization.metricProj Y (xk - α • sf_xk))
    (hxStar : xStar ∈ optSet Y f g) (hα_nn : 0 ≤ α) (hα_small : 0 ≤ 1 - α * μ / 2)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    ‖vk1 - xStar‖ ^ 2 + α * (f (Optimization.metricProj (feasibleSet Y g) xk) - optVal Y f g) ≤
      (1 - α * μ / 2) * ‖vk - xStar‖ ^ 2 -
        (1 - α * μ / 2) * (β * (2 - β) / Mg ^ 2) *
          ∑ i : Fin N, (posPart (g (ωk i) (zk i.castSucc))) ^ 2 +
        2 * α * Mf * ‖Optimization.metricProj (feasibleSet Y g) xk - xk‖ + α ^ 2 * Mf ^ 2 := by
  have hxk : xk ∈ Y := hStep.x_mem_Y hvk hAssump.isClosed_Y hAssump.convex_Y
  have hv := hAssump.lem_viter hxk hsf hα_nn hvk1 hxStar (ρ := 1 / 2) (by norm_num)
  have hx := lem_xiter_sequential_point hAssump.isClosed_Y hAssump.convex_Y
    hAssump.convexOn_g hAssump.hasBoundedSubgradOn_g hStep hvk hβ (mem_optSet_iff.mp hxStar).1
  have hx_mul := mul_le_mul_of_nonneg_left hx hα_small
  nlinarith

/-- Specialization of `seq_det_mainiter` along a trajectory `IsSequentialTraj` at iteration
`k ≥ 1` and sample point `s : Ω`. -/
theorem IsSequentialTraj.seq_det_mainiter {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg β : ℝ} {α : ℕ → ℝ}
    {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
    {z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)}
    {d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) (s : Ω) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ optSet Y f g) (hα_nn : 0 ≤ α k) (hα_small : 0 ≤ 1 - α k * μ / 2)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    ‖v (k + 1) s - xStar‖ ^ 2 +
        α k * (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ≤
      (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
        (1 - α k * μ / 2) * (β * (2 - β) / Mg ^ 2) *
          ∑ i : Fin N, (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2 +
        2 * α k * Mf * ‖Optimization.metricProj (feasibleSet Y g) (x k s) - x k s‖ +
        α k ^ 2 * Mf ^ 2 := by
  have hstep := hTraj.feasStep hk s
  have hvk := hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk s
  have hsf := hTraj.sf_mem (hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
  have hv1 : v (k + 1) s = Optimization.metricProj Y (x k s - α k • sf (x k s)) := by
    simpa only [Nat.add_sub_cancel] using hTraj.v_eq (Nat.le_add_left 1 k) s
  have res := Papers.arxiv_1903_02117.seq_det_mainiter (α := α k) hAssump hstep hvk hsf hv1
    hxStar hα_nn hα_small hβ
  exact res

end SequentialDet

/-! ### 3. Conditional contraction, geometric sum, and conditional recurrence -/

section SequentialCond

section PrivateCondHelpers

private lemma seq_q_bounds {c Mg β : ℝ} (hc : 0 < c) (hMg : 0 < Mg)
    (hcMg : 1 < c * Mg ^ 2) (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    0 < β * (2 - β) / (c * Mg ^ 2) ∧ β * (2 - β) / (c * Mg ^ 2) < 1 := by
  have hnum_le : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (β - 1)]
  exact ⟨div_pos (mul_pos hβ.1 (sub_pos.mpr hβ.2)) (mul_pos hc (sq_pos_of_pos hMg)),
    (div_lt_one (mul_pos hc (sq_pos_of_pos hMg))).mpr (hnum_le.trans_lt hcMg)⟩

private lemma seq_q_le_one {c Mg : ℝ} (β : ℝ) (hc : 0 < c) (hMg : 0 < Mg)
    (hcMg : 1 ≤ c * Mg ^ 2) :
    β * (2 - β) / (c * Mg ^ 2) ≤ 1 := by
  have hnum_le : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (β - 1)]
  exact (div_le_one (mul_pos hc (sq_pos_of_pos hMg))).mpr (hnum_le.trans hcMg)

private lemma seq_bNs_pos {q : ℝ} {N : ℕ} (hN : 0 < N) (hq_pos : 0 < q) (hq_lt : q < 1) :
    0 < ((1 - q) ^ N)⁻¹ - 1 := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1q_lt : 1 - q < 1 := by linarith
  have hpow_pos : 0 < (1 - q) ^ N := pow_pos h1q_pos N
  have hpow_lt : (1 - q) ^ N < 1 := pow_lt_one₀ h1q_pos.le h1q_lt hN.ne'
  have hinv_gt : 1 < ((1 - q) ^ N)⁻¹ := (one_lt_inv₀ hpow_pos).mpr hpow_lt
  linarith

private lemma geom_inv_pow_sum_eq {q : ℝ} (hq_lt : q < 1) (N : ℕ) :
    q * ∑ i : Fin N, ((1 - q) ^ (N - (i : ℕ)))⁻¹ = ((1 - q) ^ N)⁻¹ - 1 := by
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq_lt).ne'
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ, mul_add]
    have hshift :
        ∑ i : Fin N, ((1 - q) ^ (N + 1 - (i.succ : ℕ)))⁻¹ =
          ∑ i : Fin N, ((1 - q) ^ (N - (i : ℕ)))⁻¹ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.val_succ, Nat.succ_sub_succ]
    rw [hshift, ih, Fin.val_zero, Nat.sub_zero, pow_succ]
    field_simp [h1q_ne]
    ring

private lemma condExp_finsetSum_apply {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ι : Type*} (S : Finset ι) (F : ι → Ω → ℝ)
    (hF : ∀ i ∈ S, Integrable (F i) P) :
    P[fun s ↦ ∑ i ∈ S, F i s | m] =ᵐ[P] fun s ↦ ∑ i ∈ S, P[F i | m] s := by
  have h := condExp_finsetSum hF m
  rw [show (∑ i ∈ S, F i) = fun s ↦ ∑ i ∈ S, F i s from funext fun _ ↦ Finset.sum_apply _ _ _]
    at h
  filter_upwards [h] with s hs
  simpa only [Finset.sum_apply] using hs

private lemma ae_ball_finset {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {ι : Type*} (S : Finset ι) {p : ι → Ω → Prop} (hp : ∀ i ∈ S, ∀ᵐ s ∂P, p i s) :
    ∀ᵐ s ∂P, ∀ i ∈ S, p i s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ by simp at hi
  | @insert a s ha ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with x hx1 hx2 i hi
    rcases Finset.mem_insert.mp hi with rfl | his <;> [exact hx1; exact hx2 i his]

private lemma condExp_seq_rewrite {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {L1 L2 R1 R3 Gsum : Ω → ℝ} (a c1 c2 c3 c4 : ℝ)
    (hL1 : Integrable L1 P) (hL2 : Integrable L2 P) (hR1 : Integrable R1 P)
    (hR3 : Integrable R3 P) (hG : Integrable Gsum P)
    (hdet : ∀ s, L1 s + a * L2 s ≤ c1 * R1 s - c2 * Gsum s + c3 * R3 s + c4) :
    P[L1 | m] + a • P[L2 | m] ≤ᵐ[P]
      fun s ↦ c1 * P[R1 | m] s - c2 * P[Gsum | m] s + c3 * P[R3 | m] s + c4 := by
  have ht1 := hR1.smul c1
  have ht2 := hG.smul c2
  have ht3 := hR3.smul c3
  have ht12 := ht1.sub ht2
  have ht123 := ht12.add ht3
  have hmono := condExp_mono (m := m) (f := L1 + a • L2)
    (g := (c1 • R1 - c2 • Gsum + c3 • R3) + fun _ ↦ c4)
    (hL1.add (hL2.smul a)) (ht123.add (integrable_const c4)) (Eventually.of_forall fun s ↦ by
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hdet s)
  filter_upwards [hmono, condExp_add hL1 (hL2.smul a) m, condExp_smul a L2 m,
    condExp_add ht123 (integrable_const c4) m, condExp_add ht12 ht3 m, condExp_sub ht1 ht2 m,
    condExp_smul c1 R1 m, condExp_smul c2 Gsum m, condExp_smul c3 R3 m] with
      s h0 hl1' hl2' hr1' hr2' hr3' hs1' hs2' hs3'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [hl1', hl2', hr1', hr2', hr3', hs1', hs2', hs3', condExp_const hm c4] at h0
  exact h0

private lemma infDist_le_radius_of_mem_Y {n : ℕ} {𝒜 : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg : ℝ}
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    Metric.infDist y (feasibleSet Y g) ≤ 2 * Mf / μ := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  calc Metric.infDist y (feasibleSet Y g) ≤ dist y xStar :=
        Metric.infDist_le_dist_of_mem (mem_optSet_iff.mp hxStar).1
    _ = ‖y - xStar‖ := dist_eq_norm y xStar
    _ ≤ 2 * Mf / μ := norm_sub_opt_le_of_mem hAssump hy hxStar

end PrivateCondHelpers

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg c β : ℝ} {α : ℕ → ℝ}
  {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)}
  {d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}

/-- Single-substep conditional expectation distance contraction along `IsSequentialTraj` at
iteration `k ≥ 1` and substep `i : Fin N`:
`P[dist^2(z k i.succ, X) | ℱ (k - 1)] ≤ᵐ[P] (1 - q) * P[dist^2(z k i.castSucc, X) | ℱ (k - 1)]`. -/
theorem seq_condExp_substep_le [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) (hβ : β ∈ Set.Ioo (0 : ℝ) 2) (i : Fin N) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    P[fun s ↦ Metric.infDist (z k i.succ s) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
      fun s ↦ (1 - q) *
        P[fun t ↦ Metric.infDist (z k i.castSucc t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s := by
  set q := β * (2 - β) / (c * Mg ^ 2)
  have hbridge := condExp_posPart_sq_iterate_ge (hReg.le_m0 hk i) hAssump (ω k i) hReg.c_pos
    (hTraj.z_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk i.castSucc)
    (hTraj.z_castSucc_meas hk i) (fun y hy ↦ hTraj.g_meas hk i hy)
    (fun y hy ↦ hReg.infDist_sq_ae_le hy hk i)
  have hint_succ := integrable_infDist_sq_of_mem_Y hAssump
    (hTraj.z_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk i.succ) (hTraj.z_meas hk i.succ)
  have hint_cast := integrable_infDist_sq_of_mem_Y hAssump
    (hTraj.z_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk i.castSucc) (hTraj.z_meas hk i.castSucc)
  have hce_cast_self :
      P[fun s ↦ Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2 | 𝒢 k i] =ᵐ[P]
        fun s ↦ Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2 :=
    condExp_of_aestronglyMeasurable' (hReg.le_m0 hk i)
      (((Metric.lipschitz_infDist_pt (feasibleSet Y g)).continuous.pow
        2).comp_aestronglyMeasurable (hTraj.z_castSucc_meas hk i)) hint_cast
  have hce_mono_G := condExp_mono (m := 𝒢 k i) hint_succ
    (hint_cast.sub (hbridge.1.smul (β * (2 - β) / Mg ^ 2))) (Eventually.of_forall fun s ↦
      lem_xiter_sequential_step hAssump.isClosed_Y hAssump.convex_Y hAssump.nonempty_feasibleSet
        hAssump.convexOn_g hAssump.hasBoundedSubgradOn_g (hTraj.feasStep hk s)
        (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk s) hβ i)
  have hce_G :
      P[fun s ↦ Metric.infDist (z k i.succ s) (feasibleSet Y g) ^ 2 | 𝒢 k i] ≤ᵐ[P]
        fun s ↦ (1 - q) * Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2 := by
    filter_upwards [hce_mono_G,
      condExp_sub hint_cast (hbridge.1.smul (β * (2 - β) / Mg ^ 2)) (𝒢 k i),
      condExp_smul (β * (2 - β) / Mg ^ 2)
        (fun s ↦ (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2) (𝒢 k i),
      hce_cast_self, hbridge.2] with s hs1 hs2 hs3 hs4 hs5
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs2 hs3
    rw [hs2, hs3, hs4] at hs1
    have hce_low : Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2 / c ≤
        P[fun t ↦ (posPart (g (ω k i t) (z k i.castSucc t))) ^ 2 | 𝒢 k i] s :=
      (div_le_iff₀' hReg.c_pos).mpr hs5
    have hmul := mul_le_mul_of_nonneg_left hce_low
      (div_nonneg (mul_nonneg hβ.1.le (sub_nonneg.mpr hβ.2.le)) (sq_nonneg Mg))
    rw [show (β * (2 - β) / Mg ^ 2) *
        (Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2 / c) =
      q * Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2 by dsimp [q]; ring] at hmul
    linarith
  have hce_F := condExp_mono (m := ℱ (k - 1)) integrable_condExp (hint_cast.smul (1 - q)) hce_G
  filter_upwards [hce_F,
    condExp_condExp_of_le (hReg.le_left hk i) (hReg.le_m0 hk i)
      (f := fun s ↦ Metric.infDist (z k i.succ s) (feasibleSet Y g) ^ 2),
    condExp_smul (1 - q)
      (fun t ↦ Metric.infDist (z k i.castSucc t) (feasibleSet Y g) ^ 2) (ℱ (k - 1))] with
      s hs1 hs2 hs3
  simp only [Pi.smul_apply, smul_eq_mul] at hs3
  linarith

/-- Geometric power contraction across sequential substeps: for every `j : Fin (N + 1)`,
`P[dist^2(x k, X) | ℱ (k - 1)] ≤ᵐ[P] (1 - q) ^ (N - (j : ℕ)) * P[dist^2(z k j, X) | ℱ (k - 1)]`. -/
theorem condExp_infDist_xk_le_pow_mul [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) (hcMg : 1 ≤ c * Mg ^ 2) (hβ : β ∈ Set.Ioo (0 : ℝ) 2)
    (j : Fin (N + 1)) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    P[fun s ↦ Metric.infDist (x k s) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
      fun s ↦ (1 - q) ^ (N - (j : ℕ)) *
        P[fun t ↦ Metric.infDist (z k j t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s := by
  set q := β * (2 - β) / (c * Mg ^ 2)
  have hq_le : q ≤ 1 := seq_q_le_one β hReg.c_pos hAssump.mg_pos hcMg
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hback : ∀ m : ℕ, (hm : m ≤ N) →
      P[fun s ↦ Metric.infDist (x k s) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
        fun s ↦ (1 - q) ^ m *
          P[fun t ↦ Metric.infDist (z k ⟨N - m, by omega⟩ t) (feasibleSet Y g) ^ 2 |
            ℱ (k - 1)] s := by
    intro m
    induction m with
    | zero =>
      intro _
      have hxk_eq : (fun s ↦ Metric.infDist (x k s) (feasibleSet Y g) ^ 2) =
          fun s ↦ Metric.infDist (z k ⟨N - 0, by omega⟩ s) (feasibleSet Y g) ^ 2 := by
        ext s
        have hlast := (hTraj.feasStep hk s).xk_eq
        rw [show (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N by ext; simp, ← hlast]
      rw [hxk_eq]
      exact Eventually.of_forall fun s ↦ by simp
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      let i : Fin N := ⟨N - (m + 1), by omega⟩
      have hsub := seq_condExp_substep_le hAssump hReg hTraj hk hβ i
      have hi_succ : i.succ = ⟨N - m, by omega⟩ := by
        ext; simp [i]; omega
      have hi_cast : i.castSucc = ⟨N - (m + 1), by omega⟩ := by
        ext; simp [i]
      rw [hi_succ, hi_cast] at hsub
      filter_upwards [ih', hsub] with s hs1 hs2
      have hmul := mul_le_mul_of_nonneg_left hs2 (pow_nonneg h1q_nn m)
      have hpow : (1 - q) ^ m * ((1 - q) * P[fun t ↦
          Metric.infDist (z k ⟨N - (m + 1), by omega⟩ t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s) =
          (1 - q) ^ (m + 1) * P[fun t ↦ Metric.infDist (z k ⟨N - (m + 1), by omega⟩ t)
            (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s := by
        rw [pow_succ']; ring
      exact hs1.trans (hmul.trans_eq hpow)
  have hm : N - (j : ℕ) ≤ N := Nat.sub_le N j
  have hj_eq : (⟨N - (N - (j : ℕ)), by omega⟩ : Fin (N + 1)) = j := by
    ext; simp; omega
  simpa only [hj_eq] using hback (N - (j : ℕ)) hm

/-- Geometric-sum conditional lower bound on the sequential constraint violations:
`bNs • P[dist^2(x k, X) | ℱ (k - 1)] ≤ᵐ[P] (β * (2 - β) / Mg ^ 2) • P[∑ i, (g^+)^2 | ℱ (k - 1)]`,
where `bNs := ((1 - q) ^ N)⁻¹ - 1`. -/
theorem condExp_seq_sum_posPart_sq_ge [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) (hcMg : 1 < c * Mg ^ 2) (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    bNs • P[fun s ↦ Metric.infDist (x k s) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
      (β * (2 - β) / Mg ^ 2) •
        P[fun s ↦ ∑ i : Fin N, (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2 | ℱ (k - 1)] := by
  set q := β * (2 - β) / (c * Mg ^ 2)
  set bNs := ((1 - q) ^ N)⁻¹ - 1
  obtain ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hbridge : ∀ i : Fin N,
      Integrable (fun s ↦ (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2) P ∧
        (fun s ↦ Metric.infDist (z k i.castSucc s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
          fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) (z k i.castSucc t))) ^ 2 | 𝒢 k i] s :=
    fun i ↦ condExp_posPart_sq_iterate_ge (hReg.le_m0 hk i) hAssump (ω k i) hReg.c_pos
      (hTraj.z_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk i.castSucc)
      (hTraj.z_castSucc_meas hk i) (fun y hy ↦ hTraj.g_meas hk i hy)
      (fun y hy ↦ hReg.infDist_sq_ae_le hy hk i)
  have hce_sum := condExp_finsetSum_apply (m := ℱ (k - 1)) (P := P) Finset.univ
    (fun i s ↦ (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2) fun i _ ↦ (hbridge i).1
  have hstep_ae : ∀ i : Fin N, ∀ᵐ s ∂P,
      ((1 / c) * ((1 - q) ^ (N - (i : ℕ)))⁻¹) *
          P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s ≤
        P[fun t ↦ (posPart (g (ω k i t) (z k i.castSucc t))) ^ 2 | ℱ (k - 1)] s := by
    intro i
    have hint_cast := integrable_infDist_sq_of_mem_Y hAssump
      (hTraj.z_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk i.castSucc) (hTraj.z_meas hk i.castSucc)
    have hmono := condExp_mono (m := ℱ (k - 1)) hint_cast (integrable_condExp.smul c) (hbridge i).2
    have hpow := condExp_infDist_xk_le_pow_mul hAssump hReg hTraj hk hcMg.le hβ i.castSucc
    rw [Fin.val_castSucc] at hpow
    filter_upwards [hmono,
      condExp_smul c (P[fun t ↦ (posPart (g (ω k i t) (z k i.castSucc t))) ^ 2 | 𝒢 k i])
        (ℱ (k - 1)),
      condExp_condExp_of_le (hReg.le_left hk i) (hReg.le_m0 hk i)
        (f := fun t ↦ (posPart (g (ω k i t) (z k i.castSucc t))) ^ 2),
      hpow] with s hs1 hs2 hs3 hs4
    simp only [Pi.smul_apply, smul_eq_mul] at hs2
    rw [hs2, hs3] at hs1
    have hpow_pos : 0 < (1 - q) ^ (N - (i : ℕ)) := pow_pos h1q_pos _
    have hinv_le : ((1 - q) ^ (N - (i : ℕ)))⁻¹ *
        P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s ≤
        P[fun t ↦ Metric.infDist (z k i.castSucc t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s := by
      rw [inv_mul_eq_div]
      exact (div_le_iff₀' hpow_pos).mpr hs4
    have h1 := mul_le_mul_of_nonneg_left (hinv_le.trans hs1)
      (div_nonneg zero_le_one hReg.c_pos.le)
    rw [← mul_assoc] at h1
    refine h1.trans_eq ?_
    field_simp [hReg.c_pos.ne']
  have hcoeff_nn : 0 ≤ β * (2 - β) / Mg ^ 2 :=
    div_nonneg (mul_nonneg hβ.1.le (sub_nonneg.mpr hβ.2.le)) (sq_nonneg Mg)
  filter_upwards [hce_sum, ae_ball_finset (P := P) Finset.univ fun i _ ↦ hstep_ae i] with
      s hs_sum hs_all
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hs_sum]
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N)))
    fun i _ ↦ hs_all i (Finset.mem_univ i)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
  refine le_trans ?_ hmul
  have hgeom : (β * (2 - β) / Mg ^ 2) * ((1 / c) * ∑ i : Fin N, ((1 - q) ^ (N - (i : ℕ)))⁻¹) =
      bNs := by
    rw [← mul_assoc, show (β * (2 - β) / Mg ^ 2) * (1 / c) = q by dsimp [q]; ring]
    exact geom_inv_pow_sum_eq hq_lt N
  rw [← mul_assoc, hgeom]

/-- Conditional expectation one-step recurrence for the sequential algorithm with parameter `η > 0`
when `0 < 1 - α k * μ / 2`. -/
theorem seq_condExp_recurrence [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c) (hN : 0 < N)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) (hcMg : 1 < c * Mg ^ 2) (hβ : β ∈ Set.Ioo (0 : ℝ) 2)
    (hα_nn : 0 ≤ α k) (hα_small : 0 < 1 - α k * μ / 2) {η : ℝ} (hη : 0 < η)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    (0 < q ∧ q < 1 ∧ 0 < bNs) ∧
      (P[fun s ↦ ‖v (k + 1) s - xStar‖ ^ 2 | ℱ (k - 1)] +
          α k • P[fun s ↦ f (Optimization.metricProj (feasibleSet Y g) (x k s)) -
            optVal Y f g | ℱ (k - 1)]) ≤ᵐ[P]
        fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
          ((1 - α k * μ / 2) * bNs - η) *
            P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s +
          α k ^ 2 * (1 + 1 / η) * Mf ^ 2 := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  set q := β * (2 - β) / (c * Mg ^ 2)
  set bNs := ((1 - q) ^ N)⁻¹ - 1
  obtain ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  have hbNs_pos : 0 < bNs := seq_bNs_pos hN hq_pos hq_lt
  have hbridge : ∀ i : Fin N,
      Integrable (fun s ↦ (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2) P :=
    fun i ↦ (condExp_posPart_sq_iterate_ge (hReg.le_m0 hk i) hAssump (ω k i) hReg.c_pos
      (hTraj.z_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk i.castSucc)
      (hTraj.z_castSucc_meas hk i) (fun y hy ↦ hTraj.g_meas hk i hy)
      (fun y hy ↦ hReg.infDist_sq_ae_le hy hk i)).1
  have hint_Gsum :
      Integrable (fun s ↦ ∑ i : Fin N, (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2) P := by
    have h := integrable_finsetSum' (Finset.univ : Finset (Fin N)) fun i _ ↦ hbridge i
    rwa [show (∑ i : Fin N, fun s ↦ (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2) =
      fun s ↦ ∑ i : Fin N, (posPart (g (ω k i s) (z k i.castSucc s))) ^ 2 from
        funext fun _ ↦ Finset.sum_apply _ _ _] at h
  have hint_vk := integrable_norm_sub_sq_of_mem_Y hAssump
    (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk) ((hTraj.v_meas hk).mono hm) xStar
  have hce_vk_self : P[fun s ↦ ‖v k s - xStar‖ ^ 2 | ℱ (k - 1)] =ᵐ[P]
      fun s ↦ ‖v k s - xStar‖ ^ 2 := condExp_of_aestronglyMeasurable' hm
    ((((continuous_id.sub continuous_const).norm).pow 2).comp_aestronglyMeasurable
      (hTraj.v_meas hk)) hint_vk
  have hce := condExp_seq_rewrite hm (α k) (1 - α k * μ / 2)
    ((1 - α k * μ / 2) * (β * (2 - β) / Mg ^ 2)) η
    (α k ^ 2 * (1 + 1 / η) * Mf ^ 2)
    (integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y
      (Nat.le_add_left 1 k)) ((hTraj.v_meas (Nat.le_add_left 1 k)).mono (ℱ.le k)) xStar)
    (integrable_f_metricProj_sub_optVal_of_mem_Y hAssump ((hTraj.x_meas k).mono (ℱ.le k))) hint_vk
    (integrable_infDist_sq_of_mem_Y hAssump
      (hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k) ((hTraj.x_meas k).mono (ℱ.le k)))
    hint_Gsum fun s ↦ by
      have h := hTraj.seq_det_mainiter hAssump hk s hxStar hα_nn hα_small.le hβ
      set px := Optimization.metricProj (feasibleSet Y g) (x k s)
      have hyoung : 2 * α k * Mf * ‖px - x k s‖ ≤
          η * ‖px - x k s‖ ^ 2 + α k ^ 2 * (1 / η) * Mf ^ 2 := by
        have hsq : 0 ≤ (α k * Mf - η * ‖px - x k s‖) ^ 2 := sq_nonneg _
        have hdiv : η * (2 * α k * Mf * ‖px - x k s‖) ≤
            η * (η * ‖px - x k s‖ ^ 2 + α k ^ 2 * (1 / η) * Mf ^ 2) := by
          have hmul_id :
              η * (η * ‖px - x k s‖ ^ 2 + α k ^ 2 * (1 / η) * Mf ^ 2) =
                η ^ 2 * ‖px - x k s‖ ^ 2 + α k ^ 2 * Mf ^ 2 := by
            field_simp [hη.ne']
          linarith [show (α k * Mf - η * ‖px - x k s‖) ^ 2 =
            α k ^ 2 * Mf ^ 2 - η * (2 * α k * Mf * ‖px - x k s‖) +
              η ^ 2 * ‖px - x k s‖ ^ 2 by ring]
        exact le_of_mul_le_mul_left hdiv hη
      rw [show ‖px - x k s‖ ^ 2 = Metric.infDist (x k s) (feasibleSet Y g) ^ 2 by
        rw [norm_sub_rev, infDist_sq_feasibleSet_eq_norm_sq hAssump.isClosed_Y hAssump.convex_Y
          hAssump.nonempty_feasibleSet hAssump.convexOn_g]] at hyoung
      nlinarith
  refine ⟨⟨hq_pos, hq_lt, hbNs_pos⟩, ?_⟩
  have hsum_lb := condExp_seq_sum_posPart_sq_ge hAssump hReg hTraj hk hcMg hβ
  filter_upwards [hce, hce_vk_self, hsum_lb] with s h0 hvk_s hlb_s
  simp only [Pi.smul_apply, smul_eq_mul] at hlb_s
  rw [hvk_s] at h0
  have hmul := mul_le_mul_of_nonneg_left hlb_s hα_small.le
  linarith [show ((1 - α k * μ / 2) * bNs - η) *
      P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s =
    (1 - α k * μ / 2) * (bNs * P[fun t ↦
      Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s) -
      η * P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s by ring]

end SequentialCond

/-! ### 4. Weighted recurrence and convergence rates for the sequential algorithm -/

section SequentialRates

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {ℱ : Filtration ℕ m₀} {𝒢 : ℕ → Fin N → MeasurableSpace Ω}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg c β : ℝ} {α : ℕ → ℝ}
  {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z : ℕ → Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)}
  {d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}

private lemma seq_k1_bound [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    (hα1 : α 1 = 2 / μ) (hcMg : 1 < c * Mg ^ 2) (hβ : β ∈ Set.Ioo (0 : ℝ) 2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P + (2 / μ) *
        ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P +
        (bNs / 6) * ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P ≤
      (38 / 3) * (Mf ^ 2 / μ ^ 2) := by
  set q := β * (2 - β) / (c * Mg ^ 2)
  set bNs := ((1 - q) ^ N)⁻¹ - 1
  obtain ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hpow_pos : 0 < (1 - q) ^ N := pow_pos h1q_pos N
  have hpow_le : (1 - q) ^ N ≤ 1 := pow_le_one₀ h1q_pos.le (by linarith)
  have hbNs_nn : 0 ≤ bNs := by
    have : 1 ≤ ((1 - q) ^ N)⁻¹ := (one_le_inv₀ hpow_pos).mpr hpow_le
    linarith
  have hint_v2 := integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y
    hAssump.convex_Y (k := 2) (Nat.le_succ 1)) ((hTraj.v_meas (k := 2) (Nat.le_succ 1)).mono
      (ℱ.le 1)) xStar
  have hint_fx1 :=
    integrable_f_metricProj_sub_optVal_of_mem_Y hAssump ((hTraj.x_meas 1).mono (ℱ.le 1))
  have hint_dv1 := integrable_infDist_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y
    hAssump.convex_Y (k := 1) le_rfl) ((hTraj.v_meas (k := 1) le_rfl).mono (ℱ.le 0))
  have hpart1 : ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P + (2 / μ) *
      ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P ≤
      12 * (Mf ^ 2 / μ ^ 2) := by
    have hpt : ∀ s, ‖v 2 s - xStar‖ ^ 2 + (2 / μ) * (f (Optimization.metricProj (feasibleSet Y g)
        (x 1 s)) - optVal Y f g) ≤ 12 * (Mf ^ 2 / μ ^ 2) := fun s ↦ by
      have hx1Y := hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y 1 s
      have hv := hAssump.lem_viter hx1Y (hTraj.sf_mem hx1Y)
        (by rw [hα1]; exact div_nonneg zero_le_two hAssump.mu_pos.le)
        (hTraj.v_eq (k := 2) (Nat.le_succ 1) s) hxStar (ρ := 1 / 2) (by norm_num)
      rw [hα1, show 2 * (2 / μ) * (1 - 1 / 2) = 2 / μ by ring, show 1 - (2 / μ) * (1 / 2) * μ = 0
        by field_simp [hAssump.mu_pos.ne']; ring, zero_mul, zero_add] at hv
      have hdist_le : ‖Optimization.metricProj (feasibleSet Y g) (x 1 s) - x 1 s‖ ≤ 2 * Mf / μ := by
        rw [norm_sub_rev, ← infDist_feasibleSet_eq_norm hAssump.isClosed_Y hAssump.convex_Y
          hAssump.nonempty_feasibleSet hAssump.convexOn_g]
        exact infDist_le_radius_of_mem_Y hAssump hx1Y
      have hmu := hAssump.mu_pos
      have hmf := hAssump.mf_pos
      have hmul := (mul_le_mul_of_nonneg_left hdist_le
          (by positivity : 0 ≤ 2 * (2 / μ) * Mf)).trans_eq
        (by ring : 2 * (2 / μ) * Mf * (2 * Mf / μ) = 8 * (Mf ^ 2 / μ ^ 2))
      linarith [show (2 / μ) ^ 2 * Mf ^ 2 = 4 * (Mf ^ 2 / μ ^ 2) by ring]
    have hmono := integral_mono (hint_v2.add (hint_fx1.const_mul (2 / μ)))
      (integrable_const (12 * (Mf ^ 2 / μ ^ 2))) hpt
    change ∫ s, (‖v 2 s - xStar‖ ^ 2 + 2 / μ * (f (Optimization.metricProj (feasibleSet Y g)
      (x 1 s)) - optVal Y f g)) ∂P ≤ ∫ _, (12 * (Mf ^ 2 / μ ^ 2)) ∂P at hmono
    rw [integral_add hint_v2 (hint_fx1.const_mul (2 / μ)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hmono
    exact hmono
  have hpart2 : (bNs / 6) * ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P ≤
      (2 / 3) * (Mf ^ 2 / μ ^ 2) := by
    have hpow := condExp_infDist_xk_le_pow_mul hAssump hReg hTraj (k := 1) le_rfl hcMg.le hβ 0
    have hz0 : (fun t ↦ Metric.infDist (z 1 0 t) (feasibleSet Y g) ^ 2) =
        fun t ↦ Metric.infDist (v 1 t) (feasibleSet Y g) ^ 2 := by
      ext t
      rw [(hTraj.feasStep (k := 1) le_rfl t).z0_eq]
    rw [Fin.val_zero, Nat.sub_zero, hz0] at hpow
    have hmono := integral_mono_ae
      (integrable_condExp (m := ℱ 0) (μ := P)
        (f := fun s ↦ Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2))
      (integrable_condExp.const_mul ((1 - q) ^ N)) hpow
    rw [integral_condExp (ℱ.le 0), integral_const_mul, integral_condExp (ℱ.le 0)] at hmono
    have hdv1_bd : ∫ s, Metric.infDist (v 1 s) (feasibleSet Y g) ^ 2 ∂P ≤ 4 * (Mf ^ 2 / μ ^ 2) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono hint_dv1
        (integrable_const (4 * (Mf ^ 2 / μ ^ 2))) fun s ↦ (pow_le_pow_left₀ Metric.infDist_nonneg
          (infDist_le_radius_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y
            le_rfl s)) 2).trans_eq (by rw [div_pow, mul_pow]; ring)
    have hbNs_prod : bNs * (1 - q) ^ N = 1 - (1 - q) ^ N := by
      dsimp [bNs]
      field_simp [hpow_pos.ne']
    have hmul := (mul_le_mul_of_nonneg_left
      (hmono.trans (mul_le_mul_of_nonneg_left hdv1_bd hpow_pos.le))
      (div_nonneg hbNs_nn (by norm_num : (0 : ℝ) ≤ 6))).trans_eq
      (by rw [show (bNs / 6) * ((1 - q) ^ N * (4 * (Mf ^ 2 / μ ^ 2))) =
          (2 * (bNs * (1 - q) ^ N) / 3) * (Mf ^ 2 / μ ^ 2) by ring, hbNs_prod])
    have hcoef_le : 2 * (1 - (1 - q) ^ N) / 3 ≤ 2 / 3 := by linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right hcoef_le
      (div_nonneg (sq_nonneg Mf) (sq_nonneg μ)))
  linarith

private lemma seq_k2_step [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c) (hN : 0 < N)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hcMg : 1 < c * Mg ^ 2)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    ∀ k : ℕ, 2 ≤ k →
      ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P -
          (1 / 6) * bNs * ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / bNs) * Mf ^ 2 := by
  intro q bNs k hk
  have hk1 : 1 ≤ k := by omega
  have hmu := hAssump.mu_pos
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hα_nn : 0 ≤ α k := by rw [hα k]; positivity
  have hα_mul : α k * μ / 2 = 2 / ((k : ℝ) + 1) := by
    rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
  have hα_fact : α k = (2 / μ) * (2 / ((k : ℝ) + 1)) := by
    rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
  have hγ_le : 2 / ((k : ℝ) + 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hα_small : 0 < 1 - α k * μ / 2 := by linarith
  obtain ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  have hbNs_pos : 0 < bNs := seq_bNs_pos hN hq_pos hq_lt
  set η : ℝ := (1 / 2) * (1 - α k * μ / 2) * bNs
  have hη_pos : 0 < η := mul_pos (mul_pos (by norm_num) hα_small) hbNs_pos
  obtain ⟨_, hce⟩ := seq_condExp_recurrence hAssump hReg hN hTraj hk1 hcMg hβ hα_nn hα_small
    hη_pos hxStar
  have hint_vk := integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y
    hAssump.convex_Y hk1) ((hTraj.v_meas hk1).mono (ℱ.le (k - 1))) xStar
  let C1 := P[fun t ↦ ‖v (k + 1) t - xStar‖ ^ 2 | ℱ (k - 1)]
  let C2 := P[fun t ↦
    f (Optimization.metricProj (feasibleSet Y g) (x k t)) - optVal Y f g | ℱ (k - 1)]
  let C3 := P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)]
  have hce' : (fun s ↦ C1 s + α k * C2 s) ≤ᵐ[P]
      fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
        ((1 - α k * μ / 2) * bNs - η) * C3 s + α k ^ 2 * (1 + 1 / η) * Mf ^ 2 := by
    filter_upwards [hce] with s hs
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs
  have hint_r1 := hint_vk.const_mul (1 - α k * μ / 2)
  have hint_r2 := (integrable_condExp (f := fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2)
    (m := ℱ (k - 1)) (μ := P)).const_mul ((1 - α k * μ / 2) * bNs - η)
  have hint_r12 : Integrable (fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
      ((1 - α k * μ / 2) * bNs - η) * C3 s) P := hint_r1.sub hint_r2
  have hmono := integral_mono_ae ((integrable_condExp : Integrable C1 P).add
    ((integrable_condExp : Integrable C2 P).const_mul (α k)))
    (hint_r12.add (integrable_const _)) hce'
  change (∫ s, (C1 s + α k * C2 s) ∂P) ≤
      ∫ s, (((1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
        ((1 - α k * μ / 2) * bNs - η) * C3 s) +
        α k ^ 2 * (1 + 1 / η) * Mf ^ 2) ∂P at hmono
  rw [integral_add integrable_condExp (integrable_condExp.const_mul (α k)), integral_const_mul,
    integral_add hint_r12 (integrable_const _), integral_sub hint_r1 hint_r2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_condExp (ℱ.le (k - 1)), integral_condExp (ℱ.le (k - 1)),
    integral_condExp (ℱ.le (k - 1))] at hmono
  have hdist_coeff : (1 / 6) * bNs ≤ (1 - α k * μ / 2) * bNs - η := by
    have hη_eq : (1 - α k * μ / 2) * bNs - η = (1 / 2) * (1 - α k * μ / 2) * bNs := by
      dsimp [η]; ring
    rw [hη_eq]
    nlinarith
  have hnoise_coeff : 1 / η ≤ 6 / bNs := by
    have hη_id : 1 / η = (4 / (2 - α k * μ)) / bNs := by
      dsimp [η]; field_simp [(show 2 - α k * μ ≠ 0 by linarith), hbNs_pos.ne']; ring
    rw [hη_id]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) hbNs_pos.le
  have hterm2 : α k ^ 2 * (1 + 1 / η) * Mf ^ 2 ≤
      (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / bNs) * Mf ^ 2 := by
    rw [show α k ^ 2 = (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 by
      rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl 1) hnoise_coeff) (by positivity)) (sq_nonneg Mf)
  rw [hα_mul] at hmono hdist_coeff
  rw [hα_fact] at hmono hterm2
  have hdist_mul := mul_le_mul_of_nonneg_right hdist_coeff
    (integral_nonneg (μ := P) fun s ↦ sq_nonneg (Metric.infDist (x k s) (feasibleSet Y g)))
  dsimp only [q, bNs] at *
  linarith [hmono, hdist_mul, hterm2]

/-- Weighted recurrence for the sequential minibatch projection algorithm with diminishing stepsize
`α k = 4 / (μ * (k + 1))` and `bNs = ((1 - q) ^ N)⁻¹ - 1`, valid for all `t ≥ 1`. -/
theorem seq_weighted_recurrence [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c) (hN : 0 < N)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hcMg : 1 < c * Mg ^ 2)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          sumSqSucc t / (((t : ℝ) + 1) * μ) *
            ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          bNs * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        (38 / 3) * (Mf ^ 2 / μ ^ 2) + 4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / bNs) * Mf ^ 2 :=
  let ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  (weighted_avg_recurrence_from_two hAssump
    (fun k _ s ↦ hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
    (fun k _ ↦ (hTraj.x_meas k).mono (ℱ.le k)) (seq_bNs_pos hN hq_pos hq_lt)
    (seq_k1_bound hAssump hReg hTraj (by rw [hα 1]; push_cast; ring) hcMg hβ hxStar)
    (seq_k2_step hAssump hReg hN hTraj hα hcMg hβ hxStar)).1

/-- Explicit finite-time suboptimality and feasibility convergence rates for `weightedAvgX t x`
generated by the sequential minibatch projection algorithm, displaying exact `bNs` scaling and
`bNs`-uniform constants when `1 ≤ bNs`. -/
theorem theorem_seq_explicit [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c) (hN : 0 < N)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hcMg : 1 < c * Mg ^ 2)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    (∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (39 * Mf ^ 2 / μ) * (1 + 6 / bNs) / (t : ℝ) +
          (Real.sqrt 936 * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / bNs) / (Real.sqrt bNs * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 936 * (Mf / μ)) * Real.sqrt (1 + 6 / bNs) / (Real.sqrt bNs * (t : ℝ))) ∧
    (1 ≤ bNs → ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (273 * Mf ^ 2 / μ) / (t : ℝ) +
          (Real.sqrt 6552 * (Mf ^ 2 / μ)) / (Real.sqrt bNs * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 6552 * (Mf / μ)) / (Real.sqrt bNs * (t : ℝ))) := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  obtain ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  have h := weighted_avg_recurrence_from_two hAssump
    (fun k _ s ↦ hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
    (fun k _ ↦ (hTraj.x_meas k).mono (ℱ.le k)) (seq_bNs_pos hN hq_pos hq_lt)
    (seq_k1_bound hAssump hReg hTraj (by rw [hα 1]; push_cast; ring) hcMg hβ hxStar)
    (seq_k2_step hAssump hReg hN hTraj hα hcMg hβ hxStar)
  exact ⟨h.2.1, h.2.2.1⟩

/-- Sublinear `O(1 / t + 1 / (√b_N^s * t))` expected suboptimality and `O(1 / (√b_N^s * t))`
expected feasibility violation rates for the weighted average iterates `weightedAvgX t x` of the
sequential random minibatch projection algorithm, for all `t ≥ 1`. -/
theorem theorem_seq [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasSeqCondRegularity P ℱ 𝒢 Y g ω c) (hN : 0 < N)
    (hTraj : IsSequentialTraj P ℱ 𝒢 Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hcMg : 1 < c * Mg ^ 2)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) :
    let q := β * (2 - β) / (c * Mg ^ 2)
    let bNs := ((1 - q) ^ N)⁻¹ - 1
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t →
      (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
          C₁ / (t : ℝ) + C₂ / (Real.sqrt bNs * (t : ℝ)) ∧
        (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
          C₂ / (Real.sqrt bNs * (t : ℝ)) := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  obtain ⟨hq_pos, hq_lt⟩ := seq_q_bounds hReg.c_pos hAssump.mg_pos hcMg hβ
  exact (weighted_avg_recurrence_from_two hAssump
    (fun k _ s ↦ hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
    (fun k _ ↦ (hTraj.x_meas k).mono (ℱ.le k)) (seq_bNs_pos hN hq_pos hq_lt)
    (seq_k1_bound hAssump hReg hTraj (by rw [hα 1]; push_cast; ring) hcMg hβ hxStar)
    (seq_k2_step hAssump hReg hN hTraj hα hcMg hβ hxStar)).2.2.2

end SequentialRates

end Papers.arxiv_1903_02117
