module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_1910_06453.Discretization
public import Papers.arxiv_1910_06453.OptimizationCore
public import Papers.arxiv_1910_06453.OptimizationAttainment
public import Papers.arxiv_1910_06453.OptimizationPenalty

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Instantaneous Control, Weierstrass Attainment, and Exact $\ell_1$-Penalty Join
(`arXiv:1910.06453v2`)

This module re-exports the multi-step NLP definitions (`OptimizationCore`), Weierstrass
existence/attainment (`OptimizationAttainment`), and KKT / instantaneous-control / exact
$\ell_1$-penalty theory (`OptimizationPenalty`), and provides:

1. `discrCost_eq_totalObj`: exact quadrature agreement between `discrCost` and
   `HorizonNLP.totalObj`.
2. Weighted $\ell_1$-penalized Weierstrass attainment (`IsPenalizedStepOptimal`,
   `IsPenalizedInstControlRun`, `IsPenalizedHorizonOptimal`) for `stepWeightedL1Penalty` and
   `weightedL1SlackPenalty` under sublevel compactness, `CompactSpace`, proper pseudometric bounded
   sublevels, and `cocompact` coercivity.

## Source correspondence

- `optimization-techniques.tex`:
  - , ,
    , ,
     (lines 1–202).
- `numerical-results.tex` (lines 45–47): $\ell_1$ penalty norm.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1910_06453

/-- Exact agreement between `discrCost` and `HorizonNLP.totalObj` for any `HorizonNLP` whose single
step objective implements the trapezoidal power cost quadrature rule. -/
theorem discrCost_eq_totalObj {X ιCE ιCI ιDE ιDI : Type*}
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) (tEnd ωw ωg ωp : ℝ) (Pw Pg Pp : X → ℝ) (x : ℕ → X)
    (hStep : ∀ i ∈ Finset.Icc 1 P.nSteps, P.stepObj i (x i) (x (i - 1)) =
      (timeStep tEnd P.nSteps / 2) * (ωw * (Pw (x (i - 1)) + Pw (x i)) +
        ωg * (Pg (x (i - 1)) + Pg (x i)) + ωp * (Pp (x (i - 1)) + Pp (x i)))) :
    discrCost tEnd P.nSteps ωw ωg ωp (fun i ↦ Pw (x i)) (fun i ↦ Pg (x i)) (fun i ↦ Pp (x i)) =
      P.totalObj x := by
  rw [discrCost_def, HorizonNLP.totalObj_def, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, ?_, ?_⟩) (fun j hj ↦ ?_)
  · have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_Icc.mp hi; exact Finset.mem_range.mpr (by omega)
  · have := Finset.mem_Icc.mp hi; omega
  · have hj' : j + 1 ∈ Finset.Icc 1 P.nSteps := by
      have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa using (hStep (j + 1) hj').symm

namespace HorizonNLP

section WeightedL1Attainment
variable {X ιCE ιCI ιDE ιDI : Type*} (P : HorizonNLP X ιCE ιCI ιDE ιDI)
variable [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]

private lemma continuousOn_trajSum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ContinuousOn.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_trajStepFun [TopologicalSpace X] (N : ℕ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) {x0 : X} {K : Set X} {g : X → X → ℝ}
    (hg : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (K ×ˢ (if i = 1 then {x0} else K))) :
    ContinuousOn (fun z : Fin (N + 1) → X ↦ g (z (finIdx N i)) (z (finIdx N (i - 1))))
      (trajPi N x0 K) := by
  have hi' := Finset.mem_Icc.mp hi
  have hPair : ContinuousOn (fun z : Fin (N + 1) → X ↦
      (z (finIdx N i), z (finIdx N (i - 1)))) (trajPi N x0 K) :=
    (Continuous.prodMk (continuous_apply _) (continuous_apply _)).continuousOn
  refine hg.comp' hPair fun z hz ↦ ?_
  rw [mem_trajPi_iff] at hz
  refine ⟨?_, ?_⟩
  · have hzi := hz (finIdx N i)
    rw [finIdx_val, Nat.min_eq_left hi'.2] at hzi
    split_ifs at hzi with h0
    · exact absurd h0 (Nat.ne_of_gt hi'.1)
    · exact hzi
  · have hzp := hz (finIdx N (i - 1))
    by_cases h1 : i = 1
    · subst h1
      rw [finIdx_val, Nat.sub_self, Nat.zero_min] at hzp
      simpa using hzp
    · rw [finIdx_val, Nat.min_eq_left (show i - 1 ≤ N by omega)] at hzp
      split_ifs at hzp with h0
      · exact absurd h0 (by omega)
      · split_ifs; exact hzp

private lemma exists_isCompact_sublevel_cocompact {α : Type*} [TopologicalSpace α]
    {φ : α → ℝ} (hCoerc : Filter.Tendsto φ (Filter.cocompact α) Filter.atTop) (c : ℝ) :
    ∃ K : Set α, IsCompact K ∧ ∀ y, φ y ≤ c → y ∈ K :=
  let ⟨K, hK, hSub⟩ := Filter.mem_cocompact.mp (hCoerc.eventually (Filter.eventually_gt_atTop c))
  ⟨K, hK, fun _ hle ↦ by_contra fun hyK ↦ not_lt_of_ge hle (hSub hyK)⟩

/-- **Weighted $\ell_1$-penalized single-step attainment (sublevel compactness)**. -/
theorem exists_isPenalizedStepOptimal_weightedL1_of_isCompact_sublevel [TopologicalSpace X]
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsNonneg) {i : ℕ} {xPrev xRef : X} {K : Set X}
    (hK : IsCompact K)
    (hSub : ∀ y, P.stepObj i y xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev y) ≤
      P.stepObj i xRef xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev xRef) → y ∈ K)
    (hObj : ContinuousOn (fun y ↦ P.stepObj i y xPrev) K)
    (hCE : ∀ k, ContinuousOn (fun y ↦ P.coupEq i y xPrev k) K)
    (hCI : ∀ k, ContinuousOn (fun y ↦ P.coupIneq i y xPrev k) K)
    (hDE : ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s :=
  P.exists_isPenalizedStepOptimal_of_isCompact_sublevel
    (fun _ hs ↦ stepWeightedL1Penalty_mono_slacks hW hs) hK hSub
    (hObj.add (P.continuousOn_stepWeightedL1Penalty_minimalStepSlacks W i xPrev hCE hCI hDE hDI))

/-- **Weighted $\ell_1$-penalized single-step attainment (`CompactSpace`)**. -/
theorem exists_isPenalizedStepOptimal_weightedL1_of_compactSpace
    [TopologicalSpace X] [CompactSpace X]
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsNonneg) (i : ℕ) (xPrev : X)
    (hObj : Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s :=
  P.exists_isPenalizedStepOptimal_weightedL1_of_isCompact_sublevel hW (xRef := xPrev) isCompact_univ
    (fun _ _ ↦ Set.mem_univ _) hObj.continuousOn (fun k ↦ (hCE k).continuousOn)
    (fun k ↦ (hCI k).continuousOn) (fun k ↦ (hDE k).continuousOn) (fun k ↦ (hDI k).continuousOn)

/-- **Weighted $\ell_1$-penalized single-step attainment
(bounded sublevel in a proper pseudometric space)**. -/
theorem exists_isPenalizedStepOptimal_weightedL1_of_isBounded_sublevel
    [PseudoMetricSpace X] [ProperSpace X]
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsNonneg) (i : ℕ) (xPrev : X)
    (hB : Bornology.IsBounded
      {y | P.stepObj i y xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev y) ≤
        P.stepObj i xPrev xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev xPrev)})
    (hObj : Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s :=
  P.exists_isPenalizedStepOptimal_of_isBounded_sublevel
    (fun _ hs ↦ stepWeightedL1Penalty_mono_slacks hW hs) i xPrev hB
    (hObj.add (continuousOn_univ.mp
      (P.continuousOn_stepWeightedL1Penalty_minimalStepSlacks W i xPrev
        (fun k ↦ (hCE k).continuousOn) (fun k ↦ (hCI k).continuousOn)
        (fun k ↦ (hDE k).continuousOn) (fun k ↦ (hDI k).continuousOn))))

/-- **Weighted $\ell_1$-penalized single-step attainment (`cocompact` coercivity)**. -/
theorem exists_isPenalizedStepOptimal_weightedL1_of_tendsto_cocompact [TopologicalSpace X]
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsNonneg) (i : ℕ) (xPrev : X)
    (hCoerc : Filter.Tendsto
      (fun y ↦ P.stepObj i y xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev y))
      (Filter.cocompact X) Filter.atTop)
    (hObj : Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s :=
  P.exists_isPenalizedStepOptimal_of_tendsto_cocompact
    (fun _ hs ↦ stepWeightedL1Penalty_mono_slacks hW hs) i xPrev hCoerc
    (hObj.add (continuousOn_univ.mp
      (P.continuousOn_stepWeightedL1Penalty_minimalStepSlacks W i xPrev
        (fun k ↦ (hCE k).continuousOn) (fun k ↦ (hCI k).continuousOn)
        (fun k ↦ (hDE k).continuousOn) (fun k ↦ (hDI k).continuousOn))))

/-- **Existence of a weighted $\ell_1$-penalized instantaneous-control run (`CompactSpace`)**. -/
theorem exists_isPenalizedInstControlRun_weightedL1_of_compactSpace
    [TopologicalSpace X] [CompactSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X) (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    P.exists_isPenalizedStepOptimal_weightedL1_of_compactSpace (hW i hi) i xPrev
      (hObj i hi xPrev) (hCE i hi xPrev) (hCI i hi xPrev) (hDE i hi) (hDI i hi)

/-- **Existence of a weighted $\ell_1$-penalized instantaneous-control run
(sublevel compactness)**. -/
theorem exists_isPenalizedInstControlRun_weightedL1_of_isCompact_sublevel [TopologicalSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X)
    (hSub : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∃ K : Set X, IsCompact K ∧
      (∀ y, P.stepObj i y xPrev + stepWeightedL1Penalty (W i) (P.minimalStepSlacks i xPrev y) ≤
        P.stepObj i xPrev xPrev +
          stepWeightedL1Penalty (W i) (P.minimalStepSlacks i xPrev xPrev) → y ∈ K) ∧
      ContinuousOn (fun y ↦ P.stepObj i y xPrev) K ∧
      (∀ k, ContinuousOn (fun y ↦ P.coupEq i y xPrev k) K) ∧
      (∀ k, ContinuousOn (fun y ↦ P.coupIneq i y xPrev k) K) ∧
      (∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K) ∧
      (∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K)) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    let ⟨_, hK, hS, hObj, hCE, hCI, hDE, hDI⟩ := hSub i hi xPrev
    P.exists_isPenalizedStepOptimal_weightedL1_of_isCompact_sublevel (hW i hi) hK hS
      hObj hCE hCI hDE hDI

/-- **Existence of a weighted $\ell_1$-penalized instantaneous-control run
(bounded sublevel in a proper pseudometric space)**. -/
theorem exists_isPenalizedInstControlRun_weightedL1_of_isBounded_sublevel
    [PseudoMetricSpace X] [ProperSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X)
    (hB : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Bornology.IsBounded
      {y | P.stepObj i y xPrev + stepWeightedL1Penalty (W i) (P.minimalStepSlacks i xPrev y) ≤
        P.stepObj i xPrev xPrev +
          stepWeightedL1Penalty (W i) (P.minimalStepSlacks i xPrev xPrev)})
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    P.exists_isPenalizedStepOptimal_weightedL1_of_isBounded_sublevel (hW i hi) i xPrev
      (hB i hi xPrev) (hObj i hi xPrev) (hCE i hi xPrev) (hCI i hi xPrev) (hDE i hi) (hDI i hi)

/-- **Existence of a weighted $\ell_1$-penalized instantaneous-control run (`cocompact`)**. -/
theorem exists_isPenalizedInstControlRun_weightedL1_of_tendsto_cocompact [TopologicalSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X) (hCoerc : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Filter.Tendsto
      (fun y ↦ P.stepObj i y xPrev + stepWeightedL1Penalty (W i) (P.minimalStepSlacks i xPrev y))
      (Filter.cocompact X) Filter.atTop)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    P.exists_isPenalizedStepOptimal_weightedL1_of_tendsto_cocompact (hW i hi) i xPrev
      (hCoerc i hi xPrev) (hObj i hi xPrev) (hCE i hi xPrev) (hCI i hi xPrev)
      (hDE i hi) (hDI i hi)

/-- **Weighted $\ell_1$-penalized full-horizon attainment (sublevel compactness)**. -/
theorem exists_isPenalizedHorizonOptimal_weightedL1_of_isCompact_sublevel [TopologicalSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    {x0 : X} {xRef : ℕ → X} {K : Set X} (hxRef0 : xRef 0 = x0) (hK : IsCompact K)
    (hSub : ∀ y : ℕ → X, y 0 = x0 →
      P.penalizedObj (weightedL1SlackPenalty P.nSteps W) y
          (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) ≤
        P.penalizedObj (weightedL1SlackPenalty P.nSteps W) xRef
          (fun i ↦ P.minimalStepSlacks i (xRef (i - 1)) (xRef i)) →
      ∀ i ∈ Finset.Icc 1 P.nSteps, y i ∈ K)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps,
      ContinuousOn (fun p : X × X ↦ P.stepObj i p.1 p.2) (K ×ˢ (if i = 1 then {x0} else K)))
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k,
      ContinuousOn (fun p : X × X ↦ P.coupEq i p.1 p.2 k) (K ×ˢ (if i = 1 then {x0} else K)))
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k,
      ContinuousOn (fun p : X × X ↦ P.coupIneq i p.1 p.2 k) (K ×ˢ (if i = 1 then {x0} else K)))
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar := by
  have hContObj : ContinuousOn (fun z : Fin (P.nSteps + 1) → X ↦
      P.totalObj (extendTraj P.nSteps z)) (trajPi P.nSteps x0 K) := by
    have heq : (fun z : Fin (P.nSteps + 1) → X ↦ P.totalObj (extendTraj P.nSteps z)) =
        fun z ↦ ∑ i ∈ Finset.Icc 1 P.nSteps,
          P.stepObj i (z (finIdx P.nSteps i)) (z (finIdx P.nSteps (i - 1))) := by
      ext z; simp only [totalObj_def, extendTraj_def]
    rw [heq]
    exact continuousOn_trajSum (Finset.Icc 1 P.nSteps) fun i hi ↦
      continuousOn_trajStepFun P.nSteps hi (g := fun a b ↦ P.stepObj i a b) (hObj i hi)
  have hContPen : ContinuousOn (fun z : Fin (P.nSteps + 1) → X ↦
      weightedL1SlackPenalty P.nSteps W (fun i ↦ P.minimalStepSlacks i
        (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i))) (trajPi P.nSteps x0 K) := by
    have heq : (fun z : Fin (P.nSteps + 1) → X ↦
        weightedL1SlackPenalty P.nSteps W (fun i ↦ P.minimalStepSlacks i
          (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i))) =
        fun z ↦ ∑ i ∈ Finset.Icc 1 P.nSteps, stepWeightedL1Penalty (W i)
          (P.minimalStepSlacks i (z (finIdx P.nSteps (i - 1))) (z (finIdx P.nSteps i))) := by
      ext z; simp only [weightedL1SlackPenalty_def, extendTraj_def]
    rw [heq]
    exact continuousOn_trajSum (Finset.Icc 1 P.nSteps) fun i hi ↦
      continuousOn_trajStepFun P.nSteps hi
        (g := fun a b ↦ stepWeightedL1Penalty (W i) (P.minimalStepSlacks i b a))
        (P.continuousOn_stepWeightedL1Penalty_minimalStepSlacks_prod (W i) i (hCE i hi) (hCI i hi)
          (fun k ↦ (hDE i hi k).comp continuousOn_fst fun _ hp ↦ hp.1)
          (fun k ↦ (hDI i hi k).comp continuousOn_fst fun _ hp ↦ hp.1))
  have hContAll : ContinuousOn (fun z : Fin (P.nSteps + 1) → X ↦
      P.penalizedObj (weightedL1SlackPenalty P.nSteps W) (extendTraj P.nSteps z)
        (fun i ↦ P.minimalStepSlacks i (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i)))
      (trajPi P.nSteps x0 K) := by
    have heq : (fun z : Fin (P.nSteps + 1) → X ↦
        P.penalizedObj (weightedL1SlackPenalty P.nSteps W) (extendTraj P.nSteps z)
          (fun i ↦ P.minimalStepSlacks i (extendTraj P.nSteps z (i - 1))
            (extendTraj P.nSteps z i))) =
        fun z ↦ P.totalObj (extendTraj P.nSteps z) +
          weightedL1SlackPenalty P.nSteps W (fun i ↦ P.minimalStepSlacks i
            (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i)) := by
      ext z; exact P.penalizedObj_def _ _ _
    rw [heq]; exact hContObj.add hContPen
  exact P.exists_isPenalizedHorizonOptimal_of_isCompact_sublevel
    (fun _ _ h ↦ by
      rw [weightedL1SlackPenalty_def, weightedL1SlackPenalty_def]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi])
    (fun _ _ _ hs ↦ by
      rw [weightedL1SlackPenalty_def, weightedL1SlackPenalty_def]
      exact Finset.sum_le_sum fun i hi ↦ stepWeightedL1Penalty_mono_slacks (hW i hi) (hs i hi))
    hxRef0 hK hSub hContAll

/-- **Weighted $\ell_1$-penalized full-horizon attainment (`CompactSpace`)**. -/
theorem exists_isPenalizedHorizonOptimal_weightedL1_of_compactSpace
    [TopologicalSpace X] [CompactSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X) (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, Continuous fun p : X × X ↦ P.stepObj i p.1 p.2)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupEq i p.1 p.2 k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupIneq i p.1 p.2 k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar :=
  P.exists_isPenalizedHorizonOptimal_weightedL1_of_isCompact_sublevel hW (xRef := fun _ ↦ x0)
    (hxRef0 := rfl) isCompact_univ (fun _ _ _ _ _ ↦ Set.mem_univ _)
    (fun i hi ↦ (hObj i hi).continuousOn) (fun i hi k ↦ (hCE i hi k).continuousOn)
    (fun i hi k ↦ (hCI i hi k).continuousOn) (fun i hi k ↦ (hDE i hi k).continuousOn)
    (fun i hi k ↦ (hDI i hi k).continuousOn)

/-- **Weighted $\ell_1$-penalized full-horizon attainment
(bounded sublevel in a proper pseudometric space)**. -/
theorem exists_isPenalizedHorizonOptimal_weightedL1_of_isBounded_sublevel
    [PseudoMetricSpace X] [ProperSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X)
    (hB : Bornology.IsBounded {x : X | ∃ y : ℕ → X, y 0 = x0 ∧
      P.penalizedObj (weightedL1SlackPenalty P.nSteps W) y
          (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) ≤
        P.penalizedObj (weightedL1SlackPenalty P.nSteps W) (fun _ ↦ x0)
          (fun i ↦ P.minimalStepSlacks i ((fun _ : ℕ ↦ x0) (i - 1)) x0) ∧
      ∃ i ∈ Finset.Icc 1 P.nSteps, y i = x})
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, Continuous fun p : X × X ↦ P.stepObj i p.1 p.2)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupEq i p.1 p.2 k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupIneq i p.1 p.2 k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar :=
  let ⟨r, hr⟩ := hB.subset_closedBall x0
  P.exists_isPenalizedHorizonOptimal_weightedL1_of_isCompact_sublevel hW (xRef := fun _ ↦ x0)
    (hxRef0 := rfl) (isCompact_closedBall x0 r) (fun y hy0 hle i hi ↦ hr ⟨y, hy0, hle, i, hi, rfl⟩)
    (fun i hi ↦ (hObj i hi).continuousOn) (fun i hi k ↦ (hCE i hi k).continuousOn)
    (fun i hi k ↦ (hCI i hi k).continuousOn) (fun i hi k ↦ (hDE i hi k).continuousOn)
    (fun i hi k ↦ (hDI i hi k).continuousOn)

/-- **Weighted $\ell_1$-penalized full-horizon attainment (`cocompact` trajectory coercivity)**. -/
theorem exists_isPenalizedHorizonOptimal_weightedL1_of_tendsto_cocompact [TopologicalSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg)
    (x0 : X) (hCoerc : Filter.Tendsto (fun z : Fin (P.nSteps + 1) → X ↦
      P.penalizedObj (weightedL1SlackPenalty P.nSteps W) (extendTraj P.nSteps z)
        (fun i ↦ P.minimalStepSlacks i (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i)))
      (Filter.cocompact (Fin (P.nSteps + 1) → X)) Filter.atTop)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, Continuous fun p : X × X ↦ P.stepObj i p.1 p.2)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupEq i p.1 p.2 k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupIneq i p.1 p.2 k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar := by
  let xRef : ℕ → X := fun _ ↦ x0
  obtain ⟨Kz, hKz, hSubz⟩ := exists_isCompact_sublevel_cocompact hCoerc
    (P.penalizedObj (weightedL1SlackPenalty P.nSteps W) xRef
      (fun i ↦ P.minimalStepSlacks i (xRef (i - 1)) (xRef i)))
  refine P.exists_isPenalizedHorizonOptimal_weightedL1_of_isCompact_sublevel hW (xRef := xRef)
    (hxRef0 := rfl) (isCompact_iUnion fun j ↦ hKz.image (continuous_apply j))
    (fun y _ hle i hi ↦ ?_) (fun i hi ↦ (hObj i hi).continuousOn)
    (fun i hi k ↦ (hCE i hi k).continuousOn) (fun i hi k ↦ (hCI i hi k).continuousOn)
    (fun i hi k ↦ (hDE i hi k).continuousOn) (fun i hi k ↦ (hDI i hi k).continuousOn)
  have hzyK : restrictTraj P.nSteps y ∈ Kz := hSubz (restrictTraj P.nSteps y) (by
    rw [penalizedObj_def, totalObj_def, weightedL1SlackPenalty_def]
    rw [penalizedObj_def, totalObj_def, weightedL1SlackPenalty_def] at hle
    have h1 : (∑ m ∈ Finset.Icc 1 P.nSteps,
        P.stepObj m (extendTraj P.nSteps (restrictTraj P.nSteps y) m)
          (extendTraj P.nSteps (restrictTraj P.nSteps y) (m - 1))) =
        ∑ m ∈ Finset.Icc 1 P.nSteps, P.stepObj m (y m) (y (m - 1)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp hm
        rw [extendTraj_restrictTraj_eq hm'.2 y, extendTraj_restrictTraj_eq (by omega) y]
    have h2 : (∑ m ∈ Finset.Icc 1 P.nSteps, stepWeightedL1Penalty (W m)
        (P.minimalStepSlacks m (extendTraj P.nSteps (restrictTraj P.nSteps y) (m - 1))
          (extendTraj P.nSteps (restrictTraj P.nSteps y) m))) =
        ∑ m ∈ Finset.Icc 1 P.nSteps, stepWeightedL1Penalty (W m)
          (P.minimalStepSlacks m (y (m - 1)) (y m)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp hm
        rw [extendTraj_restrictTraj_eq hm'.2 y, extendTraj_restrictTraj_eq (by omega) y]
    rw [h1, h2]
    exact hle)
  exact Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩,
    ⟨restrictTraj P.nSteps y, hzyK, restrictTraj_apply _ _ _⟩⟩

end WeightedL1Attainment

end HorizonNLP

end Papers.arxiv_1910_06453
