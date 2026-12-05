module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_1910_06453.OptimizationCore
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Weierstrass Attainment for Multi-Step NLP and Slack-Relaxed Formulations (`arXiv:1910.06453v2`)

Section 5 (`optimization-techniques.tex`, lines 50–202) of Krug, Mehrmann, and Schmidt
(`arXiv:1910.06453v2`): Weierstrass attainment and minimal-slack $\ell_1$ penalty continuity
(all in `HorizonNLP`):

1. **Trajectory helpers**: `finIdx`, `extendTraj`, `restrictTraj`, and `trajPi`.
2. **Unpenalized & penalized attainment**: `IsStepOptimal`, `IsInstControlRun`, `IsHorizonOptimal`,
   `IsPenalizedStepOptimal`, `IsPenalizedInstControlRun`, and `IsPenalizedHorizonOptimal`.
3. **Minimal-slack $\ell_1$ continuity**: `continuousOn_stepWeightedL1Penalty_minimalStepSlacks`
   and `continuousOn_stepWeightedL1Penalty_minimalStepSlacks_prod`.

## Source correspondence (`optimization-techniques.tex`)

-  (53–66): `exists_isHorizonOptimal_of_tendsto_cocompact`,
  `exists_isHorizonOptimal_of_{isCompact_sublevel, isCompact, compactSpace, isBounded_sublevel}`.
-  (lines 80–93):
  `exists_isStepOptimal_of_{isCompact_sublevel, isCompact, compactSpace, isBounded_sublevel}`,
  `exists_isStepOptimal_of_tendsto_cocompact`.
-  (98–114): `exists_isInstControlRun_of_tendsto_cocompact`,
  `exists_isInstControlRun_of_{forall_step, isCompact, compactSpace, isBounded_sublevel}`.
-  (lines 141–202):
  `exists_isPenalizedStepOptimal_of_{isCompact_sublevel, compactSpace, isBounded_sublevel}`,
  `_of_tendsto_cocompact`; `exists_isPenalizedInstControlRun_of_{forall_step, compactSpace}`,
  `_of_{isCompact_sublevel, isBounded_sublevel, tendsto_cocompact}`;
  `exists_isPenalizedHorizonOptimal_of_{isCompact_sublevel, compactSpace, isBounded_sublevel}`,
  `_of_tendsto_cocompact`; `continuousOn_stepWeightedL1Penalty_minimalStepSlacks{_prod, ""}`.

## Formalization Notes: None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1910_06453

namespace HorizonNLP

section TrajectoryHelpers
variable {X : Type*}

/-- Clamped index map from `ℕ` to `Fin (N + 1)` mapping `i` to `min i N`. -/
def finIdx (N i : ℕ) : Fin (N + 1) := ⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩

/-- Extension of a finite trajectory `z : Fin (N + 1) → X` to `ℕ → X` by clamping past `N`. -/
def extendTraj (N : ℕ) (z : Fin (N + 1) → X) : ℕ → X := fun i ↦ z (finIdx N i)

/-- Restriction of a sequence `y : ℕ → X` to `Fin (N + 1) → X`. -/
def restrictTraj (N : ℕ) (y : ℕ → X) : Fin (N + 1) → X := fun j ↦ y j.1

/-- Product box of trajectories in `Fin (N + 1) → X` starting at `x0` with states in `K`. -/
def trajPi (N : ℕ) (x0 : X) (K : Set X) : Set (Fin (N + 1) → X) :=
  Set.pi Set.univ fun j : Fin (N + 1) ↦ if j.1 = 0 then {x0} else K

@[simp] lemma finIdx_val (N i : ℕ) : (finIdx N i).1 = min i N := by rfl

lemma extendTraj_def (N : ℕ) (z : Fin (N + 1) → X) (i : ℕ) :
    extendTraj N z i = z (finIdx N i) := by rfl

lemma restrictTraj_apply (N : ℕ) (y : ℕ → X) (j : Fin (N + 1)) :
    restrictTraj N y j = y j.1 := by rfl

@[simp] lemma mem_trajPi_iff {N : ℕ} {x0 : X} {K : Set X} {z : Fin (N + 1) → X} :
    z ∈ trajPi N x0 K ↔ ∀ j : Fin (N + 1), z j ∈ if j.1 = 0 then {x0} else K := by
  exact Set.mem_univ_pi

@[simp] lemma extendTraj_eq_of_le {N i : ℕ} (hi : i ≤ N) (z : Fin (N + 1) → X) :
    extendTraj N z i = z ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [extendTraj, finIdx, hi]

lemma extendTraj_restrictTraj_eq {N i : ℕ} (hi : i ≤ N) (y : ℕ → X) :
    extendTraj N (restrictTraj N y) i = y i := extendTraj_eq_of_le hi (restrictTraj N y)

end TrajectoryHelpers

section PrivateHelpers

private lemma isCompact_trajPi {X : Type*} [TopologicalSpace X] (N : ℕ) (x0 : X) {K : Set X}
    (hK : IsCompact K) : IsCompact (trajPi N x0 K) :=
  isCompact_univ_pi fun j ↦ by by_cases h : j.1 = 0 <;> simp [h, hK]

private lemma exists_isCompact_sublevel_of_tendsto_cocompact {α : Type*} [TopologicalSpace α]
    {φ : α → ℝ} (hCoerc : Filter.Tendsto φ (Filter.cocompact α) Filter.atTop) (c : ℝ) :
    ∃ K : Set α, IsCompact K ∧ ∀ y, φ y ≤ c → y ∈ K :=
  let ⟨K, hK, hSub⟩ := Filter.mem_cocompact.mp (hCoerc.eventually (Filter.eventually_gt_atTop c))
  ⟨K, hK, fun _ hle ↦ by_contra fun hyK ↦ not_lt_of_ge hle (hSub hyK)⟩

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact ContinuousOn.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_wSum {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (w : ι → ℝ) {g : ι → α → ℝ} {S : Set α} (hg : ∀ k, ContinuousOn (g k) S) :
    ContinuousOn (fun x ↦ ∑ k, w k * g k x) S :=
  continuousOn_sum Finset.univ fun k _ ↦ ContinuousOn.mul (continuousOn_const (c := w k)) (hg k)

private lemma continuousOn_trajStep {X : Type*} [TopologicalSpace X] (N : ℕ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) {x0 : X} {K : Set X} {g : X → X → ℝ}
    (hg : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (K ×ˢ (if i = 1 then {x0} else K))) :
    ContinuousOn (fun z : Fin (N + 1) → X ↦ g (z (finIdx N i)) (z (finIdx N (i - 1))))
      (trajPi N x0 K) := by
  have hi' := Finset.mem_Icc.mp hi
  have hPair : ContinuousOn (fun z : Fin (N + 1) → X ↦
      (z (finIdx N i), z (finIdx N (i - 1)))) (trajPi N x0 K) :=
    (Continuous.prodMk (continuous_apply _) (continuous_apply _)).continuousOn
  refine hg.comp' hPair fun z hz ↦ ⟨?_, ?_⟩
  · simpa [trajPi, finIdx, Nat.min_eq_left hi'.2, Nat.ne_of_gt hi'.1] using
      hz (finIdx N i) trivial
  · by_cases h1 : i = 1
    · subst h1; simpa [trajPi, finIdx] using hz (finIdx N 0) trivial
    · simpa [trajPi, finIdx, Nat.min_eq_left (show i - 1 ≤ N by omega), h1,
        show i - 1 ≠ 0 by omega] using hz (finIdx N (i - 1)) trivial

private lemma continuous_trajStep {X : Type*} [TopologicalSpace X] (N : ℕ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) {x0 : X} {K : Set X} (g : X → X → ℝ)
    (hg : ContinuousOn (fun p : X × X ↦ g p.1 p.2) (K ×ˢ (if i = 1 then {x0} else K))) :
    Continuous fun w : trajPi N x0 K ↦ g (w.1 (finIdx N i)) (w.1 (finIdx N (i - 1))) :=
  have h : ContinuousOn (fun z ↦ g (z (finIdx N i)) (z (finIdx N (i - 1)))) (trajPi N x0 K) :=
    continuousOn_trajStep N hi hg
  h.domRestrict

private lemma continuousOn_trajStage {X : Type*} [TopologicalSpace X] (N : ℕ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) {x0 : X} {K : Set X} {g : X → ℝ} (hg : ContinuousOn g K) :
    ContinuousOn (fun z : Fin (N + 1) → X ↦ g (z (finIdx N i))) (trajPi N x0 K) :=
  hg.comp (continuous_apply _).continuousOn fun _ hz ↦ by
    simpa [trajPi, finIdx, Nat.min_eq_left (Finset.mem_Icc.mp hi).2,
      Nat.ne_of_gt (Finset.mem_Icc.mp hi).1] using hz (finIdx N i) trivial

private lemma exists_isMinOn_of_isCompact_sublevel {α : Type*} [TopologicalSpace α]
    {F K : Set α} {f : α → ℝ} {x₀ : α} (hx₀ : x₀ ∈ F) (hK : IsCompact K)
    (hSub : ∀ y ∈ F, f y ≤ f x₀ → y ∈ K) (hF : IsClosed {z : K | z.1 ∈ F})
    (hf : ContinuousOn f K) : ∃ xStar ∈ F, ∀ y ∈ F, f xStar ≤ f y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set K := {z : K | z.1 ∈ F} ∩ ((fun z : K ↦ f z.1) ⁻¹' Set.Iic (f x₀))
  obtain ⟨zStar, hzS, hzMin⟩ := (hF.inter (isClosed_Iic.preimage hf.domRestrict)).isCompact
    |>.exists_isMinOn ⟨(⟨x₀, hSub x₀ hx₀ le_rfl⟩ : K), hx₀, le_rfl⟩ hf.domRestrict.continuousOn
  exact ⟨zStar.1, hzS.1, fun y hy ↦ (le_total (f y) (f x₀)).elim
    (fun hle ↦ hzMin (show (⟨y, hSub y hy hle⟩ : K) ∈ S from ⟨hy, hle⟩))
    (fun hge ↦ hzS.2.trans hge)⟩

end PrivateHelpers

section Attainment
variable {X ιCE ιCI ιDE ιDI : Type*} (P : HorizonNLP X ιCE ιCI ιDE ιDI)

private lemma totalObj_extend_restrict (y : ℕ → X) :
    P.totalObj (extendTraj P.nSteps (restrictTraj P.nSteps y)) = P.totalObj y := by
  rw [totalObj_def, totalObj_def]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [extendTraj_restrictTraj_eq (Finset.mem_Icc.mp hi).2,
      extendTraj_restrictTraj_eq ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)]

private lemma isHorizonFeasible_extend_restrict {x0 : X} {y : ℕ → X} :
    P.IsHorizonFeasible x0 (extendTraj P.nSteps (restrictTraj P.nSteps y)) ↔
      P.IsHorizonFeasible x0 y := by
  simp only [isHorizonFeasible_iff, extendTraj_restrictTraj_eq (Nat.zero_le _)]
  exact and_congr_right' (forall₂_congr fun i hi ↦ by
    rw [extendTraj_restrictTraj_eq (Finset.mem_Icc.mp hi).2,
      extendTraj_restrictTraj_eq ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)])

private lemma penalizedObj_extend_restrict {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ}
    (hDep : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i = s₂ i) → penalty s₁ = penalty s₂)
    (y : ℕ → X) :
    P.penalizedObj penalty (extendTraj P.nSteps (restrictTraj P.nSteps y))
        (fun i ↦ P.minimalStepSlacks i (extendTraj P.nSteps (restrictTraj P.nSteps y) (i - 1))
          (extendTraj P.nSteps (restrictTraj P.nSteps y) i)) =
      P.penalizedObj penalty y (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) := by
  rw [penalizedObj_def, penalizedObj_def, P.totalObj_extend_restrict, hDep _ _ fun i hi ↦ by
    rw [extendTraj_restrictTraj_eq (Finset.mem_Icc.mp hi).2,
      extendTraj_restrictTraj_eq ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)]]

private lemma isHorizonFeasible_extendTraj_iff {x0 : X} (z : Fin (P.nSteps + 1) → X) :
    P.IsHorizonFeasible x0 (extendTraj P.nSteps z) ↔
      z ⟨0, Nat.zero_lt_succ _⟩ = x0 ∧ ∀ i ∈ Finset.Icc 1 P.nSteps,
        P.IsStepFeasible i (z (finIdx P.nSteps (i - 1))) (z (finIdx P.nSteps i)) := by
  simp only [isHorizonFeasible_iff, extendTraj_eq_of_le (Nat.zero_le _)]; rfl

private lemma isClosed_isStepFeasible {S : Type*} [TopologicalSpace S] (i : ℕ)
    {gPrev gCurr : S → X}
    (hcCE : ∀ k, Continuous fun z ↦ P.coupEq i (gCurr z) (gPrev z) k)
    (hcCI : ∀ k, Continuous fun z ↦ P.coupIneq i (gCurr z) (gPrev z) k)
    (hcDE : ∀ k, Continuous fun z ↦ P.stageEq i (gCurr z) k)
    (hcDI : ∀ k, Continuous fun z ↦ P.stageIneq i (gCurr z) k) :
    IsClosed {z : S | P.IsStepFeasible i (gPrev z) (gCurr z)} := by
  rw [show {z : S | P.IsStepFeasible i (gPrev z) (gCurr z)} =
      (⋂ k, (fun z ↦ P.coupEq i (gCurr z) (gPrev z) k) ⁻¹' {(0 : ℝ)}) ∩
      (⋂ k, (fun z ↦ P.coupIneq i (gCurr z) (gPrev z) k) ⁻¹' Set.Ici (0 : ℝ)) ∩
      (⋂ k, (fun z ↦ P.stageEq i (gCurr z) k) ⁻¹' {(0 : ℝ)}) ∩
      (⋂ k, (fun z ↦ P.stageIneq i (gCurr z) k) ⁻¹' Set.Ici (0 : ℝ)) from by
    ext z; simp only [HorizonNLP.isStepFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_ofPred_eq, and_assoc]]
  exact (((isClosed_iInter fun k ↦ (isClosed_singleton (x := (0 : ℝ))).preimage (hcCE k)).inter
    (isClosed_iInter fun k ↦ (isClosed_Ici (a := (0 : ℝ))).preimage (hcCI k))).inter
    (isClosed_iInter fun k ↦ (isClosed_singleton (x := (0 : ℝ))).preimage (hcDE k))).inter
    (isClosed_iInter fun k ↦ (isClosed_Ici (a := (0 : ℝ))).preimage (hcDI k))

/-! ### 1. Unpenalized Single-Step, Instantaneous-Control, and Horizon Attainment -/

/-- **Weierstrass single-step attainment (sublevel compactness)**. -/
theorem exists_isStepOptimal_of_isCompact_sublevel [TopologicalSpace X]
    {i : ℕ} {xPrev xFeas : X} {K : Set X} (hK : IsCompact K)
    (hFeas : P.IsStepFeasible i xPrev xFeas)
    (hSub : ∀ y, P.IsStepFeasible i xPrev y → P.stepObj i y xPrev ≤ P.stepObj i xFeas xPrev → y ∈ K)
    (hObj : ContinuousOn (fun y ↦ P.stepObj i y xPrev) K)
    (hCE : ∀ k, ContinuousOn (fun y ↦ P.coupEq i y xPrev k) K)
    (hCI : ∀ k, ContinuousOn (fun y ↦ P.coupIneq i y xPrev k) K)
    (hDE : ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ xCurr : X, P.IsStepOptimal i xPrev xCurr := by
  obtain ⟨xCurr, hxFeas, hxMin⟩ := exists_isMinOn_of_isCompact_sublevel
    (F := {y | P.IsStepFeasible i xPrev y}) hFeas hK hSub
    (P.isClosed_isStepFeasible i (fun k ↦ (hCE k).domRestrict) (fun k ↦ (hCI k).domRestrict)
      (fun k ↦ (hDE k).domRestrict) (fun k ↦ (hDI k).domRestrict)) hObj
  exact ⟨xCurr, (isStepOptimal_iff).mpr ⟨hxFeas, hxMin⟩⟩

/-- **Weierstrass single-step attainment (compact feasible domain)**. -/
theorem exists_isStepOptimal_of_isCompact [TopologicalSpace X]
    {i : ℕ} {xPrev xFeas : X} {K : Set X} (hK : IsCompact K)
    (hFeas : P.IsStepFeasible i xPrev xFeas) (hSub : ∀ y, P.IsStepFeasible i xPrev y → y ∈ K)
    (hObj : ContinuousOn (fun y ↦ P.stepObj i y xPrev) K)
    (hCE : ∀ k, ContinuousOn (fun y ↦ P.coupEq i y xPrev k) K)
    (hCI : ∀ k, ContinuousOn (fun y ↦ P.coupIneq i y xPrev k) K)
    (hDE : ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ xCurr : X, P.IsStepOptimal i xPrev xCurr :=
  P.exists_isStepOptimal_of_isCompact_sublevel hK hFeas (fun y hy _ ↦ hSub y hy)
    hObj hCE hCI hDE hDI

/-- **Weierstrass single-step attainment (`CompactSpace`)**. -/
theorem exists_isStepOptimal_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    {i : ℕ} {xPrev xFeas : X} (hFeas : P.IsStepFeasible i xPrev xFeas)
    (hObj : Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xCurr : X, P.IsStepOptimal i xPrev xCurr :=
  P.exists_isStepOptimal_of_isCompact isCompact_univ hFeas (fun _ _ ↦ Set.mem_univ _)
    hObj.continuousOn (fun k ↦ (hCE k).continuousOn) (fun k ↦ (hCI k).continuousOn)
    (fun k ↦ (hDE k).continuousOn) (fun k ↦ (hDI k).continuousOn)

/-- **Weierstrass single-step attainment (bounded sublevel in a proper pseudometric space)**. -/
theorem exists_isStepOptimal_of_isBounded_sublevel [PseudoMetricSpace X] [ProperSpace X]
    {i : ℕ} {xPrev xFeas : X} (hFeas : P.IsStepFeasible i xPrev xFeas)
    (hB : Bornology.IsBounded
      {y | P.IsStepFeasible i xPrev y ∧ P.stepObj i y xPrev ≤ P.stepObj i xFeas xPrev})
    (hObj : Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xCurr : X, P.IsStepOptimal i xPrev xCurr :=
  let ⟨r, hr⟩ := hB.subset_closedBall xFeas
  P.exists_isStepOptimal_of_isCompact_sublevel (isCompact_closedBall xFeas r) hFeas
    (fun _ hy hle ↦ hr ⟨hy, hle⟩) hObj.continuousOn (fun k ↦ (hCE k).continuousOn)
    (fun k ↦ (hCI k).continuousOn) (fun k ↦ (hDE k).continuousOn) (fun k ↦ (hDI k).continuousOn)

/-- **Weierstrass single-step attainment (`cocompact` coercivity)**. -/
theorem exists_isStepOptimal_of_tendsto_cocompact [TopologicalSpace X]
    {i : ℕ} {xPrev xFeas : X} (hFeas : P.IsStepFeasible i xPrev xFeas)
    (hCoerc : Filter.Tendsto (fun y ↦ P.stepObj i y xPrev) (Filter.cocompact X) Filter.atTop)
    (hObj : Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xCurr : X, P.IsStepOptimal i xPrev xCurr :=
  let ⟨_, hK, hSub⟩ :=
    exists_isCompact_sublevel_of_tendsto_cocompact hCoerc (P.stepObj i xFeas xPrev)
  P.exists_isStepOptimal_of_isCompact_sublevel hK hFeas (fun _ _ hle ↦ hSub _ hle)
    hObj.continuousOn (fun k ↦ (hCE k).continuousOn) (fun k ↦ (hCI k).continuousOn)
    (fun k ↦ (hDE k).continuousOn) (fun k ↦ (hDI k).continuousOn)

/-- **Existence of an instantaneous-control run from step-wise solvability**. -/
theorem exists_isInstControlRun_of_forall_step (x0 : X)
    (hStep : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∃ y, P.IsStepOptimal i xPrev y) :
    ∃ xHat : ℕ → X, P.IsInstControlRun x0 xHat := by
  classical
  let f : ℕ → X → X := fun i xPrev ↦
    if h : ∃ y, P.IsStepOptimal i xPrev y then Classical.choose h else xPrev
  refine ⟨runInstControl P.nSteps f x0, P.isInstControlRun_runInstControl f x0 fun i hi ↦ ?_⟩
  have hex := hStep i hi (runInstControl P.nSteps f x0 (i - 1))
  dsimp only [f]; split_ifs with h <;>
    first | exact Classical.choose_spec h | exact False.elim (h hex)

/-- **Existence of an instantaneous-control run on a forward-invariant compact set**. -/
theorem exists_isInstControlRun_of_isCompact [TopologicalSpace X] {x0 : X} {K : Set X}
    (hK : IsCompact K) (hx0 : x0 ∈ K)
    (hFeas : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev ∈ K, ∃ y, P.IsStepFeasible i xPrev y)
    (hInv : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev ∈ K, ∀ y, P.IsStepFeasible i xPrev y → y ∈ K)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev ∈ K, ContinuousOn (fun y ↦ P.stepObj i y xPrev) K)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev ∈ K, ∀ k,
      ContinuousOn (fun y ↦ P.coupEq i y xPrev k) K)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev ∈ K, ∀ k,
      ContinuousOn (fun y ↦ P.coupIneq i y xPrev k) K)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ xHat : ℕ → X, P.IsInstControlRun x0 xHat ∧ ∀ i ≤ P.nSteps, xHat i ∈ K := by
  classical
  let f : ℕ → X → X := fun i xPrev ↦
    if h : ∃ y, P.IsStepOptimal i xPrev y then Classical.choose h else xPrev
  let xHat := runInstControl P.nSteps f x0
  have hStepK : ∀ i ≤ P.nSteps, xHat i ∈ K ∧
      (1 ≤ i → P.IsStepOptimal i (xHat (i - 1)) (xHat i)) := by
    intro i; induction i with
    | zero => exact fun _ ↦ ⟨by dsimp only [xHat]; rw [runInstControl_zero]; exact hx0, by omega⟩
    | succ j ih =>
      intro hj; have hj1 : j + 1 ∈ Finset.Icc 1 P.nSteps := Finset.mem_Icc.mpr ⟨by omega, hj⟩
      have hjK := (ih (by omega)).1; obtain ⟨_, hyFeas⟩ := hFeas (j + 1) hj1 (xHat j) hjK
      have hex := P.exists_isStepOptimal_of_isCompact hK hyFeas (hInv (j + 1) hj1 (xHat j) hjK)
        (hObj (j + 1) hj1 (xHat j) hjK) (hCE (j + 1) hj1 (xHat j) hjK)
        (hCI (j + 1) hj1 (xHat j) hjK) (hDE (j + 1) hj1) (hDI (j + 1) hj1)
      have hopt : P.IsStepOptimal (j + 1) (xHat j) (xHat (j + 1)) := by
        rw [show xHat (j + 1) = f (j + 1) (xHat j) from by
          dsimp only [xHat]; rw [runInstControl_step hj1]; rfl]
        dsimp only [f]; by_cases h : ∃ y, P.IsStepOptimal (j + 1) (xHat j) y
        · simp only [h, ↓reduceDIte]; exact Classical.choose_spec h
        · exact False.elim (h hex)
      exact ⟨hInv (j + 1) hj1 (xHat j) hjK _ ((isStepOptimal_iff).mp hopt).1, fun _ ↦ hopt⟩
  exact ⟨xHat, (isInstControlRun_iff).mpr ⟨runInstControl_zero P.nSteps f x0, fun i hi ↦
    (hStepK i (Finset.mem_Icc.mp hi).2).2 (Finset.mem_Icc.mp hi).1⟩, fun i hi ↦ (hStepK i hi).1⟩

/-- **Existence of an instantaneous-control run (`CompactSpace`)**. -/
theorem exists_isInstControlRun_of_compactSpace [TopologicalSpace X] [CompactSpace X] (x0 : X)
    (hFeas : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∃ y, P.IsStepFeasible i xPrev y)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xHat : ℕ → X, P.IsInstControlRun x0 xHat :=
  let ⟨xHat, hRun, _⟩ := P.exists_isInstControlRun_of_isCompact isCompact_univ (Set.mem_univ x0)
    (fun i hi xPrev _ ↦ hFeas i hi xPrev) (fun _ _ _ _ _ _ ↦ Set.mem_univ _)
    (fun i hi xPrev _ ↦ (hObj i hi xPrev).continuousOn)
    (fun i hi xPrev _ k ↦ (hCE i hi xPrev k).continuousOn)
    (fun i hi xPrev _ k ↦ (hCI i hi xPrev k).continuousOn)
    (fun i hi k ↦ (hDE i hi k).continuousOn) (fun i hi k ↦ (hDI i hi k).continuousOn)
  ⟨xHat, hRun⟩

/-- **Instantaneous-control run (proper pseudometric bounded sublevel)**. -/
theorem exists_isInstControlRun_of_isBounded_sublevel [PseudoMetricSpace X] [ProperSpace X]
    (x0 : X)
    (hFeas : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      ∃ xFeas, P.IsStepFeasible i xPrev xFeas ∧ Bornology.IsBounded
        {y | P.IsStepFeasible i xPrev y ∧ P.stepObj i y xPrev ≤ P.stepObj i xFeas xPrev})
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xHat : ℕ → X, P.IsInstControlRun x0 xHat :=
  P.exists_isInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    let ⟨_, hy, hB⟩ := hFeas i hi xPrev
    P.exists_isStepOptimal_of_isBounded_sublevel hy hB
      (hObj i hi xPrev) (hCE i hi xPrev) (hCI i hi xPrev) (hDE i hi) (hDI i hi)

/-- **Existence of an instantaneous-control run (`cocompact` coercivity)**. -/
theorem exists_isInstControlRun_of_tendsto_cocompact [TopologicalSpace X] (x0 : X)
    (hFeas : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∃ y, P.IsStepFeasible i xPrev y)
    (hCoerc : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      Filter.Tendsto (fun y ↦ P.stepObj i y xPrev) (Filter.cocompact X) Filter.atTop)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Continuous fun y ↦ P.stepObj i y xPrev)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupEq i y xPrev k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∀ k, Continuous fun y ↦ P.coupIneq i y xPrev k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xHat : ℕ → X, P.IsInstControlRun x0 xHat :=
  P.exists_isInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    let ⟨_, hy⟩ := hFeas i hi xPrev
    P.exists_isStepOptimal_of_tendsto_cocompact hy (hCoerc i hi xPrev)
      (hObj i hi xPrev) (hCE i hi xPrev) (hCI i hi xPrev) (hDE i hi) (hDI i hi)

/-- **Weierstrass full-horizon attainment (sublevel compactness)**. -/
theorem exists_isHorizonOptimal_of_isCompact_sublevel [TopologicalSpace X]
    {x0 : X} {xFeas : ℕ → X} {K : Set X} (hK : IsCompact K) (hFeas : P.IsHorizonFeasible x0 xFeas)
    (hSub : ∀ y, P.IsHorizonFeasible x0 y → P.totalObj y ≤ P.totalObj xFeas →
      ∀ i ∈ Finset.Icc 1 P.nSteps, y i ∈ K)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps,
      ContinuousOn (fun p : X × X ↦ P.stepObj i p.1 p.2) (K ×ˢ (if i = 1 then {x0} else K)))
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k,
      ContinuousOn (fun p : X × X ↦ P.coupEq i p.1 p.2 k) (K ×ˢ (if i = 1 then {x0} else K)))
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k,
      ContinuousOn (fun p : X × X ↦ P.coupIneq i p.1 p.2 k) (K ×ˢ (if i = 1 then {x0} else K)))
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ xStar : ℕ → X, P.IsHorizonOptimal x0 xStar := by
  let F : Set (Fin (P.nSteps + 1) → X) := {z | P.IsHorizonFeasible x0 (extendTraj P.nSteps z)}
  have hClosed : IsClosed {w : trajPi P.nSteps x0 K | w.1 ∈ F} := by
    rw [show {w : trajPi P.nSteps x0 K | w.1 ∈ F} = ⋂ i ∈ Finset.Icc 1 P.nSteps,
        {w : trajPi P.nSteps x0 K |
          P.IsStepFeasible i (w.1 (finIdx P.nSteps (i - 1))) (w.1 (finIdx P.nSteps i))} from by
      ext w; simp only [F, Set.mem_ofPred_eq, Set.mem_iInter, P.isHorizonFeasible_extendTraj_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [trajPi] using w.2 ⟨0, Nat.zero_lt_succ _⟩ trivial, h⟩⟩]
    refine isClosed_biInter fun i hi ↦ P.isClosed_isStepFeasible i
      (fun k ↦ continuous_trajStep P.nSteps hi (fun a b ↦ P.coupEq i a b k) (hCE i hi k))
      (fun k ↦ continuous_trajStep P.nSteps hi (fun a b ↦ P.coupIneq i a b k) (hCI i hi k))
      (fun k ↦ (continuousOn_trajStage P.nSteps hi (hDE i hi k)).domRestrict)
      (fun k ↦ (continuousOn_trajStage P.nSteps hi (hDI i hi k)).domRestrict)
  have hContObj : ContinuousOn (fun z : Fin (P.nSteps + 1) → X ↦
      P.totalObj (extendTraj P.nSteps z)) (trajPi P.nSteps x0 K) :=
    (continuousOn_sum _ fun i hi ↦ continuousOn_trajStep P.nSteps hi (hObj i hi)).congr
      fun z _ ↦ P.totalObj_def (extendTraj P.nSteps z)
  obtain ⟨zStar, hzStarF, hzMin⟩ := exists_isMinOn_of_isCompact_sublevel
    ((P.isHorizonFeasible_extend_restrict).mpr hFeas) (isCompact_trajPi P.nSteps x0 hK)
    (fun z hz hle j _ ↦ by
      by_cases hj0 : j.1 = 0
      · simpa only [hj0, ↓reduceIte, Set.mem_singleton_iff] using
          (Fin.ext hj0 : j = ⟨0, _⟩) ▸ ((P.isHorizonFeasible_extendTraj_iff z).mp hz).1
      · have hjIcc : j.1 ∈ Finset.Icc 1 P.nSteps := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa [hj0, extendTraj_eq_of_le (Finset.mem_Icc.mp hjIcc).2] using
          hSub _ hz (hle.trans_eq (P.totalObj_extend_restrict xFeas)) j.1 hjIcc)
    hClosed hContObj
  exact ⟨extendTraj P.nSteps zStar, (isHorizonOptimal_iff).mpr ⟨hzStarF, fun y hy ↦ by
    simpa only [P.totalObj_extend_restrict] using
      hzMin (y := restrictTraj P.nSteps y) ((P.isHorizonFeasible_extend_restrict).mpr hy)⟩⟩

/-- **Weierstrass full-horizon attainment (compact feasible trajectory domain)**. -/
theorem exists_isHorizonOptimal_of_isCompact [TopologicalSpace X]
    {x0 : X} {xFeas : ℕ → X} {K : Set X} (hK : IsCompact K) (hFeas : P.IsHorizonFeasible x0 xFeas)
    (hSub : ∀ y, P.IsHorizonFeasible x0 y → ∀ i ∈ Finset.Icc 1 P.nSteps, y i ∈ K)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps,
      ContinuousOn (fun p : X × X ↦ P.stepObj i p.1 p.2) (K ×ˢ (if i = 1 then {x0} else K)))
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k,
      ContinuousOn (fun p : X × X ↦ P.coupEq i p.1 p.2 k) (K ×ˢ (if i = 1 then {x0} else K)))
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k,
      ContinuousOn (fun p : X × X ↦ P.coupIneq i p.1 p.2 k) (K ×ˢ (if i = 1 then {x0} else K)))
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) K)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) K) :
    ∃ xStar : ℕ → X, P.IsHorizonOptimal x0 xStar :=
  P.exists_isHorizonOptimal_of_isCompact_sublevel hK hFeas (fun y hy _ ↦ hSub y hy)
    hObj hCE hCI hDE hDI

/-- **Weierstrass full-horizon attainment (`CompactSpace`)**. -/
theorem exists_isHorizonOptimal_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    {x0 : X} {xFeas : ℕ → X} (hFeas : P.IsHorizonFeasible x0 xFeas)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, Continuous fun p : X × X ↦ P.stepObj i p.1 p.2)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupEq i p.1 p.2 k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupIneq i p.1 p.2 k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xStar : ℕ → X, P.IsHorizonOptimal x0 xStar :=
  P.exists_isHorizonOptimal_of_isCompact isCompact_univ hFeas (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun i hi ↦ (hObj i hi).continuousOn) (fun i hi k ↦ (hCE i hi k).continuousOn)
    (fun i hi k ↦ (hCI i hi k).continuousOn) (fun i hi k ↦ (hDE i hi k).continuousOn)
    (fun i hi k ↦ (hDI i hi k).continuousOn)

/-- **Weierstrass full-horizon attainment (bounded sublevel in a proper pseudometric space)**. -/
theorem exists_isHorizonOptimal_of_isBounded_sublevel [PseudoMetricSpace X] [ProperSpace X]
    {x0 : X} {xFeas : ℕ → X} (hFeas : P.IsHorizonFeasible x0 xFeas)
    (hB : Bornology.IsBounded {x : X | ∃ y, P.IsHorizonFeasible x0 y ∧
      P.totalObj y ≤ P.totalObj xFeas ∧ ∃ i ∈ Finset.Icc 1 P.nSteps, y i = x})
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, Continuous fun p : X × X ↦ P.stepObj i p.1 p.2)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupEq i p.1 p.2 k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupIneq i p.1 p.2 k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xStar : ℕ → X, P.IsHorizonOptimal x0 xStar :=
  let ⟨r, hr⟩ := hB.subset_closedBall x0
  P.exists_isHorizonOptimal_of_isCompact_sublevel (isCompact_closedBall x0 r) hFeas
    (fun y hy hle i hi ↦ hr ⟨y, hy, hle, i, hi, rfl⟩)
    (fun i hi ↦ (hObj i hi).continuousOn) (fun i hi k ↦ (hCE i hi k).continuousOn)
    (fun i hi k ↦ (hCI i hi k).continuousOn) (fun i hi k ↦ (hDE i hi k).continuousOn)
    (fun i hi k ↦ (hDI i hi k).continuousOn)

/-- **Weierstrass full-horizon attainment (`cocompact` coercivity)**. -/
theorem exists_isHorizonOptimal_of_tendsto_cocompact [TopologicalSpace X]
    {x0 : X} {xFeas : ℕ → X} (hFeas : P.IsHorizonFeasible x0 xFeas)
    (hCoerc : Filter.Tendsto (fun z : Fin (P.nSteps + 1) → X ↦
      P.totalObj (extendTraj P.nSteps z)) (Filter.cocompact (Fin (P.nSteps + 1) → X)) Filter.atTop)
    (hObj : ∀ i ∈ Finset.Icc 1 P.nSteps, Continuous fun p : X × X ↦ P.stepObj i p.1 p.2)
    (hCE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupEq i p.1 p.2 k)
    (hCI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun p : X × X ↦ P.coupIneq i p.1 p.2 k)
    (hDE : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageEq i y k)
    (hDI : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ k, Continuous fun y ↦ P.stageIneq i y k) :
    ∃ xStar : ℕ → X, P.IsHorizonOptimal x0 xStar := by
  obtain ⟨Kz, hKz, hSubz⟩ :=
    exists_isCompact_sublevel_of_tendsto_cocompact hCoerc (P.totalObj xFeas)
  refine P.exists_isHorizonOptimal_of_isCompact_sublevel
    (isCompact_iUnion fun j ↦ hKz.image (continuous_apply j)) hFeas
    (fun y _ hle i hi ↦ Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩,
      ⟨restrictTraj P.nSteps y, hSubz _ (by rwa [P.totalObj_extend_restrict]), rfl⟩⟩)
    (fun i hi ↦ (hObj i hi).continuousOn) (fun i hi k ↦ (hCE i hi k).continuousOn)
    (fun i hi k ↦ (hCI i hi k).continuousOn) (fun i hi k ↦ (hDE i hi k).continuousOn)
    (fun i hi k ↦ (hDI i hi k).continuousOn)

/-! ### 2. General Slack-Penalized Attainment -/

/-- **Weierstrass penalized single-step attainment (sublevel compactness)**. -/
theorem exists_isPenalizedStepOptimal_of_isCompact_sublevel [TopologicalSpace X]
    {stepPenalty : StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ {s₁ s₂}, s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty s₁ ≤ stepPenalty s₂)
    {i : ℕ} {xPrev xRef : X} {K : Set X} (hK : IsCompact K)
    (hSub : ∀ y, P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y) ≤
      P.stepObj i xRef xPrev + stepPenalty (P.minimalStepSlacks i xPrev xRef) → y ∈ K)
    (hCont : ContinuousOn
      (fun y ↦ P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y)) K) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal stepPenalty i xPrev xCurr s := by
  obtain ⟨xCurr, _, hxMin⟩ := exists_isMinOn_of_isCompact_sublevel (F := Set.univ)
    (Set.mem_univ xRef) hK (fun y _ hle ↦ hSub y hle) isClosed_univ hCont
  refine ⟨xCurr, P.minimalStepSlacks i xPrev xCurr, (isPenalizedStepOptimal_iff).mpr
    ⟨P.isPenalizedStepFeasible_minimalStepSlacks i xPrev xCurr, fun y _ hs' ↦ ?_⟩⟩
  linarith [hxMin (y := y) (Set.mem_univ y),
    hMono (P.minimalStepSlacks_isNonneg i xPrev y)
      (P.minimalStepSlacks_le_of_isPenalizedStepFeasible hs')]

/-- **Weierstrass penalized single-step attainment (`CompactSpace`)**. -/
theorem exists_isPenalizedStepOptimal_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    {stepPenalty : StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ {s₁ s₂}, s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty s₁ ≤ stepPenalty s₂)
    (i : ℕ) (xPrev : X)
    (hCont : Continuous fun y ↦ P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y)) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal stepPenalty i xPrev xCurr s :=
  P.exists_isPenalizedStepOptimal_of_isCompact_sublevel hMono (xRef := xPrev) isCompact_univ
    (fun _ _ ↦ Set.mem_univ _) hCont.continuousOn

/-- **Weierstrass penalized single-step attainment (proper pseudometric bounded sublevel)**. -/
theorem exists_isPenalizedStepOptimal_of_isBounded_sublevel [PseudoMetricSpace X] [ProperSpace X]
    {stepPenalty : StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ {s₁ s₂}, s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty s₁ ≤ stepPenalty s₂)
    (i : ℕ) (xPrev : X)
    (hB : Bornology.IsBounded
      {y | P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y) ≤
        P.stepObj i xPrev xPrev + stepPenalty (P.minimalStepSlacks i xPrev xPrev)})
    (hCont : Continuous fun y ↦ P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y)) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal stepPenalty i xPrev xCurr s :=
  let ⟨r, hr⟩ := hB.subset_closedBall xPrev
  P.exists_isPenalizedStepOptimal_of_isCompact_sublevel hMono (xRef := xPrev)
    (isCompact_closedBall xPrev r) (fun _ hle ↦ hr hle) hCont.continuousOn

/-- **Weierstrass penalized single-step attainment (`cocompact` coercivity)**. -/
theorem exists_isPenalizedStepOptimal_of_tendsto_cocompact [TopologicalSpace X]
    {stepPenalty : StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ {s₁ s₂}, s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty s₁ ≤ stepPenalty s₂)
    (i : ℕ) (xPrev : X)
    (hCoerc : Filter.Tendsto
      (fun y ↦ P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y))
      (Filter.cocompact X) Filter.atTop)
    (hCont : Continuous fun y ↦ P.stepObj i y xPrev + stepPenalty (P.minimalStepSlacks i xPrev y)) :
    ∃ (xCurr : X) (s : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepOptimal stepPenalty i xPrev xCurr s :=
  let ⟨_, hK, hSub⟩ := exists_isCompact_sublevel_of_tendsto_cocompact hCoerc
    (P.stepObj i xPrev xPrev + stepPenalty (P.minimalStepSlacks i xPrev xPrev))
  P.exists_isPenalizedStepOptimal_of_isCompact_sublevel hMono (xRef :=
    xPrev) hK hSub hCont.continuousOn

/-- **Existence of a penalized instantaneous-control run from step-wise solvability**. -/
theorem exists_isPenalizedInstControlRun_of_forall_step
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ} (x0 : X)
    (hStep : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      ∃ xCurr s, P.IsPenalizedStepOptimal (stepPenalty i) i xPrev xCurr s) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat := by
  classical
  let f : ℕ → X → X := fun i xPrev ↦
    if h : ∃ xCurr s, P.IsPenalizedStepOptimal (stepPenalty i) i xPrev xCurr s then
      Classical.choose h else xPrev
  let xHat := runInstControl P.nSteps f x0
  let sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI := fun i ↦
    if h : ∃ xCurr s, P.IsPenalizedStepOptimal (stepPenalty i) i (xHat (i - 1)) xCurr s then
      Classical.choose (Classical.choose_spec h) else 0
  refine ⟨xHat, sHat, isPenalizedInstControlRun_iff.mpr ⟨runInstControl_zero _ f x0, fun i hi ↦ ?_⟩⟩
  have hex := hStep i hi (xHat (i - 1))
  rw [show xHat i = f i (xHat (i - 1)) from by dsimp only [xHat]; rw [runInstControl_step hi]]
  dsimp only [f, sHat]
  by_cases h : ∃ xCurr s, P.IsPenalizedStepOptimal (stepPenalty i) i (xHat (i - 1)) xCurr s
  · simp only [h, ↓reduceDIte]; exact Classical.choose_spec (Classical.choose_spec h)
  · exact False.elim (h hex)

/-- **Existence of a penalized instantaneous-control run (`CompactSpace`)**. -/
theorem exists_isPenalizedInstControlRun_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ {s₁ s₂},
      s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty i s₁ ≤ stepPenalty i s₂) (x0 : X)
    (hCont : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      Continuous fun y ↦ P.stepObj i y xPrev + stepPenalty i (P.minimalStepSlacks i xPrev y)) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    P.exists_isPenalizedStepOptimal_of_compactSpace (hMono i hi) i xPrev (hCont i hi xPrev)

/-- **Existence of a penalized instantaneous-control run (sublevel compactness)**. -/
theorem exists_isPenalizedInstControlRun_of_isCompact_sublevel [TopologicalSpace X]
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ {s₁ s₂},
      s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty i s₁ ≤ stepPenalty i s₂) (x0 : X)
    (hSub : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, ∃ K : Set X, IsCompact K ∧
      (∀ y, P.stepObj i y xPrev + stepPenalty i (P.minimalStepSlacks i xPrev y) ≤
        P.stepObj i xPrev xPrev + stepPenalty i (P.minimalStepSlacks i xPrev xPrev) → y ∈ K) ∧
      ContinuousOn (fun y ↦ P.stepObj i y xPrev +
        stepPenalty i (P.minimalStepSlacks i xPrev y)) K) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    let ⟨_, hK, hS, hC⟩ := hSub i hi xPrev
    P.exists_isPenalizedStepOptimal_of_isCompact_sublevel (hMono i hi) hK hS hC

/-- **Penalized instantaneous-control run (proper pseudometric bounded sublevel)**. -/
theorem exists_isPenalizedInstControlRun_of_isBounded_sublevel [PseudoMetricSpace X] [ProperSpace X]
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ {s₁ s₂},
      s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty i s₁ ≤ stepPenalty i s₂) (x0 : X)
    (hB : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Bornology.IsBounded
      {y | P.stepObj i y xPrev + stepPenalty i (P.minimalStepSlacks i xPrev y) ≤
        P.stepObj i xPrev xPrev + stepPenalty i (P.minimalStepSlacks i xPrev xPrev)})
    (hCont : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      Continuous fun y ↦ P.stepObj i y xPrev + stepPenalty i (P.minimalStepSlacks i xPrev y)) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    P.exists_isPenalizedStepOptimal_of_isBounded_sublevel (hMono i hi) i xPrev
      (hB i hi xPrev) (hCont i hi xPrev)

/-- **Existence of a penalized instantaneous-control run (`cocompact` coercivity)**. -/
theorem exists_isPenalizedInstControlRun_of_tendsto_cocompact [TopologicalSpace X]
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ}
    (hMono : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ {s₁ s₂},
      s₁.IsNonneg → s₁ ≤ s₂ → stepPenalty i s₁ ≤ stepPenalty i s₂) (x0 : X)
    (hCoerc : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X, Filter.Tendsto
      (fun y ↦ P.stepObj i y xPrev + stepPenalty i (P.minimalStepSlacks i xPrev y))
      (Filter.cocompact X) Filter.atTop)
    (hCont : ∀ i ∈ Finset.Icc 1 P.nSteps, ∀ xPrev : X,
      Continuous fun y ↦ P.stepObj i y xPrev + stepPenalty i (P.minimalStepSlacks i xPrev y)) :
    ∃ xHat sHat, P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat :=
  P.exists_isPenalizedInstControlRun_of_forall_step x0 fun i hi xPrev ↦
    P.exists_isPenalizedStepOptimal_of_tendsto_cocompact (hMono i hi) i xPrev
      (hCoerc i hi xPrev) (hCont i hi xPrev)

/-- **Weierstrass penalized full-horizon attainment (sublevel compactness)**. -/
theorem exists_isPenalizedHorizonOptimal_of_isCompact_sublevel [TopologicalSpace X]
    {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ}
    (hDep : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i = s₂ i) → penalty s₁ = penalty s₂)
    (hMono : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, (s₁ i).IsNonneg) →
      (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i ≤ s₂ i) → penalty s₁ ≤ penalty s₂)
    {x0 : X} {xRef : ℕ → X} {K : Set X} (hxRef0 : xRef 0 = x0) (hK : IsCompact K)
    (hSub : ∀ y : ℕ → X, y 0 = x0 →
      P.penalizedObj penalty y (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) ≤
        P.penalizedObj penalty xRef (fun i ↦ P.minimalStepSlacks i (xRef (i - 1)) (xRef i)) →
      ∀ i ∈ Finset.Icc 1 P.nSteps, y i ∈ K)
    (hCont : ContinuousOn (fun z : Fin (P.nSteps + 1) → X ↦
      P.penalizedObj penalty (extendTraj P.nSteps z)
        (fun i ↦ P.minimalStepSlacks i (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i)))
      (trajPi P.nSteps x0 K)) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal penalty x0 xStar sStar := by
  let F : Set (Fin (P.nSteps + 1) → X) := {z | z ⟨0, Nat.zero_lt_succ _⟩ = x0}
  have hClosed : IsClosed {w : trajPi P.nSteps x0 K | w.1 ∈ F} :=
    (show {w : trajPi P.nSteps x0 K | w.1 ∈ F} = Set.univ from Set.eq_univ_iff_forall.mpr fun w ↦
      show w.1 ⟨0, Nat.zero_lt_succ _⟩ = x0 by
        simpa [trajPi] using w.2 ⟨0, Nat.zero_lt_succ _⟩ trivial) ▸ isClosed_univ
  obtain ⟨zStar, hzStarF, hzMin⟩ := exists_isMinOn_of_isCompact_sublevel (F := F)
    (x₀ := restrictTraj P.nSteps xRef) hxRef0 (isCompact_trajPi P.nSteps x0 hK)
    (fun z hz hle j _ ↦ by
      by_cases hj0 : j.1 = 0
      · simpa only [hj0, ↓reduceIte, Set.mem_singleton_iff] using
          (Fin.ext hj0 : j = ⟨0, Nat.zero_lt_succ _⟩) ▸ (hz : z ⟨0, Nat.zero_lt_succ _⟩ = x0)
      · have hjIcc : j.1 ∈ Finset.Icc 1 P.nSteps := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa [hj0, extendTraj_eq_of_le (Finset.mem_Icc.mp hjIcc).2] using hSub _
          ((extendTraj_eq_of_le (Nat.zero_le _) z).trans hz)
          (hle.trans_eq (P.penalizedObj_extend_restrict hDep xRef)) j.1 hjIcc)
    hClosed hCont
  let xStar := extendTraj P.nSteps zStar
  refine ⟨xStar, fun i ↦ P.minimalStepSlacks i (xStar (i - 1)) (xStar i),
    (isPenalizedHorizonOptimal_iff).mpr ⟨(isPenalizedHorizonFeasible_iff).mpr
      ⟨(extendTraj_eq_of_le (Nat.zero_le _) zStar).trans hzStarF,
        fun i _ ↦ P.isPenalizedStepFeasible_minimalStepSlacks i _ _⟩, fun y s' hs' ↦ ?_⟩⟩
  rw [isPenalizedHorizonFeasible_iff] at hs'
  have := hMono _ s' (fun i _ ↦ P.minimalStepSlacks_isNonneg i _ _)
    (fun i hi ↦ P.minimalStepSlacks_le_of_isPenalizedStepFeasible (hs'.2 i hi))
  have hle := (hzMin (y := restrictTraj P.nSteps y) hs'.1).trans_eq
    (P.penalizedObj_extend_restrict hDep y)
  simp only [penalizedObj_def] at hle ⊢; linarith

/-- **Weierstrass penalized full-horizon attainment (`CompactSpace`)**. -/
theorem exists_isPenalizedHorizonOptimal_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ}
    (hDep : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i = s₂ i) → penalty s₁ = penalty s₂)
    (hMono : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, (s₁ i).IsNonneg) →
      (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i ≤ s₂ i) → penalty s₁ ≤ penalty s₂) (x0 : X)
    (hCont : Continuous fun z : Fin (P.nSteps + 1) → X ↦ P.penalizedObj penalty
      (extendTraj P.nSteps z) (fun i ↦ P.minimalStepSlacks i
        (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i))) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal penalty x0 xStar sStar :=
  P.exists_isPenalizedHorizonOptimal_of_isCompact_sublevel hDep hMono (xRef := fun _ ↦ x0) rfl
    isCompact_univ (fun _ _ _ _ _ ↦ Set.mem_univ _) hCont.continuousOn

/-- **Weierstrass penalized horizon attainment (proper pseudometric bounded sublevel)**. -/
theorem exists_isPenalizedHorizonOptimal_of_isBounded_sublevel [PseudoMetricSpace X]
    [ProperSpace X] {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ}
    (hDep : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i = s₂ i) → penalty s₁ = penalty s₂)
    (hMono : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, (s₁ i).IsNonneg) →
      (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i ≤ s₂ i) → penalty s₁ ≤ penalty s₂) (x0 : X)
    (hB : Bornology.IsBounded {x : X | ∃ y : ℕ → X, y 0 = x0 ∧
      P.penalizedObj penalty y (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) ≤
        P.penalizedObj penalty (fun _ ↦ x0) (fun i ↦ P.minimalStepSlacks i x0 x0) ∧
      ∃ i ∈ Finset.Icc 1 P.nSteps, y i = x})
    (hCont : Continuous fun z : Fin (P.nSteps + 1) → X ↦ P.penalizedObj penalty
      (extendTraj P.nSteps z) (fun i ↦ P.minimalStepSlacks i
        (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i))) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal penalty x0 xStar sStar :=
  let ⟨r, hr⟩ := hB.subset_closedBall x0
  P.exists_isPenalizedHorizonOptimal_of_isCompact_sublevel hDep hMono (xRef := fun _ ↦ x0) rfl
    (isCompact_closedBall x0 r) (fun y hy0 hle i hi ↦ hr ⟨y, hy0, hle, i, hi, rfl⟩)
    hCont.continuousOn

/-- **Weierstrass penalized full-horizon attainment (`cocompact` trajectory coercivity)**. -/
theorem exists_isPenalizedHorizonOptimal_of_tendsto_cocompact [TopologicalSpace X]
    {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ}
    (hDep : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i = s₂ i) → penalty s₁ = penalty s₂)
    (hMono : ∀ s₁ s₂, (∀ i ∈ Finset.Icc 1 P.nSteps, (s₁ i).IsNonneg) →
      (∀ i ∈ Finset.Icc 1 P.nSteps, s₁ i ≤ s₂ i) → penalty s₁ ≤ penalty s₂) (x0 : X)
    (hCoerc : Filter.Tendsto (fun z : Fin (P.nSteps + 1) → X ↦ P.penalizedObj penalty
        (extendTraj P.nSteps z) (fun i ↦ P.minimalStepSlacks i
          (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i)))
      (Filter.cocompact (Fin (P.nSteps + 1) → X)) Filter.atTop)
    (hCont : Continuous fun z : Fin (P.nSteps + 1) → X ↦ P.penalizedObj penalty
      (extendTraj P.nSteps z) (fun i ↦ P.minimalStepSlacks i
        (extendTraj P.nSteps z (i - 1)) (extendTraj P.nSteps z i))) :
    ∃ (xStar : ℕ → X) (sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonOptimal penalty x0 xStar sStar := by
  obtain ⟨Kz, hKz, hSubz⟩ := exists_isCompact_sublevel_of_tendsto_cocompact hCoerc
    (P.penalizedObj penalty (fun _ ↦ x0) (fun i ↦ P.minimalStepSlacks i x0 x0))
  refine P.exists_isPenalizedHorizonOptimal_of_isCompact_sublevel hDep hMono (xRef := fun _ ↦ x0)
    rfl (isCompact_iUnion fun j ↦ hKz.image (continuous_apply j)) (fun y _ hle i hi ↦
      Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩, ⟨restrictTraj P.nSteps y,
        hSubz _ (by rwa [P.penalizedObj_extend_restrict hDep y]), rfl⟩⟩) hCont.continuousOn

/-! ### 3. Continuity of Minimal-Slack Weighted $\ell_1$ Penalty -/

section WithFintype
variable [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]

private lemma stepWeightedL1Penalty_minimalStepSlacks_eq (W : SlackWeights ιCE ιCI ιDE ιDI)
    (i : ℕ) (xPrev xCurr : X) :
    stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev xCurr) =
      (∑ k, W.wCEPos k * max (-P.coupEq i xCurr xPrev k) 0) +
        (∑ k, W.wCENeg k * max (P.coupEq i xCurr xPrev k) 0) +
        (∑ k, W.wCIPos k * max (-P.coupIneq i xCurr xPrev k) 0) +
        (∑ k, W.wDEPos k * max (-P.stageEq i xCurr k) 0) +
        (∑ k, W.wDENeg k * max (P.stageEq i xCurr k) 0) +
        ∑ k, W.wDIPos k * max (-P.stageIneq i xCurr k) 0 := by
  simp only [stepWeightedL1Penalty_def, minimalStepSlacks_sCEPos, minimalStepSlacks_sCENeg,
    minimalStepSlacks_sCIPos, minimalStepSlacks_sDEPos, minimalStepSlacks_sDENeg,
    minimalStepSlacks_sDIPos]

/-- Joint continuity of `minimalStepSlacks` weighted $\ell_1$ penalty on `S`. -/
theorem continuousOn_stepWeightedL1Penalty_minimalStepSlacks_prod [TopologicalSpace X]
    (W : SlackWeights ιCE ιCI ιDE ιDI) (i : ℕ) {S : Set (X × X)}
    (hCE : ∀ k, ContinuousOn (fun p : X × X ↦ P.coupEq i p.1 p.2 k) S)
    (hCI : ∀ k, ContinuousOn (fun p : X × X ↦ P.coupIneq i p.1 p.2 k) S)
    (hDE : ∀ k, ContinuousOn (fun p : X × X ↦ P.stageEq i p.1 k) S)
    (hDI : ∀ k, ContinuousOn (fun p : X × X ↦ P.stageIneq i p.1 k) S) :
    ContinuousOn (fun p : X × X ↦ stepWeightedL1Penalty W (P.minimalStepSlacks i p.2 p.1)) S :=
  let c0 : ContinuousOn (fun _ : X × X ↦ (0 : ℝ)) S := continuousOn_const
  ((((((continuousOn_wSum W.wCEPos fun k ↦ ContinuousOn.sup (ContinuousOn.neg (hCE k)) c0).add
    (continuousOn_wSum W.wCENeg fun k ↦ ContinuousOn.sup (hCE k) c0)).add
    (continuousOn_wSum W.wCIPos fun k ↦ ContinuousOn.sup (ContinuousOn.neg (hCI k)) c0)).add
    (continuousOn_wSum W.wDEPos fun k ↦ ContinuousOn.sup (ContinuousOn.neg (hDE k)) c0)).add
    (continuousOn_wSum W.wDENeg fun k ↦ ContinuousOn.sup (hDE k) c0)).add
    (continuousOn_wSum W.wDIPos fun k ↦ ContinuousOn.sup (ContinuousOn.neg (hDI k)) c0)).congr
    fun p _ ↦ P.stepWeightedL1Penalty_minimalStepSlacks_eq W i p.2 p.1

/-- Continuity of `y ↦ stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev y)` on `S`. -/
theorem continuousOn_stepWeightedL1Penalty_minimalStepSlacks [TopologicalSpace X]
    (W : SlackWeights ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev : X) {S : Set X}
    (hCE : ∀ k, ContinuousOn (fun y ↦ P.coupEq i y xPrev k) S)
    (hCI : ∀ k, ContinuousOn (fun y ↦ P.coupIneq i y xPrev k) S)
    (hDE : ∀ k, ContinuousOn (fun y ↦ P.stageEq i y k) S)
    (hDI : ∀ k, ContinuousOn (fun y ↦ P.stageIneq i y k) S) :
    ContinuousOn (fun y ↦ stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev y)) S :=
  have hFst : ContinuousOn Prod.fst (S ×ˢ {xPrev}) := continuousOn_fst
  (P.continuousOn_stepWeightedL1Penalty_minimalStepSlacks_prod W i (S := S ×ˢ {xPrev})
    (fun k ↦ ((hCE k).comp hFst fun _ hp ↦ hp.1).congr fun _ hp ↦ by
      rw [Set.mem_prod, Set.mem_singleton_iff] at hp; rw [hp.2]; rfl)
    (fun k ↦ ((hCI k).comp hFst fun _ hp ↦ hp.1).congr fun _ hp ↦ by
      rw [Set.mem_prod, Set.mem_singleton_iff] at hp; rw [hp.2]; rfl)
    (fun k ↦ (hDE k).comp hFst fun _ hp ↦ hp.1) (fun k ↦ (hDI k).comp hFst fun _ hp ↦ hp.1)).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨hy, rfl⟩

end WithFintype
end Attainment
end HorizonNLP
end Papers.arxiv_1910_06453
