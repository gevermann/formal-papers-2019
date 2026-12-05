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
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# KKT Bridge, Instantaneous Control, and Exact $\ell_1$-Penalty Results (`arXiv:1910.06453v2`)

KKT single-step bridge, instantaneous-control feasibility and suboptimality, zero-slack recovery,
$\ell_1$ merit envelopes, weight escalation, and exact $\ell_1$-penalty threshold equivalences for
`HorizonNLP` (Section 5 of Krug, Mehrmann, and Schmidt, `arXiv:1910.06453v2`;
`optimization-techniques.tex` lines 40–202, `numerical-results.tex` lines 45–47).
-/

public section

open Optimization
open scoped BigOperators ContDiff

namespace Papers.arxiv_1910_06453

private lemma sum_pos_neg_abs {ι : Type*} [Fintype ι] (w r : ι → ℝ) :
    (∑ k, w k * max (-r k) 0) + (∑ k, w k * max (r k) 0) = ∑ k, w k * |r k| := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← mul_add]
  rcases le_total 0 (r k) with hr | hr
  · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), abs_of_nonneg hr]
  · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), abs_of_nonpos hr]

private lemma block_sum_le {ι : Type*} [Fintype ι] {w₁ w₂ s : ι → ℝ} (hw : ∀ k, w₁ k ≤ w₂ k)
    (hs : ∀ k, 0 ≤ s k) : ∑ m, w₁ m * s m ≤ ∑ m, w₂ m * s m :=
  Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hw m) (hs m)

private lemma block_sum_lt {ι : Type*} [Fintype ι] {w₁ w₂ s : ι → ℝ} (hw : ∀ k, w₁ k ≤ w₂ k)
    (hs : ∀ k, 0 ≤ s k) {k : ι} (hsk : 0 < s k) (hwk : w₁ k < w₂ k) :
    ∑ m, w₁ m * s m < ∑ m, w₂ m * s m :=
  Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_right (hw m) (hs m))
    ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_right hwk hsk⟩

/-! ### 1. Multi-Step Discretized NLP, KKT Bridge, and Instantaneous Control -/

namespace HorizonNLP

section Basic
variable {X ιCE ιCI ιDE ιDI : Type*}

/-- Canonical `Optimization.NonlinearProgram` representation of step $i$ for fixed `xPrev`. -/
@[expose]
def stepNonlinearProgram (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev : X) :
    NonlinearProgram X (ιCE ⊕ ιDE) (ιCI ⊕ ιDI) where
  obj xCurr := P.stepObj i xCurr xPrev
  eqCon := Sum.elim (fun k xCurr ↦ P.coupEq i xCurr xPrev k) (fun k xCurr ↦ P.stageEq i xCurr k)
  ineqCon := Sum.elim (fun k xCurr ↦ P.coupIneq i xCurr xPrev k)
    (fun k xCurr ↦ P.stageIneq i xCurr k)

/-- Evaluation of the single-step NLP objective. -/
@[simp, grind =]
theorem stepNonlinearProgram_obj (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X) :
    (P.stepNonlinearProgram i xPrev).obj xCurr = P.stepObj i xCurr xPrev := by rfl
/-- Exact equivalence between `NonlinearProgram.IsFeasible` and `HorizonNLP.IsStepFeasible`. -/
@[grind =]
theorem stepNonlinearProgram_isFeasible_iff (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) :
    (P.stepNonlinearProgram i xPrev).IsFeasible xCurr ↔ P.IsStepFeasible i xPrev xCurr := by
  rw [NonlinearProgram.isFeasible_iff, isStepFeasible_iff]
  exact ⟨fun ⟨hE, hI⟩ ↦ ⟨fun k ↦ hE (.inl k), fun k ↦ hI (.inl k), fun k ↦ hE (.inr k),
    fun k ↦ hI (.inr k)⟩, fun ⟨hCE, hCI, hDE, hDI⟩ ↦ ⟨Sum.rec hCE hDE, Sum.rec hCI hDI⟩⟩
/-- First-order KKT necessity and multiplier uniqueness under LICQ in a complete normed space. -/
theorem existsUnique_isKKTPoint_of_isStepOptimal_hasLICQ
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) {i : ℕ} {xPrev xCurr : X}
    (hOpt : P.IsStepOptimal i xPrev xCurr)
    (hObj : DifferentiableAt ℝ (fun y ↦ P.stepObj i y xPrev) xCurr)
    (hCE : ∀ k, ContDiffAt ℝ 1 (fun y ↦ P.coupEq i y xPrev k) xCurr)
    (hCI : ∀ k, ContDiffAt ℝ 1 (fun y ↦ P.coupIneq i y xPrev k) xCurr)
    (hDE : ∀ k, ContDiffAt ℝ 1 (fun y ↦ P.stageEq i y k) xCurr)
    (hDI : ∀ k, ContDiffAt ℝ 1 (fun y ↦ P.stageIneq i y k) xCurr)
    (hlicq : (P.stepNonlinearProgram i xPrev).HasLICQ xCurr) :
    ∃! p : ((ιCE ⊕ ιDE) → ℝ) × ((ιCI ⊕ ιDI) → ℝ),
      (P.stepNonlinearProgram i xPrev).IsKKTPoint xCurr p.1 p.2 := by
  rw [isStepOptimal_iff] at hOpt
  exact (P.stepNonlinearProgram i xPrev).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((P.stepNonlinearProgram_isFeasible_iff i xPrev xCurr).mpr hOpt.1)
    (IsMinOn.isLocalMinOn fun y hy ↦
      hOpt.2 y ((P.stepNonlinearProgram_isFeasible_iff i xPrev y).mp hy))
    hObj (Sum.rec hCE hDE) (Sum.rec hCI hDI) hlicq
/-- **Global feasibility of instantaneous control**: every successful run is horizon-feasible. -/
theorem IsInstControlRun.isHorizonFeasible {P : HorizonNLP X ιCE ιCI ιDE ιDI} {x0 : X}
    {xHat : ℕ → X} (h : P.IsInstControlRun x0 xHat) : P.IsHorizonFeasible x0 xHat :=
  isHorizonFeasible_iff.mpr ⟨(isInstControlRun_iff.mp h).1, fun i hi ↦
    (isStepOptimal_iff.mp ((isInstControlRun_iff.mp h).2 i hi)).1⟩
/-- If `stepSolver` returns a step-feasible iterate at each step, `runInstControl` is feasible. -/
theorem isHorizonFeasible_runInstControl (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (stepSolver : ℕ → X → X) (x0 : X)
    (hFeas : ∀ i ∈ Finset.Icc 1 P.nSteps,
      P.IsStepFeasible i (runInstControl P.nSteps stepSolver x0 (i - 1))
        (stepSolver i (runInstControl P.nSteps stepSolver x0 (i - 1)))) :
    P.IsHorizonFeasible x0 (runInstControl P.nSteps stepSolver x0) :=
  isHorizonFeasible_iff.mpr
    ⟨runInstControl_zero _ _ _, fun i hi ↦ by rw [runInstControl_step hi]; exact hFeas i hi⟩
/-- **Horizon optimality bound**: any horizon optimum `xStar` beats any instantaneous run `xHat`. -/
theorem totalObj_le_of_isInstControlRun {P : HorizonNLP X ιCE ιCI ιDE ιDI} {x0 : X}
    {xStar xHat : ℕ → X} (hStar : P.IsHorizonOptimal x0 xStar)
    (hHat : P.IsInstControlRun x0 xHat) : P.totalObj xStar ≤ P.totalObj xHat :=
  (isHorizonOptimal_iff.mp hStar).2 xHat hHat.isHorizonFeasible
end Basic
end HorizonNLP
/-- Strict greedy suboptimality of instantaneous control: smooth 2-step `HorizonNLP` example. -/
theorem exists_smooth_greedy_suboptimal_horizonNLP :
    ∃ (P : HorizonNLP ℝ Empty Empty Empty (Fin 1)) (x0 : ℝ) (xHat xStar : ℕ → ℝ),
      P.nSteps = 2 ∧ (∀ i, ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ P.stepObj i p.1 p.2) ∧
      (∀ i j, ContDiff ℝ ⊤ fun x : ℝ ↦ P.stageIneq i x j) ∧ P.IsInstControlRun x0 xHat ∧
      (∀ i ∈ Finset.Icc 1 2, ∀ y : ℝ, P.IsStepFeasible i (xHat (i - 1)) y → y ≠ xHat i →
          P.stepObj i (xHat i) (xHat (i - 1)) < P.stepObj i y (xHat (i - 1))) ∧
      (∀ z : ℕ → ℝ, P.IsInstControlRun x0 z → ∀ i ≤ 2, z i = xHat i) ∧
      P.IsHorizonOptimal x0 xStar ∧ P.totalObj xStar < P.totalObj xHat := by
  let P : HorizonNLP ℝ Empty Empty Empty (Fin 1) :=
    { nSteps := 2, stepObj := fun i xCurr xPrev ↦
        if i = 1 then xCurr ^ 2 else (xCurr - 1) ^ 2 + 4 * (xPrev - 1) ^ 2
      coupEq := fun _ _ _ k ↦ k.elim, coupIneq := fun _ _ _ k ↦ k.elim
      stageEq := fun _ _ k ↦ k.elim, stageIneq := fun _ xCurr _ ↦ xCurr }
  let xHat : ℕ → ℝ := fun i ↦ if i ≤ 1 then 0 else 1
  let xStar : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 4 / 5 else 1
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hStepFeas : ∀ i xPrev y, P.IsStepFeasible i xPrev y ↔ 0 ≤ y :=
    fun _ _ _ ↦ by simp [HorizonNLP.isStepFeasible_iff, P]
  have hStrict : ∀ i ∈ Finset.Icc 1 2, ∀ y : ℝ, P.IsStepFeasible i (xHat (i - 1)) y →
      y ≠ xHat i → P.stepObj i (xHat i) (xHat (i - 1)) < P.stepObj i y (xHat (i - 1)) := by
    intro i hi y _ hyNe; rw [hIcc2] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi2
    · simpa [P, xHat] using sq_pos_of_ne_zero (by simpa [xHat] using hyNe)
    · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
      have : 0 < (y - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by simpa [xHat] using hyNe))
      dsimp only [P, xHat]; norm_num; linarith
  have hRun : P.IsInstControlRun 0 xHat := HorizonNLP.isInstControlRun_iff.mpr
    ⟨by simp [xHat], fun i hi ↦ HorizonNLP.isStepOptimal_iff.mpr
      ⟨(hStepFeas i _ _).mpr (by dsimp [xHat]; split_ifs <;> norm_num), fun y hy ↦
        (eq_or_ne y (xHat i)).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hStrict i hi y hy h).le)⟩⟩
  have hTotal : ∀ y : ℕ → ℝ, P.totalObj y = y 1 ^ 2 + ((y 2 - 1) ^ 2 + 4 * (y 1 - 1) ^ 2) :=
    fun y ↦ by simp [HorizonNLP.totalObj_def, hIcc2, P]
  refine ⟨P, 0, xHat, xStar, rfl, fun _ ↦ by dsimp [P]; split_ifs <;> fun_prop,
    fun _ _ ↦ by dsimp [P]; fun_prop, hRun, hStrict, fun z hz ↦ ?_,
    HorizonNLP.isHorizonOptimal_iff.mpr ⟨HorizonNLP.isHorizonFeasible_iff.mpr
      ⟨by simp [xStar], fun i _ ↦ (hStepFeas i _ _).mpr (by dsimp [xStar]; split_ifs <;> norm_num)⟩,
      fun y _ ↦ by rw [hTotal xStar, hTotal y]; norm_num [xStar]
                   nlinarith [sq_nonneg (y 1 - 4 / 5), sq_nonneg (y 2 - 1)]⟩,
    by rw [hTotal xStar, hTotal xHat]; norm_num [xStar, xHat]⟩
  have hRun' := HorizonNLP.isInstControlRun_iff.mp hRun; rw [HorizonNLP.isInstControlRun_iff] at hz
  have hstep_eq : ∀ k ∈ Finset.Icc 1 2, z (k - 1) = xHat (k - 1) → z k = xHat k := fun k hk hp ↦ by
    have hopt := HorizonNLP.isStepOptimal_iff.mp (hz.2 k hk)
    have hr := HorizonNLP.isStepOptimal_iff.mp (hRun'.2 k hk); rw [hp] at hopt
    by_contra hne; linarith [hStrict k hk (z k) hopt.1 hne, hopt.2 (xHat k) hr.1]
  have hz1 := hstep_eq 1 (by decide) (by simpa [xHat] using hz.1)
  intro i hi; have hz2 := hstep_eq 2 (by decide) hz1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp_all [xHat]
namespace HorizonNLP

/-! ### 2. Zero-Slack Recovery and Exact $\ell_1$-Violation Envelope -/

section ZeroSlack
variable {X ιCE ιCI ιDE ιDI : Type*}
/-- **Zero-slack optimality recovery** for `IsPenalizedHorizonOptimal` at zero slack. -/
theorem IsPenalizedHorizonOptimal.isHorizonOptimal_of_zero {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ} {x0 : X} {xStar : ℕ → X}
    (hOpt : P.IsPenalizedHorizonOptimal penalty x0 xStar 0) : P.IsHorizonOptimal x0 xStar := by
  rw [isPenalizedHorizonOptimal_iff] at hOpt
  refine isHorizonOptimal_iff.mpr ⟨(P.isPenalizedHorizonFeasible_zero_iff x0 xStar).mp hOpt.1,
    fun y hy ↦ ?_⟩
  have := hOpt.2 y 0 ((P.isPenalizedHorizonFeasible_zero_iff x0 y).mpr hy)
  rw [penalizedObj_def, penalizedObj_def] at this; linarith
/-- General norm-like zero-slack optimality theorem for nonnegative penalties vanishing at zero. -/
theorem isHorizonOptimal_of_penalized_zero_on_Icc {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ} {x0 : X} {xStar : ℕ → X}
    {sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI} (h0 : penalty 0 = 0)
    (hnonneg : ∀ s, (∀ i ∈ Finset.Icc 1 P.nSteps, (s i).IsNonneg) → 0 ≤ penalty s)
    (hOpt : P.IsPenalizedHorizonOptimal penalty x0 xStar sStar)
    (hs0 : ∀ i ∈ Finset.Icc 1 P.nSteps, sStar i = 0) :
    P.IsHorizonOptimal x0 xStar ∧ penalty sStar = 0 := by
  rw [isPenalizedHorizonOptimal_iff, isPenalizedHorizonFeasible_iff] at hOpt
  have hxFeas : P.IsHorizonFeasible x0 xStar := isHorizonFeasible_iff.mpr ⟨hOpt.1.1, fun i hi ↦ by
    have := hOpt.1.2 i hi; rwa [hs0 i hi, isPenalizedStepFeasible_zero_iff] at this⟩
  have hcmp0 := hOpt.2 xStar 0 ((P.isPenalizedHorizonFeasible_zero_iff x0 xStar).mpr hxFeas)
  have hpen_eq : penalty sStar = 0 := le_antisymm
    (by rw [penalizedObj_def, penalizedObj_def] at hcmp0; linarith [h0])
    (hnonneg sStar fun i hi ↦ (isPenalizedStepFeasible_iff.mp (hOpt.1.2 i hi)).1)
  refine ⟨isHorizonOptimal_iff.mpr ⟨hxFeas, fun y hy ↦ ?_⟩, hpen_eq⟩
  have := hOpt.2 y 0 ((P.isPenalizedHorizonFeasible_zero_iff x0 y).mpr hy)
  rw [penalizedObj_def, penalizedObj_def] at this; linarith [h0, hpen_eq]
/-- **Zero-slack recovery of instantaneous control** when `sHat i = 0` across active steps. -/
theorem IsPenalizedInstControlRun.isInstControlRun_of_zero {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ} {x0 : X} {xHat : ℕ → X}
    {sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (h : P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat)
    (hs0 : ∀ i ∈ Finset.Icc 1 P.nSteps, sHat i = 0) : P.IsInstControlRun x0 xHat := by
  rw [isPenalizedInstControlRun_iff] at h
  refine isInstControlRun_iff.mpr ⟨h.1, fun i hi ↦ ?_⟩
  have := h.2 i hi; rw [hs0 i hi, isPenalizedStepOptimal_iff] at this
  exact isStepOptimal_iff.mpr ⟨(P.isPenalizedStepFeasible_zero_iff i _ _).mp this.1, fun y hy ↦ by
    linarith [this.2 y 0 ((P.isPenalizedStepFeasible_zero_iff i _ y).mpr hy)]⟩
/-- Zero-slack penalized instantaneous control yields a globally feasible horizon trajectory. -/
theorem IsPenalizedInstControlRun.isHorizonFeasible_of_zero {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ} {x0 : X} {xHat : ℕ → X}
    {sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (h : P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat)
    (hs0 : ∀ i ∈ Finset.Icc 1 P.nSteps, sHat i = 0) : P.IsHorizonFeasible x0 xHat :=
  (h.isInstControlRun_of_zero hs0).isHorizonFeasible
end ZeroSlack
section L1Envelope
variable {X ιCE ιCI ιDE ιDI : Type*} [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]
/-- **Weighted $\ell_1$ constraint violation** at step $i$. -/
def stepWeightedL1Violation (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ) (wDI : ιDI → ℝ)
    (i : ℕ) (xPrev xCurr : X) : ℝ :=
  (∑ k, wCE k * |P.coupEq i xCurr xPrev k|) + (∑ k, wCI k * max 0 (-P.coupIneq i xCurr xPrev k)) +
    (∑ k, wDE k * |P.stageEq i xCurr k|) + ∑ k, wDI k * max 0 (-P.stageIneq i xCurr k)
/-- **Exact symmetric $\ell_1$-violation envelope** at `minimalStepSlacks`. -/
theorem stepWeightedL1Penalty_symm_minimalStepSlacks (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ) (wDI : ιDI → ℝ) (i : ℕ) (xPrev xCurr : X) :
    stepWeightedL1Penalty (SlackWeights.symm wCE wCI wDE wDI) (P.minimalStepSlacks i xPrev xCurr) =
      P.stepWeightedL1Violation wCE wCI wDE wDI i xPrev xCurr := by
  rw [stepWeightedL1Penalty_def]
  simp only [SlackWeights.symm_wCEPos, SlackWeights.symm_wCENeg, SlackWeights.symm_wCIPos,
    SlackWeights.symm_wDEPos, SlackWeights.symm_wDENeg, SlackWeights.symm_wDIPos,
    minimalStepSlacks_sCEPos, minimalStepSlacks_sCENeg, minimalStepSlacks_sCIPos,
    minimalStepSlacks_sDEPos, minimalStepSlacks_sDENeg, minimalStepSlacks_sDIPos]
  dsimp only [stepWeightedL1Violation]
  have := sum_pos_neg_abs wCE (P.coupEq i xCurr xPrev); have :=
    sum_pos_neg_abs wDE (P.stageEq i xCurr)
  simp only [max_comm _ (0 : ℝ)] at *; linarith
/-- **Exact bridge to `Optimization.l1Violation`** at unit diagonal weights `SlackWeights.unit`. -/
theorem stepWeightedL1Penalty_unit_minimalStepSlacks_eq_l1Violation
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X) :
    stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev xCurr) =
      Optimization.l1Violation (P.stepNonlinearProgram i xPrev).eqCon
        (fun j y ↦ -(P.stepNonlinearProgram i xPrev).ineqCon j y) xCurr := by
  rw [SlackWeights.unit_eq_const, SlackWeights.const_eq_symm,
    P.stepWeightedL1Penalty_symm_minimalStepSlacks, Optimization.l1Violation_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  dsimp only [stepWeightedL1Violation, stepNonlinearProgram, Sum.elim_inl, Sum.elim_inr]
  simp only [one_mul, max_comm (0 : ℝ)]; ring
/-- Exact bridge to `Optimization.l1Merit` at uniform diagonal weights `SlackWeights.const ρ`. -/
theorem stepObj_add_const_minimalStepSlacks_eq_l1Merit
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) (ρ : ℝ) (i : ℕ) (xPrev xCurr : X) :
    P.stepObj i xCurr xPrev +
        stepWeightedL1Penalty (SlackWeights.const ρ) (P.minimalStepSlacks i xPrev xCurr) =
      Optimization.l1Merit (P.stepNonlinearProgram i xPrev).obj
        (P.stepNonlinearProgram i xPrev).eqCon
        (fun j y ↦ -(P.stepNonlinearProgram i xPrev).ineqCon j y) ρ xCurr := by
  rw [stepWeightedL1Penalty_const_eq, P.stepWeightedL1Penalty_unit_minimalStepSlacks_eq_l1Violation,
    Optimization.l1Merit_apply, stepNonlinearProgram_obj]

/-! ### 3. Weight Escalation and Feasibility Characterization -/

/-- **Strict weight-escalation increase on violated constraints**. -/
theorem penalizedStepObj_lt_of_violated_weight_lt (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    {W₁ W₂ : SlackWeights ιCE ιCI ιDE ιDI} (hW : W₁ ≤ W₂) {i : ℕ} {xPrev xCurr : X}
    {s : StepSlacks ιCE ιCI ιDE ιDI} (hs : P.IsPenalizedStepFeasible i xPrev xCurr s)
    (hViol :
      (∃ k, P.coupEq i xCurr xPrev k < 0 ∧ W₁.wCEPos k < W₂.wCEPos k) ∨
      (∃ k, 0 < P.coupEq i xCurr xPrev k ∧ W₁.wCENeg k < W₂.wCENeg k) ∨
      (∃ k, P.coupIneq i xCurr xPrev k < 0 ∧ W₁.wCIPos k < W₂.wCIPos k) ∨
      (∃ k, P.stageEq i xCurr k < 0 ∧ W₁.wDEPos k < W₂.wDEPos k) ∨
      (∃ k, 0 < P.stageEq i xCurr k ∧ W₁.wDENeg k < W₂.wDENeg k) ∨
      (∃ k, P.stageIneq i xCurr k < 0 ∧ W₁.wDIPos k < W₂.wDIPos k)) :
    P.stepObj i xCurr xPrev + stepWeightedL1Penalty W₁ s <
      P.stepObj i xCurr xPrev + stepWeightedL1Penalty W₂ s := by
  suffices hlt : stepWeightedL1Penalty W₁ s < stepWeightedL1Penalty W₂ s by linarith
  have hW' := SlackWeights.le_iff.mp hW
  have hsnn := StepSlacks.isNonneg_iff.mp (isPenalizedStepFeasible_iff.mp hs).1
  have hmin := StepSlacks.le_iff.mp (P.minimalStepSlacks_le_of_isPenalizedStepFeasible hs)
  have := block_sum_le hW'.1 hsnn.1; have := block_sum_le hW'.2.1 hsnn.2.1
  have := block_sum_le hW'.2.2.1 hsnn.2.2.1; have := block_sum_le hW'.2.2.2.1 hsnn.2.2.2.1
  have := block_sum_le hW'.2.2.2.2.1 hsnn.2.2.2.2.1; have :=
    block_sum_le hW'.2.2.2.2.2 hsnn.2.2.2.2.2
  rw [stepWeightedL1Penalty_def, stepWeightedL1Penalty_def]
  rcases hViol with ⟨k, hk, hw⟩ | ⟨k, hk, hw⟩ | ⟨k, hk, hw⟩ |
      ⟨k, hk, hw⟩ | ⟨k, hk, hw⟩ | ⟨k, hk, hw⟩
  · linarith [block_sum_lt hW'.1 hsnn.1 (lt_of_lt_of_le (by simp [hk]) (hmin.1 k)) hw]
  · linarith [block_sum_lt hW'.2.1 hsnn.2.1 (lt_of_lt_of_le (by simp [hk]) (hmin.2.1 k)) hw]
  · linarith [block_sum_lt hW'.2.2.1 hsnn.2.2.1 (lt_of_lt_of_le (by simp [hk]) (hmin.2.2.1 k)) hw]
  · linarith [block_sum_lt hW'.2.2.2.1 hsnn.2.2.2.1
      (lt_of_lt_of_le (by simp [hk]) (hmin.2.2.2.1 k)) hw]
  · linarith [block_sum_lt hW'.2.2.2.2.1 hsnn.2.2.2.2.1
      (lt_of_lt_of_le (by simp [hk]) (hmin.2.2.2.2.1 k)) hw]
  · linarith [block_sum_lt hW'.2.2.2.2.2 hsnn.2.2.2.2.2
      (lt_of_lt_of_le (by simp [hk]) (hmin.2.2.2.2.2 k)) hw]

/-- **Finite weight-escalation elimination of infeasible candidates**. -/
theorem exists_weight_threshold_eliminates_infeasible (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    {i : ℕ} {xPrev xFeas xInfeas : X}
    (hFeas : P.IsStepFeasible i xPrev xFeas) (hInfeas : ¬ P.IsStepFeasible i xPrev xInfeas) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ), ρ₀ ≤ ρ → ∀ (W : SlackWeights ιCE ιCI ιDE ιDI),
      SlackWeights.const ρ ≤ W → ∀ s : StepSlacks ιCE ιCI ιDE ιDI,
        ¬ P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xInfeas s := by
  set v := stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev xInfeas)
  have hv_pos : 0 < v := lt_of_le_of_ne
    (stepWeightedL1Penalty_nonneg SlackWeights.unit_isPos.isNonneg
      (P.minimalStepSlacks_isNonneg i xPrev xInfeas))
    fun hv0 ↦ hInfeas ((P.minimalStepSlacks_eq_zero_iff i xPrev xInfeas).mp
      ((stepWeightedL1Penalty_eq_zero_iff SlackWeights.unit_isPos
        (P.minimalStepSlacks_isNonneg i xPrev xInfeas)).mp hv0.symm))
  refine ⟨max 1 ((|P.stepObj i xFeas xPrev - P.stepObj i xInfeas xPrev| + 1) / v),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ρ hρ W hW s hOpt ↦ ?_⟩
  rw [isPenalizedStepOptimal_iff] at hOpt
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hρ
  have hpen_ge : ρ * v ≤ stepWeightedL1Penalty W s := by
    have h1 := P.stepWeightedL1Penalty_minimalStepSlacks_le
      (SlackWeights.const_isPos hρ_pos).isNonneg hOpt.1
    rw [stepWeightedL1Penalty_const_eq] at h1
    exact h1.trans (stepWeightedL1Penalty_mono_weights hW (isPenalizedStepFeasible_iff.mp hOpt.1).1)
  have hgap := (div_le_iff₀ hv_pos).mp ((le_max_right _ _).trans hρ)
  have hcmp := hOpt.2 xFeas 0 ((P.isPenalizedStepFeasible_zero_iff i xPrev xFeas).mpr hFeas)
  rw [stepWeightedL1Penalty_zero] at hcmp
  linarith [le_abs_self (P.stepObj i xFeas xPrev - P.stepObj i xInfeas xPrev)]

/-- Zero-penalty characterization of horizon feasibility in penalized instantaneous control. -/
theorem isHorizonFeasible_iff_weightedL1SlackPenalty_eq_zero
    {P : HorizonNLP X ιCE ιCI ιDE ιDI} {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI}
    (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsPos) {x0 : X} {xHat : ℕ → X}
    {sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hRun : P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xHat sHat) :
    P.IsHorizonFeasible x0 xHat ↔ weightedL1SlackPenalty P.nSteps W sHat = 0 := by
  have hRun' := isPenalizedInstControlRun_iff.mp hRun
  have hs_nn : ∀ i ∈ Finset.Icc 1 P.nSteps, (sHat i).IsNonneg := fun i hi ↦
    (isPenalizedStepFeasible_iff.mp (isPenalizedStepOptimal_iff.mp (hRun'.2 i hi)).1).1
  rw [weightedL1SlackPenalty_eq_zero_iff hW hs_nn]
  refine ⟨fun hFeas i hi ↦ ?_, hRun.isHorizonFeasible_of_zero⟩
  have := (isPenalizedStepOptimal_iff.mp (hRun'.2 i hi)).2 (xHat i) 0
    ((P.isPenalizedStepFeasible_zero_iff i _ _).mpr ((isHorizonFeasible_iff.mp hFeas).2 i hi))
  exact (stepWeightedL1Penalty_eq_zero_iff (hW i hi) (hs_nn i hi)).mp (le_antisymm
    (by rw [stepWeightedL1Penalty_zero] at this; linarith)
    (stepWeightedL1Penalty_nonneg (hW i hi).isNonneg (hs_nn i hi)))

end L1Envelope

/-! ### 4. Exact $\ell_1$-Penalty Zero-Slack and Threshold Equivalences -/

section ExactL1
variable {X ιCE ιCI ιDE ιDI : Type*} (P : HorizonNLP X ιCE ιCI ιDE ιDI)
  [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]

private lemma step_unit_pen_le {W : SlackWeights ιCE ιCI ιDE ιDI} {ρ : ℝ} (hρ : 0 < ρ)
    (hW : SlackWeights.const ρ ≤ W) {i : ℕ} {xPrev y : X} {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hs : P.IsPenalizedStepFeasible i xPrev y s) :
    ρ * stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev y) ≤
      stepWeightedL1Penalty W s := by
  rw [← stepWeightedL1Penalty_const_eq]
  exact (P.stepWeightedL1Penalty_minimalStepSlacks_le (SlackWeights.const_isPos hρ).isNonneg
    hs).trans (stepWeightedL1Penalty_mono_weights hW (isPenalizedStepFeasible_iff.mp hs).1)
private lemma horizon_unit_pen_le {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} {ρ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, SlackWeights.const ρ ≤ W i) {x0 : X} {y : ℕ → X}
    {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI} (hs : P.IsPenalizedHorizonFeasible x0 y s) :
    ρ * weightedL1SlackPenalty P.nSteps (fun _ ↦ SlackWeights.unit)
        (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) ≤
      weightedL1SlackPenalty P.nSteps W s := by
  have : weightedL1SlackPenalty P.nSteps (fun _ ↦ SlackWeights.const ρ)
      (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) =
      ρ * weightedL1SlackPenalty P.nSteps (fun _ ↦ SlackWeights.unit)
        (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) := by
    rw [weightedL1SlackPenalty_def, weightedL1SlackPenalty_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ stepWeightedL1Penalty_const_eq ρ _
  linarith [P.weightedL1SlackPenalty_minimalStepSlacks_le
    (fun _ _ ↦ (SlackWeights.const_isPos hρ).isNonneg) hs,
    weightedL1SlackPenalty_mono_weights hW fun i hi ↦
      (isPenalizedStepFeasible_iff.mp ((isPenalizedHorizonFeasible_iff.mp hs).2 i hi)).1]
/-- **Exact single-step zero-slack optimality equivalence** under positive weights `W`. -/
theorem isStepOptimal_iff_s_eq_zero_of_isPenalizedStepOptimal
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsPos) {i : ℕ} {xPrev xCurr : X}
    {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hOpt : P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s) :
    P.IsStepOptimal i xPrev xCurr ↔ s = 0 := by
  have hOpt' := isPenalizedStepOptimal_iff.mp hOpt
  have hsnn := (isPenalizedStepFeasible_iff.mp hOpt'.1).1
  rw [isStepOptimal_iff]; refine ⟨fun hStep ↦ ?_, fun hs0 ↦ ?_⟩
  · have := hOpt'.2 xCurr 0 ((P.isPenalizedStepFeasible_zero_iff i xPrev xCurr).mpr hStep.1)
    exact (stepWeightedL1Penalty_eq_zero_iff hW hsnn).mp (le_antisymm
      (by rw [stepWeightedL1Penalty_zero] at this; linarith)
      (stepWeightedL1Penalty_nonneg hW.isNonneg hsnn))
  · subst hs0; exact ⟨(P.isPenalizedStepFeasible_zero_iff i xPrev xCurr).mp hOpt'.1, fun y hy ↦ by
      linarith [hOpt'.2 y 0 ((P.isPenalizedStepFeasible_zero_iff i xPrev y).mpr hy),
        stepWeightedL1Penalty_zero W]⟩
/-- **Exact single-step zero-penalty optimality equivalence** under positive weights `W`. -/
theorem isStepOptimal_iff_stepWeightedL1Penalty_eq_zero_of_isPenalizedStepOptimal
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsPos) {i : ℕ} {xPrev xCurr : X}
    {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hOpt : P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s) :
    P.IsStepOptimal i xPrev xCurr ↔ stepWeightedL1Penalty W s = 0 := by
  rw [P.isStepOptimal_iff_s_eq_zero_of_isPenalizedStepOptimal hW hOpt,
    stepWeightedL1Penalty_eq_zero_iff hW
      (isPenalizedStepFeasible_iff.mp (isPenalizedStepOptimal_iff.mp hOpt).1).1]
/-- **Exact instantaneous-control zero-slack equivalence** under positive weights `W`. -/
theorem isInstControlRun_iff_sHat_eq_zero_of_isPenalizedInstControlRun
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsPos)
    {x0 : X} {xHat : ℕ → X} {sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hRun : P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xHat sHat) :
    P.IsInstControlRun x0 xHat ↔ ∀ i ∈ Finset.Icc 1 P.nSteps, sHat i = 0 :=
  ⟨fun h i hi ↦ (P.isStepOptimal_iff_s_eq_zero_of_isPenalizedStepOptimal (hW i hi)
      ((isPenalizedInstControlRun_iff.mp hRun).2 i hi)).mp ((isInstControlRun_iff.mp h).2 i hi),
    hRun.isInstControlRun_of_zero⟩
/-- **Exact full-horizon zero-slack optimality equivalence** under positive weights `W`. -/
theorem isHorizonOptimal_iff_sStar_eq_zero_of_isPenalizedHorizonOptimal
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsPos)
    {x0 : X} {xStar : ℕ → X} {sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hOpt : P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar) :
    P.IsHorizonOptimal x0 xStar ↔ ∀ i ∈ Finset.Icc 1 P.nSteps, sStar i = 0 := by
  refine ⟨fun hHor ↦ ?_, fun hs0 ↦
    (P.isHorizonOptimal_of_penalized_zero_on_Icc (weightedL1SlackPenalty_zero P.nSteps W)
      (fun _ hs ↦ weightedL1SlackPenalty_nonneg (fun i hi ↦ (hW i hi).isNonneg) hs) hOpt hs0).1⟩
  have hOpt' := isPenalizedHorizonOptimal_iff.mp hOpt
  have := hOpt'.2 xStar 0
    ((P.isPenalizedHorizonFeasible_zero_iff x0 xStar).mpr (isHorizonOptimal_iff.mp hHor).1)
  have hs_nn : ∀ i ∈ Finset.Icc 1 P.nSteps, (sStar i).IsNonneg := fun i hi ↦
    (isPenalizedStepFeasible_iff.mp ((isPenalizedHorizonFeasible_iff.mp hOpt'.1).2 i hi)).1
  exact (weightedL1SlackPenalty_eq_zero_iff (nSteps := P.nSteps) hW hs_nn).mp (le_antisymm
    (by rw [penalizedObj_def, penalizedObj_def, weightedL1SlackPenalty_zero] at this; linarith)
    (weightedL1SlackPenalty_nonneg (nSteps := P.nSteps) (fun i hi ↦ (hW i hi).isNonneg) hs_nn))
/-- **Exact full-horizon zero-penalty optimality equivalence** under positive weights `W`. -/
theorem isHorizonOptimal_iff_weightedL1SlackPenalty_eq_zero_of_isPenalizedHorizonOptimal
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsPos)
    {x0 : X} {xStar : ℕ → X} {sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hOpt : P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar) :
    P.IsHorizonOptimal x0 xStar ↔ weightedL1SlackPenalty P.nSteps W sStar = 0 := by
  rw [P.isHorizonOptimal_iff_sStar_eq_zero_of_isPenalizedHorizonOptimal hW hOpt,
    weightedL1SlackPenalty_eq_zero_iff hW fun i hi ↦ (isPenalizedStepFeasible_iff.mp
      ((isPenalizedHorizonFeasible_iff.mp (isPenalizedHorizonOptimal_iff.mp hOpt).1).2 i hi)).1]
/-- **Exact unconstrained nonsmooth $\ell_1$-merit equivalence (single step)**. -/
theorem isPenalizedStepOptimal_weightedL1_iff
    {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsPos) {i : ℕ} {xPrev xCurr : X}
    {s : StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s ↔
      s = P.minimalStepSlacks i xPrev xCurr ∧
        ∀ y, P.stepObj i xCurr xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev xCurr) ≤
          P.stepObj i y xPrev + stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev y) := by
  rw [isPenalizedStepOptimal_iff]; refine ⟨fun hOpt ↦ ?_, fun ⟨hs, hMin⟩ ↦ ?_⟩
  · have hle1 := hOpt.2 xCurr (P.minimalStepSlacks i xPrev xCurr)
      (P.isPenalizedStepFeasible_minimalStepSlacks i xPrev xCurr)
    have hs_eq := P.eq_minimalStepSlacks_of_penalty_eq hW hOpt.1 (by
      linarith [P.stepWeightedL1Penalty_minimalStepSlacks_le hW.isNonneg hOpt.1])
    refine ⟨hs_eq, fun y ↦ ?_⟩
    have := hOpt.2 y (P.minimalStepSlacks i xPrev y)
      (P.isPenalizedStepFeasible_minimalStepSlacks i xPrev y)
    rwa [hs_eq] at this
  · rw [hs]; refine ⟨P.isPenalizedStepFeasible_minimalStepSlacks i xPrev xCurr, fun y _ hs' ↦ ?_⟩
    linarith [hMin y, P.stepWeightedL1Penalty_minimalStepSlacks_le hW.isNonneg hs']
/-- **Exact bridge from `IsPenalizedStepOptimal` at `ρ > 0` to `IsMinOn (l1Merit ...)`**. -/
theorem isPenalizedStepOptimal_const_iff_isMinOn_l1Merit
    {ρ : ℝ} (hρ : 0 < ρ) {i : ℕ} {xPrev xCurr : X} {s : StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedStepOptimal (stepWeightedL1Penalty (SlackWeights.const ρ)) i xPrev xCurr s ↔
      s = P.minimalStepSlacks i xPrev xCurr ∧
        IsMinOn (Optimization.l1Merit (P.stepNonlinearProgram i xPrev).obj
          (P.stepNonlinearProgram i xPrev).eqCon
          (fun j y ↦ -(P.stepNonlinearProgram i xPrev).ineqCon j y) ρ) Set.univ xCurr := by
  rw [P.isPenalizedStepOptimal_weightedL1_iff (SlackWeights.const_isPos hρ)]
  refine and_congr_right' ⟨fun h y _ ↦ ?_, fun h y ↦ ?_⟩
  · have := h y; rwa [P.stepObj_add_const_minimalStepSlacks_eq_l1Merit,
      P.stepObj_add_const_minimalStepSlacks_eq_l1Merit] at this
  · have := h (Set.mem_univ y); rwa [P.stepObj_add_const_minimalStepSlacks_eq_l1Merit,
      P.stepObj_add_const_minimalStepSlacks_eq_l1Merit]

/-- **Exact unconstrained nonsmooth $\ell_1$-merit equivalence (full horizon)**. -/
theorem isPenalizedHorizonOptimal_weightedL1_iff
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsPos)
    {x0 : X} {xStar : ℕ → X} {sStar : ℕ → StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar sStar ↔
      xStar 0 = x0 ∧
        (∀ i ∈ Finset.Icc 1 P.nSteps, sStar i = P.minimalStepSlacks i (xStar (i - 1)) (xStar i)) ∧
        ∀ y : ℕ → X, y 0 = x0 →
          P.penalizedObj (weightedL1SlackPenalty P.nSteps W) xStar
            (fun i ↦ P.minimalStepSlacks i (xStar (i - 1)) (xStar i)) ≤
          P.penalizedObj (weightedL1SlackPenalty P.nSteps W) y
            (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i)) := by
  let sMin := fun i ↦ P.minimalStepSlacks i (xStar (i - 1)) (xStar i)
  rw [isPenalizedHorizonOptimal_iff]; refine ⟨fun hOpt ↦ ?_, fun ⟨hx0, hsEq, hMin⟩ ↦ ?_⟩
  · have h1 := isPenalizedHorizonFeasible_iff.mp hOpt.1
    have hcmp := hOpt.2 xStar sMin (isPenalizedHorizonFeasible_iff.mpr
      ⟨h1.1, fun i _ ↦ P.isPenalizedStepFeasible_minimalStepSlacks i _ _⟩)
    have hsum : weightedL1SlackPenalty P.nSteps W sMin = weightedL1SlackPenalty P.nSteps W sStar :=
      le_antisymm (P.weightedL1SlackPenalty_minimalStepSlacks_le (fun i hi ↦ (hW i hi).isNonneg)
        hOpt.1) (by rw [penalizedObj_def, penalizedObj_def] at hcmp; linarith)
    rw [weightedL1SlackPenalty_def, weightedL1SlackPenalty_def] at hsum
    have hsEq : ∀ i ∈ Finset.Icc 1 P.nSteps, sStar i = sMin i := fun i hi ↦
      P.eq_minimalStepSlacks_of_penalty_eq (hW i hi) (h1.2 i hi) ((Finset.sum_eq_sum_iff_of_le
        fun j hj ↦ P.stepWeightedL1Penalty_minimalStepSlacks_le (hW j hj).isNonneg (h1.2 j hj)).mp
        hsum i hi).symm
    refine ⟨h1.1, hsEq, fun y hy0 ↦ ?_⟩
    have := hOpt.2 y (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i))
      (isPenalizedHorizonFeasible_iff.mpr
        ⟨hy0, fun i _ ↦ P.isPenalizedStepFeasible_minimalStepSlacks i _ _⟩)
    rw [penalizedObj_def, penalizedObj_def, weightedL1SlackPenalty_def, weightedL1SlackPenalty_def]
      at this ⊢
    rwa [Finset.sum_congr rfl fun i hi ↦ by rw [hsEq i hi]] at this
  · refine ⟨isPenalizedHorizonFeasible_iff.mpr ⟨hx0, fun i hi ↦ by
      rw [hsEq i hi]; exact P.isPenalizedStepFeasible_minimalStepSlacks i _ _⟩, fun y _ hs' ↦ ?_⟩
    have h1 := hMin y (isPenalizedHorizonFeasible_iff.mp hs').1
    have hcongr : weightedL1SlackPenalty P.nSteps W sStar =
        weightedL1SlackPenalty P.nSteps W
          (fun i ↦ P.minimalStepSlacks i (xStar (i - 1)) (xStar i)) := by
      rw [weightedL1SlackPenalty_def, weightedL1SlackPenalty_def]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hsEq i hi]
    rw [penalizedObj_def, penalizedObj_def, hcongr]
    rw [penalizedObj_def, penalizedObj_def] at h1
    linarith [P.weightedL1SlackPenalty_minimalStepSlacks_le (fun i hi ↦ (hW i hi).isNonneg) hs']

/-- **Exact single-step $\ell_1$-penalty threshold equivalence** above penalty bound `ρ₀`. -/
theorem isPenalizedStepOptimal_iff_isStepOptimal_and_zero_of_penaltyBound
    {W : SlackWeights ιCE ιCI ιDE ιDI} {ρ₀ ρ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ)
    (hW : SlackWeights.const ρ ≤ W) {i : ℕ} {xPrev xCurr : X} {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hBound : ∀ y : X, ∃ z : X, P.IsStepFeasible i xPrev z ∧
      P.stepObj i z xPrev - P.stepObj i y xPrev ≤
        ρ₀ * stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev y)) :
    P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s ↔
      P.IsStepOptimal i xPrev xCurr ∧ s = 0 := by
  have hWpos : W.IsPos := SlackWeights.IsPos.of_const_le hρ hW
  refine ⟨fun hOpt ↦ ?_, fun ⟨hStep, hs0⟩ ↦ ?_⟩
  · suffices hs : s = 0 from
      ⟨(P.isStepOptimal_iff_s_eq_zero_of_isPenalizedStepOptimal hWpos hOpt).mpr hs, hs⟩
    have hOpt' := isPenalizedStepOptimal_iff.mp hOpt
    have hsnn := (isPenalizedStepFeasible_iff.mp hOpt'.1).1
    obtain ⟨z, hzFeas, hzBnd⟩ := hBound xCurr
    have hcmp := hOpt'.2 z 0 ((P.isPenalizedStepFeasible_zero_iff i xPrev z).mpr hzFeas)
    rw [stepWeightedL1Penalty_zero] at hcmp
    have hv0 : stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev xCurr) = 0 :=
      le_antisymm (by nlinarith [P.step_unit_pen_le hρ hW hOpt'.1])
        (stepWeightedL1Penalty_nonneg SlackWeights.unit_isPos.isNonneg
          (P.minimalStepSlacks_isNonneg i xPrev xCurr))
    have := hOpt'.2 xCurr 0 ((P.isPenalizedStepFeasible_zero_iff i xPrev xCurr).mpr
      ((P.minimalStepSlacks_eq_zero_iff i xPrev xCurr).mp ((stepWeightedL1Penalty_eq_zero_iff
        SlackWeights.unit_isPos (P.minimalStepSlacks_isNonneg i xPrev xCurr)).mp hv0)))
    exact (stepWeightedL1Penalty_eq_zero_iff hWpos hsnn).mp (le_antisymm
      (by rw [stepWeightedL1Penalty_zero] at this; linarith)
      (stepWeightedL1Penalty_nonneg hWpos.isNonneg hsnn))
  · rw [hs0, isPenalizedStepOptimal_iff]; have hStep' := isStepOptimal_iff.mp hStep
    refine ⟨(P.isPenalizedStepFeasible_zero_iff i xPrev xCurr).mpr hStep'.1, fun y s' hs' ↦ ?_⟩
    obtain ⟨z, hzFeas, hzBnd⟩ := hBound y; rw [stepWeightedL1Penalty_zero]
    have hv_nn := stepWeightedL1Penalty_nonneg SlackWeights.unit_isPos.isNonneg
      (P.minimalStepSlacks_isNonneg i xPrev y)
    nlinarith [P.step_unit_pen_le hρ hW hs', hStep'.2 z hzFeas]

/-- **Exact single-step $\ell_1$-penalty threshold equivalence** from metric error bound. -/
theorem isPenalizedStepOptimal_iff_isStepOptimal_and_zero_of_errorBound [PseudoMetricSpace X]
    {W : SlackWeights ιCE ιCI ιDE ιDI} {L C ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ) (hLC : L * C < ρ)
    (hW : SlackWeights.const ρ ≤ W) {i : ℕ} {xPrev xCurr : X} {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hLip : ∀ y z : X, P.stepObj i z xPrev - P.stepObj i y xPrev ≤ L * dist y z)
    (hErr : ∀ y : X, ∃ z : X, P.IsStepFeasible i xPrev z ∧
      dist y z ≤ C * stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev y)) :
    P.IsPenalizedStepOptimal (stepWeightedL1Penalty W) i xPrev xCurr s ↔
      P.IsStepOptimal i xPrev xCurr ∧ s = 0 :=
  P.isPenalizedStepOptimal_iff_isStepOptimal_and_zero_of_penaltyBound hρ hLC hW fun y ↦
    let ⟨z, hz, hd⟩ := hErr y
    ⟨z, hz, (hLip y z).trans ((mul_le_mul_of_nonneg_left hd hL).trans_eq (mul_assoc L C _).symm)⟩

/-- **Exact full-horizon $\ell_1$-penalty threshold equivalence** above penalty bound `ρ₀`. -/
theorem isPenalizedHorizonOptimal_iff_isHorizonOptimal_and_zero_of_penaltyBound
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} {ρ₀ ρ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ)
    (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, SlackWeights.const ρ ≤ W i)
    {x0 : X} {xCurr : ℕ → X} {sCurr : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hBound : ∀ y : ℕ → X, y 0 = x0 → ∃ z : ℕ → X, P.IsHorizonFeasible x0 z ∧
      P.totalObj z - P.totalObj y ≤ ρ₀ * weightedL1SlackPenalty P.nSteps
        (fun _ ↦ SlackWeights.unit) (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i))) :
    P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xCurr sCurr ↔
      P.IsHorizonOptimal x0 xCurr ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, sCurr i = 0 := by
  have hWpos : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsPos :=
    fun i hi ↦ SlackWeights.IsPos.of_const_le hρ (hW i hi)
  refine ⟨fun hOpt ↦ ?_, fun ⟨hHor, hs0⟩ ↦ ?_⟩
  · suffices hs : ∀ i ∈ Finset.Icc 1 P.nSteps, sCurr i = 0 from
      ⟨(P.isHorizonOptimal_iff_sStar_eq_zero_of_isPenalizedHorizonOptimal hWpos hOpt).mpr hs, hs⟩
    have hOpt' := isPenalizedHorizonOptimal_iff.mp hOpt
    have hFeas' := isPenalizedHorizonFeasible_iff.mp hOpt'.1
    obtain ⟨z, hzFeas, hzBnd⟩ := hBound xCurr hFeas'.1
    have hcmp := hOpt'.2 z 0 ((P.isPenalizedHorizonFeasible_zero_iff x0 z).mpr hzFeas)
    rw [penalizedObj_def, penalizedObj_def, weightedL1SlackPenalty_zero] at hcmp
    have hv0 : weightedL1SlackPenalty P.nSteps (fun _ ↦ SlackWeights.unit)
        (fun i ↦ P.minimalStepSlacks i (xCurr (i - 1)) (xCurr i)) = 0 :=
      le_antisymm (by nlinarith [P.horizon_unit_pen_le hρ hW hOpt'.1])
        (weightedL1SlackPenalty_nonneg (nSteps := P.nSteps)
          (fun _ _ ↦ SlackWeights.unit_isPos.isNonneg)
          (fun i _ ↦ P.minimalStepSlacks_isNonneg i _ _))
    have := hOpt'.2 xCurr 0 ((P.isPenalizedHorizonFeasible_zero_iff x0 xCurr).mpr
      (isHorizonFeasible_iff.mpr ⟨hFeas'.1, fun i hi ↦ (P.minimalStepSlacks_eq_zero_iff i _ _).mp
        ((weightedL1SlackPenalty_eq_zero_iff (nSteps := P.nSteps)
          (fun _ _ ↦ SlackWeights.unit_isPos)
          (fun j _ ↦ P.minimalStepSlacks_isNonneg j _ _)).mp hv0 i hi)⟩))
    have hs_nn : ∀ i ∈ Finset.Icc 1 P.nSteps, (sCurr i).IsNonneg := fun i hi ↦
      (isPenalizedStepFeasible_iff.mp (hFeas'.2 i hi)).1
    exact (weightedL1SlackPenalty_eq_zero_iff (nSteps := P.nSteps) hWpos hs_nn).mp (le_antisymm
      (by rw [penalizedObj_def, penalizedObj_def, weightedL1SlackPenalty_zero] at this; linarith)
      (weightedL1SlackPenalty_nonneg (nSteps := P.nSteps) (fun i hi ↦ (hWpos i hi).isNonneg) hs_nn))
  · have hHor' := isHorizonOptimal_iff.mp hHor; have hHF' := isHorizonFeasible_iff.mp hHor'.1
    refine isPenalizedHorizonOptimal_iff.mpr ⟨isPenalizedHorizonFeasible_iff.mpr ⟨hHF'.1, fun i hi ↦
      by rw [hs0 i hi]; exact (P.isPenalizedStepFeasible_zero_iff i _ _).mpr (hHF'.2 i hi)⟩,
      fun y s' hs' ↦ ?_⟩
    obtain ⟨z, hzFeas, hzBnd⟩ := hBound y (isPenalizedHorizonFeasible_iff.mp hs').1
    have hpen0 : weightedL1SlackPenalty P.nSteps W sCurr = 0 :=
      (weightedL1SlackPenalty_eq_zero_iff (nSteps := P.nSteps) hWpos
        (fun i hi ↦ by rw [hs0 i hi]; exact StepSlacks.zero_isNonneg)).mpr hs0
    have hv_nn := weightedL1SlackPenalty_nonneg (nSteps := P.nSteps)
      (fun _ _ ↦ SlackWeights.unit_isPos.isNonneg)
      (fun j _ ↦ P.minimalStepSlacks_isNonneg j (y (j - 1)) (y j))
    rw [penalizedObj_def, penalizedObj_def, hpen0]
    nlinarith [P.horizon_unit_pen_le hρ hW hs', hHor'.2 z hzFeas]

/-- **Exact full-horizon $\ell_1$-penalty threshold equivalence** from metric error bound. -/
theorem isPenalizedHorizonOptimal_iff_isHorizonOptimal_and_zero_of_errorBound [PseudoMetricSpace X]
    {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI} {L C ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ) (hLC : L * C < ρ)
    (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, SlackWeights.const ρ ≤ W i)
    {x0 : X} {xCurr : ℕ → X} {sCurr : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hLip : ∀ y z : ℕ → X, y 0 = x0 → z 0 = x0 →
      P.totalObj z - P.totalObj y ≤ L * ∑ i ∈ Finset.Icc 1 P.nSteps, dist (y i) (z i))
    (hErr : ∀ y : ℕ → X, y 0 = x0 → ∃ z : ℕ → X, P.IsHorizonFeasible x0 z ∧
      (∑ i ∈ Finset.Icc 1 P.nSteps, dist (y i) (z i)) ≤ C * weightedL1SlackPenalty P.nSteps
        (fun _ ↦ SlackWeights.unit) (fun i ↦ P.minimalStepSlacks i (y (i - 1)) (y i))) :
    P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xCurr sCurr ↔
      P.IsHorizonOptimal x0 xCurr ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, sCurr i = 0 :=
  P.isPenalizedHorizonOptimal_iff_isHorizonOptimal_and_zero_of_penaltyBound hρ hLC hW fun y hy0 ↦
    let ⟨z, hz, hd⟩ := hErr y hy0
    ⟨z, hz, (hLip y z hy0 (isHorizonFeasible_iff.mp hz).1).trans
      ((mul_le_mul_of_nonneg_left hd hL).trans_eq (mul_assoc L C _).symm)⟩

end ExactL1
end HorizonNLP

/-- Concrete smooth exact $\ell_1$-penalty attainment witness (`ρ₀ = 3`). -/
theorem exists_smooth_exact_l1_penalty_attainment_horizonNLP :
    ∃ (P : HorizonNLP ℝ Empty Empty Empty (Fin 1)) (x0 : ℝ) (xStar : ℕ → ℝ) (ρ₀ : ℝ),
      P.nSteps = 2 ∧ 0 < ρ₀ ∧ (∀ i, ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ P.stepObj i p.1 p.2) ∧
      (∀ i j, ContDiff ℝ ⊤ fun x : ℝ ↦ P.stageIneq i x j) ∧
      (∀ i ∈ Finset.Icc 1 2, ∀ xPrev : ℝ, P.IsStepOptimal i xPrev (xStar i)) ∧
      P.IsInstControlRun x0 xStar ∧ P.IsHorizonOptimal x0 xStar ∧
      ∀ (ρ : ℝ), ρ₀ ≤ ρ → ∀ (W : ℕ → SlackWeights Empty Empty Empty (Fin 1)),
        (∀ i ∈ Finset.Icc 1 2, SlackWeights.const ρ ≤ W i) →
        (∀ i ∈ Finset.Icc 1 2, ∀ xPrev : ℝ,
          P.IsPenalizedStepOptimal (stepWeightedL1Penalty (W i)) i xPrev (xStar i) 0) ∧
        P.IsPenalizedInstControlRun (fun i ↦ stepWeightedL1Penalty (W i)) x0 xStar 0 ∧
        P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 xStar 0 ∧
        (∀ (x : ℕ → ℝ) (s : ℕ → StepSlacks Empty Empty Empty (Fin 1)),
          P.IsPenalizedHorizonOptimal (weightedL1SlackPenalty P.nSteps W) x0 x s →
            P.IsHorizonOptimal x0 x ∧ ∀ i ∈ Finset.Icc 1 2, s i = 0) := by
  let P : HorizonNLP ℝ Empty Empty Empty (Fin 1) :=
    { nSteps := 2, stepObj := fun _ xCurr _ ↦ (xCurr - 1) ^ 2
      coupEq := fun _ _ _ k ↦ k.elim, coupIneq := fun _ _ _ k ↦ k.elim
      stageEq := fun _ _ k ↦ k.elim, stageIneq := fun _ xCurr _ ↦ -xCurr }
  let xStar : ℕ → ℝ := fun _ ↦ 0
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hFeas : ∀ i xPrev y, P.IsStepFeasible i xPrev y ↔ y ≤ 0 :=
    fun _ _ _ ↦ by simp [HorizonNLP.isStepFeasible_iff, P]
  have hStepOpt : ∀ i xPrev, P.IsStepOptimal i xPrev 0 := fun i xPrev ↦
    HorizonNLP.isStepOptimal_iff.mpr ⟨(hFeas i xPrev 0).mpr le_rfl,
      fun y hy ↦ by have := (hFeas i xPrev y).mp hy; dsimp only [P]; nlinarith⟩
  have hUnit : ∀ i xPrev y,
      stepWeightedL1Penalty SlackWeights.unit (P.minimalStepSlacks i xPrev y) = max y 0 :=
    fun _ _ y ↦ by
      simp [stepWeightedL1Penalty_def, P, SlackWeights.unit_eq_const, SlackWeights.const_eq_symm]
  have h1d : ∀ r : ℝ, (min r 0 - 1) ^ 2 - (r - 1) ^ 2 ≤ 2 * max r 0 := fun r ↦ by
    rcases le_total r 0 with hr | hr
    · simp [min_eq_left hr, max_eq_right hr]
    · simp only [min_eq_right hr, max_eq_left hr]; nlinarith
  have hHorOpt : P.IsHorizonOptimal 0 xStar := by
    refine HorizonNLP.isHorizonOptimal_iff.mpr ⟨HorizonNLP.isHorizonFeasible_iff.mpr
      ⟨rfl, fun i _ ↦ (hFeas i _ _).mpr le_rfl⟩, fun y hy ↦ ?_⟩
    have hy' := (HorizonNLP.isHorizonFeasible_iff.mp hy).2
    have := (hFeas 1 _ _).mp (hy' 1 (by decide)); have := (hFeas 2 _ _).mp (hy' 2 (by decide))
    simp only [HorizonNLP.totalObj_def, P, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), xStar]
    nlinarith
  refine ⟨P, 0, xStar, 3, rfl, by norm_num, fun _ ↦ by dsimp [P]; fun_prop,
    fun _ _ ↦ by dsimp [P]; fun_prop, fun i _ xPrev ↦ hStepOpt i xPrev,
    HorizonNLP.isInstControlRun_iff.mpr ⟨rfl, fun i _ ↦ hStepOpt i _⟩, hHorOpt, fun ρ hρ W hW ↦ ?_⟩
  have hStepPen : ∀ i ∈ Finset.Icc 1 2, ∀ xPrev,
      P.IsPenalizedStepOptimal (stepWeightedL1Penalty (W i)) i xPrev (xStar i) 0 :=
    fun i hi xPrev ↦ (P.isPenalizedStepOptimal_iff_isStepOptimal_and_zero_of_penaltyBound
      (by linarith) (by linarith : (2 : ℝ) < ρ) (hW i hi) fun y ↦ ⟨min y 0,
        (hFeas i xPrev _).mpr (min_le_right y 0), by rw [hUnit]; dsimp only [P]; exact h1d y⟩).mpr
      ⟨hStepOpt i xPrev, rfl⟩
  have hEquiv := fun (x : ℕ → ℝ) (s : ℕ → StepSlacks Empty Empty Empty (Fin 1)) ↦
    P.isPenalizedHorizonOptimal_iff_isHorizonOptimal_and_zero_of_penaltyBound (by linarith)
      (by linarith : (2 : ℝ) < ρ) hW (x0 := 0) (xCurr := x) (sCurr := s) fun y hy0 ↦
        ⟨fun i ↦ min (y i) 0, HorizonNLP.isHorizonFeasible_iff.mpr
          ⟨by simp [hy0], fun i _ ↦ (hFeas i _ _).mpr (min_le_right _ 0)⟩, by
          simp only [HorizonNLP.totalObj_def, weightedL1SlackPenalty_def, P, hIcc,
            Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hUnit]
          linarith [h1d (y 1), h1d (y 2)]⟩
  exact ⟨hStepPen, HorizonNLP.isPenalizedInstControlRun_iff.mpr ⟨rfl, fun i hi ↦ hStepPen i hi _⟩,
    (hEquiv xStar 0).mpr ⟨hHorOpt, fun _ _ ↦ rfl⟩, fun x s hOpt ↦ (hEquiv x s).mp hOpt⟩

end Papers.arxiv_1910_06453
