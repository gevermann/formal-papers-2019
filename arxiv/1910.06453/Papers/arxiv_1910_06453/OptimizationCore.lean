module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Multi-Step NLP and Slack-Relaxed Penalty Definitions (`arXiv:1910.06453v2`)

This module defines the core structures and feasibility/optimality predicates for the multi-step
time-discretized nonlinear program, instantaneous control, and slack-relaxed penalty formulations
in Section 5 (`optimization-techniques.tex`, lines 50–202) of Krug, Mehrmann, and Schmidt
(`arXiv:1910.06453v2`):

1. `HorizonNLP`, `HorizonNLP.totalObj`, `HorizonNLP.IsStepFeasible`, `HorizonNLP.IsStepOptimal`,
   `HorizonNLP.IsHorizonFeasible`, `HorizonNLP.IsHorizonOptimal`, `HorizonNLP.IsInstControlRun`,
   and `HorizonNLP.runInstControl`.
2. `StepSlacks`, `SlackWeights`, `stepWeightedL1Penalty`, and `weightedL1SlackPenalty`.
3. `HorizonNLP.IsPenalizedStepFeasible`, `HorizonNLP.IsPenalizedHorizonFeasible`,
   `HorizonNLP.minimalStepSlacks`, `HorizonNLP.penalizedObj`,
   `HorizonNLP.IsPenalizedHorizonOptimal`, `HorizonNLP.IsPenalizedStepOptimal`, and
   `HorizonNLP.IsPenalizedInstControlRun`.

## Source correspondence

- `optimization-techniques.tex`:
  -  (lines 53–66): `HorizonNLP`, `HorizonNLP.totalObj`,
    `HorizonNLP.IsHorizonFeasible`, `HorizonNLP.IsHorizonOptimal`.
  -  (lines 80–93):
    `HorizonNLP.IsStepFeasible`, `HorizonNLP.IsStepOptimal`.
  -  (lines 98–114): `HorizonNLP.IsInstControlRun`,
    `HorizonNLP.runInstControl`.
  -  (lines 141–162): `StepSlacks`,
    `SlackWeights`, `stepWeightedL1Penalty`, `weightedL1SlackPenalty`,
    `HorizonNLP.IsPenalizedStepFeasible`, `HorizonNLP.IsPenalizedHorizonFeasible`,
    `HorizonNLP.minimalStepSlacks`, `HorizonNLP.penalizedObj`,
    `HorizonNLP.IsPenalizedHorizonOptimal`, `HorizonNLP.IsPenalizedStepOptimal`,
    `HorizonNLP.IsPenalizedInstControlRun`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1910_06453

/-! ### 1. Multi-Step Discretized NLP and Instantaneous Control Predicates -/

/-- Multi-step time-discretized nonlinear program over $i \in \{1, \dots, N\}$ with two-step
coupling constraints $c_i^{\mathcal{E}}(x_i, x_{i-1}) = 0$, $c_i^{\mathcal{I}}(x_i, x_{i-1}) \ge 0$
and single-step constraints $d_i^{\mathcal{E}}(x_i) = 0$, $d_i^{\mathcal{I}}(x_i) \ge 0$. -/
@[ext]
structure HorizonNLP (X ιCE ιCI ιDE ιDI : Type*) where
  /-- Number of discretized time intervals $N$. -/
  nSteps : ℕ
  /-- Time-step objective contribution $f_i(x_i, x_{i-1})$ at step $i$. -/
  stepObj : ℕ → X → X → ℝ
  /-- Two-step coupling equality constraint functions $c_i^{\mathcal{E}}(x_i, x_{i-1}) = 0$. -/
  coupEq : ℕ → X → X → ιCE → ℝ
  /-- Two-step coupling inequality constraint functions $c_i^{\mathcal{I}}(x_i, x_{i-1}) \ge 0$. -/
  coupIneq : ℕ → X → X → ιCI → ℝ
  /-- Single-step equality constraint functions $d_i^{\mathcal{E}}(x_i) = 0$. -/
  stageEq : ℕ → X → ιDE → ℝ
  /-- Single-step inequality constraint functions $d_i^{\mathcal{I}}(x_i) \ge 0$. -/
  stageIneq : ℕ → X → ιDI → ℝ

namespace HorizonNLP

section Core
variable {X ιCE ιCI ιDE ιDI : Type*}

/-- Cumulative horizon objective $\sum_{i=1}^N f_i(x_i, x_{i-1})$ of a discretized trajectory. -/
def totalObj (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x : ℕ → X) : ℝ :=
  ∑ i ∈ Finset.Icc 1 P.nSteps, P.stepObj i (x i) (x (i - 1))

lemma totalObj_def (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x : ℕ → X) :
    P.totalObj x = ∑ i ∈ Finset.Icc 1 P.nSteps, P.stepObj i (x i) (x (i - 1)) := by rfl

/-- Single-step feasibility of $x_i$ at step $i$ for fixed prior state $\hat{x}_{i-1}$. -/
def IsStepFeasible (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X) : Prop :=
  (∀ k, P.coupEq i xCurr xPrev k = 0) ∧ (∀ k, 0 ≤ P.coupIneq i xCurr xPrev k) ∧
    (∀ k, P.stageEq i xCurr k = 0) ∧ (∀ k, 0 ≤ P.stageIneq i xCurr k)

@[simp, grind =]
theorem isStepFeasible_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {i : ℕ} {xPrev xCurr : X} :
    P.IsStepFeasible i xPrev xCurr ↔
      (∀ k, P.coupEq i xCurr xPrev k = 0) ∧ (∀ k, 0 ≤ P.coupIneq i xCurr xPrev k) ∧
        (∀ k, P.stageEq i xCurr k = 0) ∧ (∀ k, 0 ≤ P.stageIneq i xCurr k) := by rfl

/-- Global optimality of $x_i$ for the single-step subproblem at step $i$ given $\hat{x}_{i-1}$. -/
def IsStepOptimal (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X) : Prop :=
  P.IsStepFeasible i xPrev xCurr ∧
    ∀ y : X, P.IsStepFeasible i xPrev y → P.stepObj i xCurr xPrev ≤ P.stepObj i y xPrev

@[simp, grind =]
theorem isStepOptimal_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {i : ℕ} {xPrev xCurr : X} :
    P.IsStepOptimal i xPrev xCurr ↔
      P.IsStepFeasible i xPrev xCurr ∧
        ∀ y : X, P.IsStepFeasible i xPrev y → P.stepObj i xCurr xPrev ≤ P.stepObj i y xPrev := by
  rfl

/-- Full-horizon feasibility of $(x_i)_{i=0}^N$ starting from initial state `x0`. -/
def IsHorizonFeasible (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x0 : X) (x : ℕ → X) : Prop :=
  x 0 = x0 ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, P.IsStepFeasible i (x (i - 1)) (x i)

@[simp, grind =]
theorem isHorizonFeasible_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {x0 : X} {x : ℕ → X} :
    P.IsHorizonFeasible x0 x ↔
      x 0 = x0 ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, P.IsStepFeasible i (x (i - 1)) (x i) := by rfl

/-- Global full-horizon optimality of $(x_i)_{i=0}^N$ starting from `x0`. -/
def IsHorizonOptimal (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x0 : X) (x : ℕ → X) : Prop :=
  P.IsHorizonFeasible x0 x ∧
    ∀ y : ℕ → X, P.IsHorizonFeasible x0 y → P.totalObj x ≤ P.totalObj y

@[simp, grind =]
theorem isHorizonOptimal_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {x0 : X} {x : ℕ → X} :
    P.IsHorizonOptimal x0 x ↔
      P.IsHorizonFeasible x0 x ∧
        ∀ y : ℕ → X, P.IsHorizonFeasible x0 y → P.totalObj x ≤ P.totalObj y := by rfl

/-- Relational characterization of an instantaneous-control trajectory $\hat{x}$ starting at
$\hat{x}_0 = x_0$ where each $\hat{x}_i$ solves step $i$ for fixed $\hat{x}_{i-1}$. -/
def IsInstControlRun (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x0 : X) (xHat : ℕ → X) : Prop :=
  xHat 0 = x0 ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, P.IsStepOptimal i (xHat (i - 1)) (xHat i)

@[simp, grind =]
theorem isInstControlRun_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {x0 : X} {xHat : ℕ → X} :
    P.IsInstControlRun x0 xHat ↔
      xHat 0 = x0 ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, P.IsStepOptimal i (xHat (i - 1)) (xHat i) := by
  rfl

/-- Forward time-marching execution of instantaneous control across `nSteps` steps using
`stepSolver`, holding the terminal state constant past `nSteps`. -/
def runInstControl (nSteps : ℕ) (stepSolver : ℕ → X → X) (x0 : X) : ℕ → X
  | 0 => x0
  | i + 1 =>
      let prev := runInstControl nSteps stepSolver x0 i
      if i < nSteps then stepSolver (i + 1) prev else prev

@[simp, grind =]
theorem runInstControl_zero (nSteps : ℕ) (stepSolver : ℕ → X → X) (x0 : X) :
    runInstControl nSteps stepSolver x0 0 = x0 := by rfl

/-- At every active step $i \in \{1, \dots, N\}$, `runInstControl` applies `stepSolver i` to the
preceding iterate. -/
theorem runInstControl_step {nSteps i : ℕ} (hi : i ∈ Finset.Icc 1 nSteps)
    (stepSolver : ℕ → X → X) (x0 : X) :
    runInstControl nSteps stepSolver x0 i =
      stepSolver i (runInstControl nSteps stepSolver x0 (i - 1)) := by
  rcases i with _ | j
  · simp at hi
  · have hj : j < nSteps := by have := Finset.mem_Icc.mp hi; omega
    simp [runInstControl, hj]

/-- If `stepSolver` solves every single-step subproblem to optimality along the trajectory, then
`runInstControl` satisfies `IsInstControlRun`. -/
theorem isInstControlRun_runInstControl (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (stepSolver : ℕ → X → X) (x0 : X)
    (hOpt : ∀ i ∈ Finset.Icc 1 P.nSteps,
      P.IsStepOptimal i (runInstControl P.nSteps stepSolver x0 (i - 1))
        (stepSolver i (runInstControl P.nSteps stepSolver x0 (i - 1)))) :
    P.IsInstControlRun x0 (runInstControl P.nSteps stepSolver x0) :=
  ⟨rfl, fun i hi ↦ by rw [runInstControl_step hi]; exact hOpt i hi⟩

end Core

end HorizonNLP

/-! ### 2. Six-Block Slack Variables, Diagonal Weights, and Slack-Relaxed Predicates -/

/-- Six-block slack variables at step $i$: two-sided equality slacks $(s^+, s^-)$ for coupling and
stage equalities together with one-sided negative-violation slacks for inequalities. -/
@[ext]
structure StepSlacks (ιCE ιCI ιDE ιDI : Type*) where
  /-- Negative-violation slack $s^{\mathcal{E},c,+}$ for coupling equalities. -/
  sCEPos : ιCE → ℝ
  /-- Positive-violation slack $s^{\mathcal{E},c,-}$ for coupling equalities. -/
  sCENeg : ιCE → ℝ
  /-- Negative-violation slack $s^{\mathcal{I},c,+}$ for coupling inequalities. -/
  sCIPos : ιCI → ℝ
  /-- Negative-violation slack $s^{\mathcal{E},d,+}$ for stage equalities. -/
  sDEPos : ιDE → ℝ
  /-- Positive-violation slack $s^{\mathcal{E},d,-}$ for stage equalities. -/
  sDENeg : ιDE → ℝ
  /-- Negative-violation slack $s^{\mathcal{I},d,+}$ for stage inequalities. -/
  sDIPos : ιDI → ℝ

namespace StepSlacks
variable {ιCE ιCI ιDE ιDI : Type*}

/-- Zero slack vector with all six slack components identically zero. -/
instance instZero : Zero (StepSlacks ιCE ιCI ιDE ιDI) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

@[simp, grind =] theorem zero_sCEPos (k : ιCE) :
    (0 : StepSlacks ιCE ιCI ιDE ιDI).sCEPos k = 0 := by rfl
@[simp, grind =] theorem zero_sCENeg (k : ιCE) :
    (0 : StepSlacks ιCE ιCI ιDE ιDI).sCENeg k = 0 := by rfl
@[simp, grind =] theorem zero_sCIPos (k : ιCI) :
    (0 : StepSlacks ιCE ιCI ιDE ιDI).sCIPos k = 0 := by rfl
@[simp, grind =] theorem zero_sDEPos (k : ιDE) :
    (0 : StepSlacks ιCE ιCI ιDE ιDI).sDEPos k = 0 := by rfl
@[simp, grind =] theorem zero_sDENeg (k : ιDE) :
    (0 : StepSlacks ιCE ιCI ιDE ιDI).sDENeg k = 0 := by rfl
@[simp, grind =] theorem zero_sDIPos (k : ιDI) :
    (0 : StepSlacks ιCE ιCI ιDE ιDI).sDIPos k = 0 := by rfl

/-- Componentwise partial order on `StepSlacks`. -/
instance instLE : LE (StepSlacks ιCE ιCI ιDE ιDI) where
  le s₁ s₂ :=
    (∀ k, s₁.sCEPos k ≤ s₂.sCEPos k) ∧ (∀ k, s₁.sCENeg k ≤ s₂.sCENeg k) ∧
      (∀ k, s₁.sCIPos k ≤ s₂.sCIPos k) ∧ (∀ k, s₁.sDEPos k ≤ s₂.sDEPos k) ∧
      (∀ k, s₁.sDENeg k ≤ s₂.sDENeg k) ∧ (∀ k, s₁.sDIPos k ≤ s₂.sDIPos k)

@[simp, grind =]
theorem le_iff {s₁ s₂ : StepSlacks ιCE ιCI ιDE ιDI} :
    s₁ ≤ s₂ ↔
      (∀ k, s₁.sCEPos k ≤ s₂.sCEPos k) ∧ (∀ k, s₁.sCENeg k ≤ s₂.sCENeg k) ∧
        (∀ k, s₁.sCIPos k ≤ s₂.sCIPos k) ∧ (∀ k, s₁.sDEPos k ≤ s₂.sDEPos k) ∧
        (∀ k, s₁.sDENeg k ≤ s₂.sDENeg k) ∧ (∀ k, s₁.sDIPos k ≤ s₂.sDIPos k) := by rfl

/-- Componentwise nonnegativity $s \ge 0$ of all six slack blocks. -/
def IsNonneg (s : StepSlacks ιCE ιCI ιDE ιDI) : Prop :=
  (∀ k, 0 ≤ s.sCEPos k) ∧ (∀ k, 0 ≤ s.sCENeg k) ∧ (∀ k, 0 ≤ s.sCIPos k) ∧
    (∀ k, 0 ≤ s.sDEPos k) ∧ (∀ k, 0 ≤ s.sDENeg k) ∧ (∀ k, 0 ≤ s.sDIPos k)

@[simp, grind =]
theorem isNonneg_iff {s : StepSlacks ιCE ιCI ιDE ιDI} :
    s.IsNonneg ↔
      (∀ k, 0 ≤ s.sCEPos k) ∧ (∀ k, 0 ≤ s.sCENeg k) ∧ (∀ k, 0 ≤ s.sCIPos k) ∧
        (∀ k, 0 ≤ s.sDEPos k) ∧ (∀ k, 0 ≤ s.sDENeg k) ∧ (∀ k, 0 ≤ s.sDIPos k) := by rfl

/-- The zero slack vector `0 : StepSlacks` is componentwise nonnegative. -/
theorem zero_isNonneg : (0 : StepSlacks ιCE ιCI ιDE ιDI).IsNonneg := by simp [isNonneg_iff]

end StepSlacks

/-- Diagonal scaling factors $W$ weighting the six slack blocks at a time step. -/
@[ext]
structure SlackWeights (ιCE ιCI ιDE ιDI : Type*) where
  /-- Scaling factors for negative-violation coupling-equality slacks. -/
  wCEPos : ιCE → ℝ
  /-- Scaling factors for positive-violation coupling-equality slacks. -/
  wCENeg : ιCE → ℝ
  /-- Scaling factors for coupling-inequality slacks. -/
  wCIPos : ιCI → ℝ
  /-- Scaling factors for negative-violation stage-equality slacks. -/
  wDEPos : ιDE → ℝ
  /-- Scaling factors for positive-violation stage-equality slacks. -/
  wDENeg : ιDE → ℝ
  /-- Scaling factors for stage-inequality slacks. -/
  wDIPos : ιDI → ℝ

namespace SlackWeights
variable {ιCE ιCI ιDE ιDI : Type*}

/-- Componentwise partial order $W_1 \le W_2$ on diagonal slack weights. -/
instance instLE : LE (SlackWeights ιCE ιCI ιDE ιDI) where
  le W₁ W₂ :=
    (∀ k, W₁.wCEPos k ≤ W₂.wCEPos k) ∧ (∀ k, W₁.wCENeg k ≤ W₂.wCENeg k) ∧
      (∀ k, W₁.wCIPos k ≤ W₂.wCIPos k) ∧ (∀ k, W₁.wDEPos k ≤ W₂.wDEPos k) ∧
      (∀ k, W₁.wDENeg k ≤ W₂.wDENeg k) ∧ (∀ k, W₁.wDIPos k ≤ W₂.wDIPos k)

@[simp, grind =]
theorem le_iff {W₁ W₂ : SlackWeights ιCE ιCI ιDE ιDI} :
    W₁ ≤ W₂ ↔
      (∀ k, W₁.wCEPos k ≤ W₂.wCEPos k) ∧ (∀ k, W₁.wCENeg k ≤ W₂.wCENeg k) ∧
        (∀ k, W₁.wCIPos k ≤ W₂.wCIPos k) ∧ (∀ k, W₁.wDEPos k ≤ W₂.wDEPos k) ∧
        (∀ k, W₁.wDENeg k ≤ W₂.wDENeg k) ∧ (∀ k, W₁.wDIPos k ≤ W₂.wDIPos k) := by rfl

/-- Nonnegativity of all diagonal entries of `W`. -/
def IsNonneg (W : SlackWeights ιCE ιCI ιDE ιDI) : Prop :=
  (∀ k, 0 ≤ W.wCEPos k) ∧ (∀ k, 0 ≤ W.wCENeg k) ∧ (∀ k, 0 ≤ W.wCIPos k) ∧
    (∀ k, 0 ≤ W.wDEPos k) ∧ (∀ k, 0 ≤ W.wDENeg k) ∧ (∀ k, 0 ≤ W.wDIPos k)

@[simp, grind =]
theorem isNonneg_iff {W : SlackWeights ιCE ιCI ιDE ιDI} :
    W.IsNonneg ↔
      (∀ k, 0 ≤ W.wCEPos k) ∧ (∀ k, 0 ≤ W.wCENeg k) ∧ (∀ k, 0 ≤ W.wCIPos k) ∧
        (∀ k, 0 ≤ W.wDEPos k) ∧ (∀ k, 0 ≤ W.wDENeg k) ∧ (∀ k, 0 ≤ W.wDIPos k) := by rfl

/-- Strict positivity of all diagonal entries of `W`. -/
def IsPos (W : SlackWeights ιCE ιCI ιDE ιDI) : Prop :=
  (∀ k, 0 < W.wCEPos k) ∧ (∀ k, 0 < W.wCENeg k) ∧ (∀ k, 0 < W.wCIPos k) ∧
    (∀ k, 0 < W.wDEPos k) ∧ (∀ k, 0 < W.wDENeg k) ∧ (∀ k, 0 < W.wDIPos k)

@[simp, grind =]
theorem isPos_iff {W : SlackWeights ιCE ιCI ιDE ιDI} :
    W.IsPos ↔
      (∀ k, 0 < W.wCEPos k) ∧ (∀ k, 0 < W.wCENeg k) ∧ (∀ k, 0 < W.wCIPos k) ∧
        (∀ k, 0 < W.wDEPos k) ∧ (∀ k, 0 < W.wDENeg k) ∧ (∀ k, 0 < W.wDIPos k) := by rfl

/-- Positive diagonal weights are nonnegative. -/
theorem IsPos.isNonneg {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsPos) : W.IsNonneg :=
  ⟨fun k ↦ (hW.1 k).le, fun k ↦ (hW.2.1 k).le, fun k ↦ (hW.2.2.1 k).le,
    fun k ↦ (hW.2.2.2.1 k).le, fun k ↦ (hW.2.2.2.2.1 k).le, fun k ↦ (hW.2.2.2.2.2 k).le⟩

/-- Symmetric equality-slack weights assigning identical scaling factors to positive and negative
violations of each equality constraint. -/
def symm (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ) (wDI : ιDI → ℝ) :
    SlackWeights ιCE ιCI ιDE ιDI := ⟨wCE, wCE, wCI, wDE, wDE, wDI⟩

@[simp, grind =] theorem symm_wCEPos (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ)
    (wDI : ιDI → ℝ) (k : ιCE) : (symm wCE wCI wDE wDI).wCEPos k = wCE k := by rfl
@[simp, grind =] theorem symm_wCENeg (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ)
    (wDI : ιDI → ℝ) (k : ιCE) : (symm wCE wCI wDE wDI).wCENeg k = wCE k := by rfl
@[simp, grind =] theorem symm_wCIPos (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ)
    (wDI : ιDI → ℝ) (k : ιCI) : (symm wCE wCI wDE wDI).wCIPos k = wCI k := by rfl
@[simp, grind =] theorem symm_wDEPos (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ)
    (wDI : ιDI → ℝ) (k : ιDE) : (symm wCE wCI wDE wDI).wDEPos k = wDE k := by rfl
@[simp, grind =] theorem symm_wDENeg (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ)
    (wDI : ιDI → ℝ) (k : ιDE) : (symm wCE wCI wDE wDI).wDENeg k = wDE k := by rfl
@[simp, grind =] theorem symm_wDIPos (wCE : ιCE → ℝ) (wCI : ιCI → ℝ) (wDE : ιDE → ℝ)
    (wDI : ιDI → ℝ) (k : ιDI) : (symm wCE wCI wDE wDI).wDIPos k = wDI k := by rfl

/-- Uniform constant diagonal weights with every scaling factor equal to `ρ`. -/
def const (ρ : ℝ) : SlackWeights ιCE ιCI ιDE ιDI :=
  symm (fun _ ↦ ρ) (fun _ ↦ ρ) (fun _ ↦ ρ) (fun _ ↦ ρ)

lemma const_eq_symm (ρ : ℝ) :
    (const ρ : SlackWeights ιCE ιCI ιDE ιDI) =
      symm (fun _ ↦ ρ) (fun _ ↦ ρ) (fun _ ↦ ρ) (fun _ ↦ ρ) := by rfl

/-- Unit diagonal weights with all scaling factors equal to `1`. -/
def unit : SlackWeights ιCE ιCI ιDE ιDI := const 1

lemma unit_eq_const : (unit : SlackWeights ιCE ιCI ιDE ιDI) = const 1 := by rfl

/-- Strict positivity of `SlackWeights.const ρ` when `0 < ρ`. -/
theorem const_isPos {ρ : ℝ} (hρ : 0 < ρ) : (const ρ : SlackWeights ιCE ιCI ιDE ιDI).IsPos :=
  ⟨fun _ ↦ hρ, fun _ ↦ hρ, fun _ ↦ hρ, fun _ ↦ hρ, fun _ ↦ hρ, fun _ ↦ hρ⟩

/-- Strict positivity of `SlackWeights.unit`. -/
theorem unit_isPos : (unit : SlackWeights ιCE ιCI ιDE ιDI).IsPos := const_isPos zero_lt_one

/-- Any weight vector dominating `SlackWeights.const ρ` with `0 < ρ` is strictly positive. -/
theorem IsPos.of_const_le {W : SlackWeights ιCE ιCI ιDE ιDI} {ρ : ℝ} (hρ : 0 < ρ)
    (hW : const ρ ≤ W) : W.IsPos :=
  ⟨fun k ↦ lt_of_lt_of_le hρ (hW.1 k), fun k ↦ lt_of_lt_of_le hρ (hW.2.1 k),
    fun k ↦ lt_of_lt_of_le hρ (hW.2.2.1 k), fun k ↦ lt_of_lt_of_le hρ (hW.2.2.2.1 k),
    fun k ↦ lt_of_lt_of_le hρ (hW.2.2.2.2.1 k), fun k ↦ lt_of_lt_of_le hρ (hW.2.2.2.2.2 k)⟩

end SlackWeights

/-- Single-step weighted $\ell_1$ slack penalty $\sum w_k s_k$ across all six constraint blocks. -/
def stepWeightedL1Penalty {ιCE ιCI ιDE ιDI : Type*}
    [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]
    (W : SlackWeights ιCE ιCI ιDE ιDI) (s : StepSlacks ιCE ιCI ιDE ιDI) : ℝ :=
  (∑ k, W.wCEPos k * s.sCEPos k) + (∑ k, W.wCENeg k * s.sCENeg k) +
    (∑ k, W.wCIPos k * s.sCIPos k) + (∑ k, W.wDEPos k * s.sDEPos k) +
    (∑ k, W.wDENeg k * s.sDENeg k) + ∑ k, W.wDIPos k * s.sDIPos k

lemma stepWeightedL1Penalty_def {ιCE ιCI ιDE ιDI : Type*}
    [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]
    (W : SlackWeights ιCE ιCI ιDE ιDI) (s : StepSlacks ιCE ιCI ιDE ιDI) :
    stepWeightedL1Penalty W s =
      (∑ k, W.wCEPos k * s.sCEPos k) + (∑ k, W.wCENeg k * s.sCENeg k) +
        (∑ k, W.wCIPos k * s.sCIPos k) + (∑ k, W.wDEPos k * s.sDEPos k) +
        (∑ k, W.wDENeg k * s.sDENeg k) + ∑ k, W.wDIPos k * s.sDIPos k := by rfl

/-- Multi-step weighted $\ell_1$ slack penalty $\|W s\|_1$ summed across $i \in \{1, \dots, N\}$. -/
def weightedL1SlackPenalty {ιCE ιCI ιDE ιDI : Type*}
    [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]
    (nSteps : ℕ) (W : ℕ → SlackWeights ιCE ιCI ιDE ιDI)
    (s : ℕ → StepSlacks ιCE ιCI ιDE ιDI) : ℝ :=
  ∑ i ∈ Finset.Icc 1 nSteps, stepWeightedL1Penalty (W i) (s i)

lemma weightedL1SlackPenalty_def {ιCE ιCI ιDE ιDI : Type*}
    [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]
    (nSteps : ℕ) (W : ℕ → SlackWeights ιCE ιCI ιDE ιDI)
    (s : ℕ → StepSlacks ιCE ιCI ιDE ιDI) :
    weightedL1SlackPenalty nSteps W s =
      ∑ i ∈ Finset.Icc 1 nSteps, stepWeightedL1Penalty (W i) (s i) := by rfl

private lemma add_pos_neg_slacks_eq_zero (r : ℝ) : r + max (-r) 0 - max r 0 = 0 := by
  rcases le_total 0 r with hr | hr
  · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]

namespace HorizonNLP

section SlackCore
variable {X ιCE ιCI ιDE ιDI : Type*}

/-- Slack-relaxed single-step feasibility at step $i$: $s \ge 0$ together with
$c_i^{\mathcal{E}} + s^{\mathcal{E},c,+} - s^{\mathcal{E},c,-} = 0$,
$c_i^{\mathcal{I}} + s^{\mathcal{I},c,+} \ge 0$,
$d_i^{\mathcal{E}} + s^{\mathcal{E},d,+} - s^{\mathcal{E},d,-} = 0$, and
$d_i^{\mathcal{I}} + s^{\mathcal{I},d,+} \ge 0$. -/
def IsPenalizedStepFeasible (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X)
    (s : StepSlacks ιCE ιCI ιDE ιDI) : Prop :=
  s.IsNonneg ∧
    (∀ k, P.coupEq i xCurr xPrev k + s.sCEPos k - s.sCENeg k = 0) ∧
    (∀ k, 0 ≤ P.coupIneq i xCurr xPrev k + s.sCIPos k) ∧
    (∀ k, P.stageEq i xCurr k + s.sDEPos k - s.sDENeg k = 0) ∧
    (∀ k, 0 ≤ P.stageIneq i xCurr k + s.sDIPos k)

@[simp, grind =]
theorem isPenalizedStepFeasible_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {i : ℕ} {xPrev xCurr : X}
    {s : StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedStepFeasible i xPrev xCurr s ↔
      s.IsNonneg ∧
        (∀ k, P.coupEq i xCurr xPrev k + s.sCEPos k - s.sCENeg k = 0) ∧
        (∀ k, 0 ≤ P.coupIneq i xCurr xPrev k + s.sCIPos k) ∧
        (∀ k, P.stageEq i xCurr k + s.sDEPos k - s.sDENeg k = 0) ∧
        (∀ k, 0 ≤ P.stageIneq i xCurr k + s.sDIPos k) := by rfl

/-- Full-horizon slack-relaxed feasibility of $(x, s)$ starting from initial state `x0`. -/
def IsPenalizedHorizonFeasible (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x0 : X) (x : ℕ → X)
    (s : ℕ → StepSlacks ιCE ιCI ιDE ιDI) : Prop :=
  x 0 = x0 ∧ ∀ i ∈ Finset.Icc 1 P.nSteps, P.IsPenalizedStepFeasible i (x (i - 1)) (x i) (s i)

@[simp, grind =]
theorem isPenalizedHorizonFeasible_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI} {x0 : X} {x : ℕ → X}
    {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedHorizonFeasible x0 x s ↔
      x 0 = x0 ∧
        ∀ i ∈ Finset.Icc 1 P.nSteps, P.IsPenalizedStepFeasible i (x (i - 1)) (x i) (s i) := by rfl

/-- Zero-slack single-step equivalence with `IsStepFeasible`. -/
@[grind =]
theorem isPenalizedStepFeasible_zero_iff (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) :
    P.IsPenalizedStepFeasible i xPrev xCurr 0 ↔ P.IsStepFeasible i xPrev xCurr := by
  simp [isPenalizedStepFeasible_iff, isStepFeasible_iff]

/-- **Zero-slack horizon feasibility equivalence**: `(x, 0)` satisfies the slack-relaxed constraints
if and only if `x` is feasible for the original discretized problem. -/
@[grind =]
theorem isPenalizedHorizonFeasible_zero_iff (P : HorizonNLP X ιCE ιCI ιDE ιDI) (x0 : X)
    (x : ℕ → X) :
    P.IsPenalizedHorizonFeasible x0 x 0 ↔ P.IsHorizonFeasible x0 x := by
  simp [isPenalizedHorizonFeasible_iff, isHorizonFeasible_iff]

/-- Canonical componentwise minimal slack vector absorbing all constraint violations at step $i$. -/
def minimalStepSlacks (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X) :
    StepSlacks ιCE ιCI ιDE ιDI where
  sCEPos k := max (-P.coupEq i xCurr xPrev k) 0
  sCENeg k := max (P.coupEq i xCurr xPrev k) 0
  sCIPos k := max (-P.coupIneq i xCurr xPrev k) 0
  sDEPos k := max (-P.stageEq i xCurr k) 0
  sDENeg k := max (P.stageEq i xCurr k) 0
  sDIPos k := max (-P.stageIneq i xCurr k) 0

@[simp, grind =] theorem minimalStepSlacks_sCEPos (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) (k : ιCE) :
    (P.minimalStepSlacks i xPrev xCurr).sCEPos k = max (-P.coupEq i xCurr xPrev k) 0 := by rfl
@[simp, grind =] theorem minimalStepSlacks_sCENeg (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) (k : ιCE) :
    (P.minimalStepSlacks i xPrev xCurr).sCENeg k = max (P.coupEq i xCurr xPrev k) 0 := by rfl
@[simp, grind =] theorem minimalStepSlacks_sCIPos (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) (k : ιCI) :
    (P.minimalStepSlacks i xPrev xCurr).sCIPos k = max (-P.coupIneq i xCurr xPrev k) 0 := by rfl
@[simp, grind =] theorem minimalStepSlacks_sDEPos (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) (k : ιDE) :
    (P.minimalStepSlacks i xPrev xCurr).sDEPos k = max (-P.stageEq i xCurr k) 0 := by rfl
@[simp, grind =] theorem minimalStepSlacks_sDENeg (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) (k : ιDE) :
    (P.minimalStepSlacks i xPrev xCurr).sDENeg k = max (P.stageEq i xCurr k) 0 := by rfl
@[simp, grind =] theorem minimalStepSlacks_sDIPos (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) (k : ιDI) :
    (P.minimalStepSlacks i xPrev xCurr).sDIPos k = max (-P.stageIneq i xCurr k) 0 := by rfl

/-- `minimalStepSlacks` is everywhere nonnegative. -/
theorem minimalStepSlacks_isNonneg (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ) (xPrev xCurr : X) :
    (P.minimalStepSlacks i xPrev xCurr).IsNonneg :=
  ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
    fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩

/-- **Unconditional slack-relaxed step feasibility** of `minimalStepSlacks`. -/
theorem isPenalizedStepFeasible_minimalStepSlacks (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) :
    P.IsPenalizedStepFeasible i xPrev xCurr (P.minimalStepSlacks i xPrev xCurr) := by
  refine ⟨P.minimalStepSlacks_isNonneg i xPrev xCurr, fun _ ↦ add_pos_neg_slacks_eq_zero _,
    fun k ↦ ?_, fun _ ↦ add_pos_neg_slacks_eq_zero _, fun k ↦ ?_⟩
  · dsimp only [minimalStepSlacks]; linarith [le_max_left (-P.coupIneq i xCurr xPrev k) 0]
  · dsimp only [minimalStepSlacks]; linarith [le_max_left (-P.stageIneq i xCurr k) 0]

/-- **Unconditional slack-relaxed horizon feasibility**: any trajectory `x` (even infeasible for
`P`) satisfies `IsPenalizedHorizonFeasible` when paired with `minimalStepSlacks`. -/
theorem isPenalizedHorizonFeasible_minimalStepSlacks (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (x : ℕ → X) :
    P.IsPenalizedHorizonFeasible (x 0) x
      (fun i ↦ P.minimalStepSlacks i (x (i - 1)) (x i)) :=
  ⟨rfl, fun i _ ↦ P.isPenalizedStepFeasible_minimalStepSlacks i (x (i - 1)) (x i)⟩

/-- Componentwise minimality of `minimalStepSlacks` over all feasible `StepSlacks`. -/
theorem minimalStepSlacks_le_of_isPenalizedStepFeasible {P : HorizonNLP X ιCE ιCI ιDE ιDI} {i : ℕ}
    {xPrev xCurr : X} {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hs : P.IsPenalizedStepFeasible i xPrev xCurr s) :
    P.minimalStepSlacks i xPrev xCurr ≤ s := by
  rcases hs with ⟨hnn, hCE, hCI, hDE, hDI⟩
  exact ⟨fun k ↦ max_le (by linarith [hCE k, hnn.2.1 k]) (hnn.1 k),
    fun k ↦ max_le (by linarith [hCE k, hnn.1 k]) (hnn.2.1 k),
    fun k ↦ max_le (by linarith [hCI k]) (hnn.2.2.1 k),
    fun k ↦ max_le (by linarith [hDE k, hnn.2.2.2.2.1 k]) (hnn.2.2.2.1 k),
    fun k ↦ max_le (by linarith [hDE k, hnn.2.2.2.1 k]) (hnn.2.2.2.2.1 k),
    fun k ↦ max_le (by linarith [hDI k]) (hnn.2.2.2.2.2 k)⟩

/-- `minimalStepSlacks` vanishes if and only if `(xPrev, xCurr)` is step-feasible for `P`. -/
theorem minimalStepSlacks_eq_zero_iff (P : HorizonNLP X ιCE ιCI ιDE ιDI) (i : ℕ)
    (xPrev xCurr : X) :
    P.minimalStepSlacks i xPrev xCurr = 0 ↔ P.IsStepFeasible i xPrev xCurr := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ ?_⟩
  · have hf := P.isPenalizedStepFeasible_minimalStepSlacks i xPrev xCurr
    rwa [h0, isPenalizedStepFeasible_zero_iff] at hf
  · obtain ⟨hCE, hCI, hDE, hDI⟩ := hf
    ext k
    · simp [minimalStepSlacks, hCE k]
    · simp [minimalStepSlacks, hCE k]
    · simp [minimalStepSlacks, neg_nonpos.mpr (hCI k)]
    · simp [minimalStepSlacks, hDE k]
    · simp [minimalStepSlacks, hDE k]
    · simp [minimalStepSlacks, neg_nonpos.mpr (hDI k)]

/-- Penalized full-horizon objective $\sum_{i=1}^N f_i(x_i, x_{i-1}) + \mathrm{penalty}(s)$. -/
def penalizedObj (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ) (x : ℕ → X)
    (s : ℕ → StepSlacks ιCE ιCI ιDE ιDI) : ℝ :=
  P.totalObj x + penalty s

lemma penalizedObj_def (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ) (x : ℕ → X)
    (s : ℕ → StepSlacks ιCE ιCI ιDE ιDI) :
    P.penalizedObj penalty x s = P.totalObj x + penalty s := by rfl

/-- Global optimality of `(x, s)` for the slack-relaxed penalized horizon problem. -/
def IsPenalizedHorizonOptimal (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ) (x0 : X) (x : ℕ → X)
    (s : ℕ → StepSlacks ιCE ιCI ιDE ιDI) : Prop :=
  P.IsPenalizedHorizonFeasible x0 x s ∧
    ∀ (y : ℕ → X) (s' : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedHorizonFeasible x0 y s' →
        P.penalizedObj penalty x s ≤ P.penalizedObj penalty y s'

@[simp, grind =]
theorem isPenalizedHorizonOptimal_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {penalty : (ℕ → StepSlacks ιCE ιCI ιDE ιDI) → ℝ} {x0 : X} {x : ℕ → X}
    {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedHorizonOptimal penalty x0 x s ↔
      P.IsPenalizedHorizonFeasible x0 x s ∧
        ∀ (y : ℕ → X) (s' : ℕ → StepSlacks ιCE ιCI ιDE ιDI),
          P.IsPenalizedHorizonFeasible x0 y s' →
            P.penalizedObj penalty x s ≤ P.penalizedObj penalty y s' := by rfl

/-- Global optimality of `(xCurr, s)` for the slack-relaxed single-step subproblem at step $i$. -/
def IsPenalizedStepOptimal (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (stepPenalty : StepSlacks ιCE ιCI ιDE ιDI → ℝ) (i : ℕ) (xPrev xCurr : X)
    (s : StepSlacks ιCE ιCI ιDE ιDI) : Prop :=
  P.IsPenalizedStepFeasible i xPrev xCurr s ∧
    ∀ (y : X) (s' : StepSlacks ιCE ιCI ιDE ιDI),
      P.IsPenalizedStepFeasible i xPrev y s' →
        P.stepObj i xCurr xPrev + stepPenalty s ≤ P.stepObj i y xPrev + stepPenalty s'

@[simp, grind =]
theorem isPenalizedStepOptimal_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {stepPenalty : StepSlacks ιCE ιCI ιDE ιDI → ℝ} {i : ℕ} {xPrev xCurr : X}
    {s : StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedStepOptimal stepPenalty i xPrev xCurr s ↔
      P.IsPenalizedStepFeasible i xPrev xCurr s ∧
        ∀ (y : X) (s' : StepSlacks ιCE ιCI ιDE ιDI),
          P.IsPenalizedStepFeasible i xPrev y s' →
            P.stepObj i xCurr xPrev + stepPenalty s ≤ P.stepObj i y xPrev + stepPenalty s' := by
  rfl

/-- Penalized instantaneous-control run solving the slack-relaxed single-step subproblem at each
time step $i \in \{1, \dots, N\}$. -/
def IsPenalizedInstControlRun (P : HorizonNLP X ιCE ιCI ιDE ιDI)
    (stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ) (x0 : X) (xHat : ℕ → X)
    (sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI) : Prop :=
  xHat 0 = x0 ∧
    ∀ i ∈ Finset.Icc 1 P.nSteps,
      P.IsPenalizedStepOptimal (stepPenalty i) i (xHat (i - 1)) (xHat i) (sHat i)

@[simp, grind =]
theorem isPenalizedInstControlRun_iff {P : HorizonNLP X ιCE ιCI ιDE ιDI}
    {stepPenalty : ℕ → StepSlacks ιCE ιCI ιDE ιDI → ℝ} {x0 : X} {xHat : ℕ → X}
    {sHat : ℕ → StepSlacks ιCE ιCI ιDE ιDI} :
    P.IsPenalizedInstControlRun stepPenalty x0 xHat sHat ↔
      xHat 0 = x0 ∧
        ∀ i ∈ Finset.Icc 1 P.nSteps,
          P.IsPenalizedStepOptimal (stepPenalty i) i (xHat (i - 1)) (xHat i) (sHat i) := by rfl

end SlackCore

end HorizonNLP

/-! ### 3. Weighted $\ell_1$ Slack Penalty Basic Properties -/

section PenaltyBasic
variable {ιCE ιCI ιDE ιDI : Type*} [Fintype ιCE] [Fintype ιCI] [Fintype ιDE] [Fintype ιDI]

private lemma wsum_nonneg {ι : Type*} [Fintype ι] {w a : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (ha : ∀ k, 0 ≤ a k) : 0 ≤ ∑ k, w k * a k :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (ha k)

private lemma wsum_eq_zero_of_pos {ι : Type*} [Fintype ι] {w a : ι → ℝ} (hw : ∀ k, 0 < w k)
    (ha : ∀ k, 0 ≤ a k) (h0 : ∑ k, w k * a k = 0) : ∀ k, a k = 0 := by
  have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (hw v).le (ha v)).mp h0
  intro k
  exact (mul_eq_zero.mp (hmem k (Finset.mem_univ k))).resolve_left (hw k).ne'

private lemma wsum_eq_of_le {ι : Type*} [Fintype ι] {w a b : ι → ℝ} (hw : ∀ k, 0 < w k)
    (hle : ∀ k, a k ≤ b k) (heq : ∑ k, w k * b k = ∑ k, w k * a k) : ∀ k, b k = a k := by
  have h0 : ∑ k, w k * (b k - a k) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  intro k
  exact sub_eq_zero.mp (wsum_eq_zero_of_pos hw (fun v ↦ sub_nonneg.mpr (hle v)) h0 k)

@[simp, grind =]
theorem stepWeightedL1Penalty_zero (W : SlackWeights ιCE ιCI ιDE ιDI) :
    stepWeightedL1Penalty W 0 = 0 := by simp [stepWeightedL1Penalty_def]

@[simp, grind =]
theorem weightedL1SlackPenalty_zero (nSteps : ℕ) (W : ℕ → SlackWeights ιCE ιCI ιDE ιDI) :
    weightedL1SlackPenalty nSteps W 0 = 0 := by simp [weightedL1SlackPenalty_def]

/-- Nonnegativity of `stepWeightedL1Penalty` on nonnegative weights and nonnegative slacks. -/
theorem stepWeightedL1Penalty_nonneg {W : SlackWeights ιCE ιCI ιDE ιDI}
    {s : StepSlacks ιCE ιCI ιDE ιDI} (hW : W.IsNonneg) (hs : s.IsNonneg) :
    0 ≤ stepWeightedL1Penalty W s := by
  rw [stepWeightedL1Penalty_def]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (wsum_nonneg hW.1 hs.1) (wsum_nonneg hW.2.1 hs.2.1)) (wsum_nonneg hW.2.2.1 hs.2.2.1))
    (wsum_nonneg hW.2.2.2.1 hs.2.2.2.1)) (wsum_nonneg hW.2.2.2.2.1 hs.2.2.2.2.1))
    (wsum_nonneg hW.2.2.2.2.2 hs.2.2.2.2.2)

/-- Nonnegativity of `weightedL1SlackPenalty` across the horizon. -/
theorem weightedL1SlackPenalty_nonneg {nSteps : ℕ} {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI}
    {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hW : ∀ i ∈ Finset.Icc 1 nSteps, (W i).IsNonneg)
    (hs : ∀ i ∈ Finset.Icc 1 nSteps, (s i).IsNonneg) :
    0 ≤ weightedL1SlackPenalty nSteps W s :=
  Finset.sum_nonneg fun i hi ↦ stepWeightedL1Penalty_nonneg (hW i hi) (hs i hi)

/-- Positive definiteness of `stepWeightedL1Penalty` on nonnegative slacks for positive weights. -/
theorem stepWeightedL1Penalty_eq_zero_iff {W : SlackWeights ιCE ιCI ιDE ιDI}
    {s : StepSlacks ιCE ιCI ιDE ιDI} (hW : W.IsPos) (hs : s.IsNonneg) :
    stepWeightedL1Penalty W s = 0 ↔ s = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ stepWeightedL1Penalty_zero W⟩
  rw [stepWeightedL1Penalty_def] at h0
  have h1 := wsum_nonneg hW.isNonneg.1 hs.1
  have h2 := wsum_nonneg hW.isNonneg.2.1 hs.2.1
  have h3 := wsum_nonneg hW.isNonneg.2.2.1 hs.2.2.1
  have h4 := wsum_nonneg hW.isNonneg.2.2.2.1 hs.2.2.2.1
  have h5 := wsum_nonneg hW.isNonneg.2.2.2.2.1 hs.2.2.2.2.1
  have h6 := wsum_nonneg hW.isNonneg.2.2.2.2.2 hs.2.2.2.2.2
  ext k
  · exact wsum_eq_zero_of_pos hW.1 hs.1 (by linarith) k
  · exact wsum_eq_zero_of_pos hW.2.1 hs.2.1 (by linarith) k
  · exact wsum_eq_zero_of_pos hW.2.2.1 hs.2.2.1 (by linarith) k
  · exact wsum_eq_zero_of_pos hW.2.2.2.1 hs.2.2.2.1 (by linarith) k
  · exact wsum_eq_zero_of_pos hW.2.2.2.2.1 hs.2.2.2.2.1 (by linarith) k
  · exact wsum_eq_zero_of_pos hW.2.2.2.2.2 hs.2.2.2.2.2 (by linarith) k

/-- Positive definiteness of `weightedL1SlackPenalty` across steps $1, \dots, N$ for positive
diagonal weights `W`. -/
theorem weightedL1SlackPenalty_eq_zero_iff {nSteps : ℕ} {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI}
    {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hW : ∀ i ∈ Finset.Icc 1 nSteps, (W i).IsPos)
    (hs : ∀ i ∈ Finset.Icc 1 nSteps, (s i).IsNonneg) :
    weightedL1SlackPenalty nSteps W s = 0 ↔ ∀ i ∈ Finset.Icc 1 nSteps, s i = 0 := by
  rw [weightedL1SlackPenalty_def, Finset.sum_eq_zero_iff_of_nonneg
    fun i hi ↦ stepWeightedL1Penalty_nonneg (hW i hi).isNonneg (hs i hi)]
  exact forall₂_congr fun i hi ↦ stepWeightedL1Penalty_eq_zero_iff (hW i hi) (hs i hi)

/-- Monotonicity of `stepWeightedL1Penalty` with respect to slacks under nonnegative weights. -/
theorem stepWeightedL1Penalty_mono_slacks {W : SlackWeights ιCE ιCI ιDE ιDI}
    {s₁ s₂ : StepSlacks ιCE ιCI ιDE ιDI} (hW : W.IsNonneg) (hs : s₁ ≤ s₂) :
    stepWeightedL1Penalty W s₁ ≤ stepWeightedL1Penalty W s₂ := by
  rw [stepWeightedL1Penalty_def, stepWeightedL1Penalty_def]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hs.1 k) (hW.1 k))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hs.2.1 k) (hW.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hs.2.2.1 k) (hW.2.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hs.2.2.2.1 k) (hW.2.2.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hs.2.2.2.2.1 k) (hW.2.2.2.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hs.2.2.2.2.2 k) (hW.2.2.2.2.2 k))

/-- **Weight-escalation monotonicity (single step)**: increasing diagonal weights $W_1 \le W_2$
monotonically increases `stepWeightedL1Penalty` on any nonnegative slack vector. -/
theorem stepWeightedL1Penalty_mono_weights {W₁ W₂ : SlackWeights ιCE ιCI ιDE ιDI}
    {s : StepSlacks ιCE ιCI ιDE ιDI} (hW : W₁ ≤ W₂) (hs : s.IsNonneg) :
    stepWeightedL1Penalty W₁ s ≤ stepWeightedL1Penalty W₂ s := by
  rw [stepWeightedL1Penalty_def, stepWeightedL1Penalty_def]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW.1 k) (hs.1 k))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW.2.1 k) (hs.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW.2.2.1 k) (hs.2.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW.2.2.2.1 k) (hs.2.2.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW.2.2.2.2.1 k) (hs.2.2.2.2.1 k)))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW.2.2.2.2.2 k) (hs.2.2.2.2.2 k))

/-- **Weight-escalation monotonicity (full horizon)**: increasing diagonal weights $W_1 \le W_2$
across $i \in \{1, \dots, N\}$ monotonically increases `weightedL1SlackPenalty`. -/
theorem weightedL1SlackPenalty_mono_weights {nSteps : ℕ}
    {W₁ W₂ : ℕ → SlackWeights ιCE ιCI ιDE ιDI} {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI}
    (hW : ∀ i ∈ Finset.Icc 1 nSteps, W₁ i ≤ W₂ i)
    (hs : ∀ i ∈ Finset.Icc 1 nSteps, (s i).IsNonneg) :
    weightedL1SlackPenalty nSteps W₁ s ≤ weightedL1SlackPenalty nSteps W₂ s :=
  Finset.sum_le_sum fun i hi ↦ stepWeightedL1Penalty_mono_weights (hW i hi) (hs i hi)

/-- Scaling identity for uniform constant weights `SlackWeights.const ρ`. -/
theorem stepWeightedL1Penalty_const_eq (ρ : ℝ) (s : StepSlacks ιCE ιCI ιDE ιDI) :
    stepWeightedL1Penalty (SlackWeights.const ρ) s =
      ρ * stepWeightedL1Penalty SlackWeights.unit s := by
  simp only [stepWeightedL1Penalty_def, SlackWeights.unit_eq_const, SlackWeights.const_eq_symm,
    SlackWeights.symm_wCEPos, SlackWeights.symm_wCENeg, SlackWeights.symm_wCIPos,
    SlackWeights.symm_wDEPos, SlackWeights.symm_wDENeg, SlackWeights.symm_wDIPos,
    one_mul, ← Finset.mul_sum]
  ring

/-- `minimalStepSlacks` minimizes `stepWeightedL1Penalty W` over all feasible `StepSlacks` at
fixed `(xPrev, xCurr)` for any nonnegative diagonal weights `W`. -/
theorem HorizonNLP.stepWeightedL1Penalty_minimalStepSlacks_le {X : Type*}
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsNonneg)
    {i : ℕ} {xPrev xCurr : X} {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hs : P.IsPenalizedStepFeasible i xPrev xCurr s) :
    stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev xCurr) ≤ stepWeightedL1Penalty W s :=
  stepWeightedL1Penalty_mono_slacks hW (P.minimalStepSlacks_le_of_isPenalizedStepFeasible hs)

/-- Full-horizon `weightedL1SlackPenalty` minimization over slack-feasible `s` at fixed `x` is
achieved at `minimalStepSlacks`. -/
theorem HorizonNLP.weightedL1SlackPenalty_minimalStepSlacks_le {X : Type*}
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) {W : ℕ → SlackWeights ιCE ιCI ιDE ιDI}
    (hW : ∀ i ∈ Finset.Icc 1 P.nSteps, (W i).IsNonneg) {x0 : X} {x : ℕ → X}
    {s : ℕ → StepSlacks ιCE ιCI ιDE ιDI} (hs : P.IsPenalizedHorizonFeasible x0 x s) :
    weightedL1SlackPenalty P.nSteps W (fun i ↦ P.minimalStepSlacks i (x (i - 1)) (x i)) ≤
      weightedL1SlackPenalty P.nSteps W s :=
  Finset.sum_le_sum fun i hi ↦
    P.stepWeightedL1Penalty_minimalStepSlacks_le (hW i hi) (hs.2 i hi)

/-- Uniqueness of `minimalStepSlacks` as the penalty minimizer under strictly positive weights. -/
theorem HorizonNLP.eq_minimalStepSlacks_of_penalty_eq {X : Type*}
    (P : HorizonNLP X ιCE ιCI ιDE ιDI) {W : SlackWeights ιCE ιCI ιDE ιDI} (hW : W.IsPos)
    {i : ℕ} {xPrev xCurr : X} {s : StepSlacks ιCE ιCI ιDE ιDI}
    (hs : P.IsPenalizedStepFeasible i xPrev xCurr s)
    (heq : stepWeightedL1Penalty W s =
      stepWeightedL1Penalty W (P.minimalStepSlacks i xPrev xCurr)) :
    s = P.minimalStepSlacks i xPrev xCurr := by
  set s₀ := P.minimalStepSlacks i xPrev xCurr
  have hle := P.minimalStepSlacks_le_of_isPenalizedStepFeasible hs
  rw [stepWeightedL1Penalty_def, stepWeightedL1Penalty_def] at heq
  have h1 : ∑ k, W.wCEPos k * s₀.sCEPos k ≤ ∑ k, W.wCEPos k * s.sCEPos k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle.1 k) (hW.1 k).le
  have h2 : ∑ k, W.wCENeg k * s₀.sCENeg k ≤ ∑ k, W.wCENeg k * s.sCENeg k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle.2.1 k) (hW.2.1 k).le
  have h3 : ∑ k, W.wCIPos k * s₀.sCIPos k ≤ ∑ k, W.wCIPos k * s.sCIPos k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle.2.2.1 k) (hW.2.2.1 k).le
  have h4 : ∑ k, W.wDEPos k * s₀.sDEPos k ≤ ∑ k, W.wDEPos k * s.sDEPos k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle.2.2.2.1 k) (hW.2.2.2.1 k).le
  have h5 : ∑ k, W.wDENeg k * s₀.sDENeg k ≤ ∑ k, W.wDENeg k * s.sDENeg k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle.2.2.2.2.1 k) (hW.2.2.2.2.1 k).le
  have h6 : ∑ k, W.wDIPos k * s₀.sDIPos k ≤ ∑ k, W.wDIPos k * s.sDIPos k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle.2.2.2.2.2 k) (hW.2.2.2.2.2 k).le
  ext k
  · exact wsum_eq_of_le hW.1 hle.1 (by linarith) k
  · exact wsum_eq_of_le hW.2.1 hle.2.1 (by linarith) k
  · exact wsum_eq_of_le hW.2.2.1 hle.2.2.1 (by linarith) k
  · exact wsum_eq_of_le hW.2.2.2.1 hle.2.2.2.1 (by linarith) k
  · exact wsum_eq_of_le hW.2.2.2.2.1 hle.2.2.2.2.1 (by linarith) k
  · exact wsum_eq_of_le hW.2.2.2.2.2 hle.2.2.2.2.2 (by linarith) k

end PenaltyBasic

end Papers.arxiv_1910_06453
