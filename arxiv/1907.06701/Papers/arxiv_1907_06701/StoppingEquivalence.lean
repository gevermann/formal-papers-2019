module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro B. Castellucci, Franklina M. B. Toledo,
   Alysson M. Costa, "Output maximization container loading problem with time availability
   constraints", arXiv:1907.06701 (v1), https://arxiv.org/abs/1907.06701v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1907_06701.ContainerLoading
public import Papers.arxiv_1907_06701.ArrivalProcess
public import Mathlib.Probability.Process.Stopping

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled MDP Trajectories, Stage Costs, and Stopping-Time Equivalence for CLPTAC-Om

Stage and terminal cost functions, absorbed Markov decision process trajectories, and exact
pointwise equivalence between adapted policies and horizon-bounded stopping times for the output
maximization container loading problem with time availability constraints (`arXiv:1907.06701v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_06701.activeStageCost`, `Papers.arxiv_1907_06701.activeTerminalCost`,
  `Papers.arxiv_1907_06701.mdpStageCost`, `Papers.arxiv_1907_06701.mdpTerminalCost`:
  stage costs for loading (`0 : Fin 2`) and waiting (`1 : Fin 2`), terminal holding cost, and
  absorbed MDP costs separating active states `some X` from the post-dispatch finished state `none`.
* `Papers.arxiv_1907_06701.paperStageCost`, `Papers.arxiv_1907_06701.paperTerminalCost`,
  `Papers.arxiv_1907_06701.activeTerminalCost_empty_ne_paperTerminalCost`:
  the source paper's literal empty-set-conflated costs and a proof that the terminal cost formula
  disagrees with the zero finished-state cost at the empty available-box set.
* `Papers.arxiv_1907_06701.mdpTrajectory`, `Papers.arxiv_1907_06701.totalMdpCost`,
  `Papers.arxiv_1907_06701.paperTrajectory`, `Papers.arxiv_1907_06701.paperTrajectoryCost`,
  `Papers.arxiv_1907_06701.generalStoppingCost`, `Papers.arxiv_1907_06701.clptacStoppingCost`:
  controlled absorbed-MDP trajectories, total trajectory objective, and finite-horizon stopping
  costs.
* `Papers.arxiv_1907_06701.policyStoppingTime`, `Papers.arxiv_1907_06701.stoppingTimePolicy`,
  `Papers.arxiv_1907_06701.IsAdaptedPolicy`, `Papers.arxiv_1907_06701.IsHorizonStoppingTime`,
  `Papers.arxiv_1907_06701.totalMdpCost_eq_clptacStoppingCost`,
  `Papers.arxiv_1907_06701.totalMdpCost_stoppingTimePolicy`:
  exact correspondence between adapted stopping policies and horizon-bounded stopping times,
  together with pointwise equality of MDP total cost and stopping cost.

## Source correspondence

Formalizes `ms.tex` (`arXiv:1907.06701v1`), Section
 (lines 101--125):
* Equations --: `activeStageCost`,
  `activeStageCost_zero_eq`, `activeTerminalCost`, `mdpStageCost`, `mdpTerminalCost`,
  `paperStageCost`, `paperTerminalCost`.
* Equation  and stopping-time equivalence (lines 120--125):
  `mdpTrajectory`, `totalMdpCost`, `clptacStoppingCost`, `policyStoppingTime`,
  `stoppingTimePolicy`, `totalMdpCost_eq_clptacStoppingCost`, `totalMdpCost_stoppingTimePolicy`.

## Formalization Notes

* In `arXiv:1907.06701v1`, Equation  sets
  $\mathcal{C}(\emptyset, s) = \mathcal{C}(\emptyset) = 0$ to represent the post-dispatch finished
  state, conflating the absorbed state with the active state $\mathcal{X}_t = \emptyset$ where no
  shipments have yet arrived. At the terminal period $N = |\mathcal{T}| \ge 1$ with
  $\mathcal{X}_N = \emptyset$, Equation  yields $1 / N > 0$ whereas Equation
   yields $0$ (`activeTerminalCost_empty_ne_paperTerminalCost`).
  Separating active states `some X` from the post-dispatch absorbed state `none` in
  `mdpStageCost` and `mdpTerminalCost` restores exact consistency with the Bellman recursion.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_1907_06701

/-! ### Section 1: Stage and Terminal Cost Functions -/

section CostFunctions

variable {ι : Type*}

/-- Active-state stage cost for decision `s : Fin 2` (`0` = load, `1` = wait) in state `X` over a
planning horizon of `N` periods with empty-volume penalty `μ`. -/
noncomputable def activeStageCost (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) (s : Fin 2) : ℝ :=
  if s = 0 then 1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim X else 1 / (N : ℝ)

theorem activeStageCost_def (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) (s : Fin 2) :
    activeStageCost N containerDim boxDim μ X s =
      if s = 0 then 1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim X
      else 1 / (N : ℝ) :=
  rfl

@[simp]
theorem activeStageCost_zero (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) :
    activeStageCost N containerDim boxDim μ X 0 =
      1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim X := by
  simp [activeStageCost]

@[simp]
theorem activeStageCost_one (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) :
    activeStageCost N containerDim boxDim μ X 1 = 1 / (N : ℝ) := by
  simp [activeStageCost]

/-- Expanded loading-cost formula matching $1/N + \mu(1 - \mathcal{E}(X)/(L_1L_2L_3))$. -/
theorem activeStageCost_zero_eq (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) :
    activeStageCost N containerDim boxDim μ X 0 =
      1 / (N : ℝ) +
        μ * (1 - maxLoadedVolume containerDim boxDim X / cuboidVolume containerDim) := by
  rw [activeStageCost_zero, emptyVolumeFraction_def]

/-- Active-state terminal cost $1/N + L_1L_2L_3 \lceil \overline{\mathcal{E}}(X)/(L_1L_2L_3) \rceil$
incurred when reaching the final period `N` without having loaded earlier. -/
noncomputable def activeTerminalCost (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : ℝ :=
  1 / (N : ℝ) + cuboidVolume containerDim *
    (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ)

theorem activeTerminalCost_def (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    activeTerminalCost N containerDim boxDim X =
      1 / (N : ℝ) + cuboidVolume containerDim *
        (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ) :=
  rfl

@[simp]
theorem activeTerminalCost_empty (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    activeTerminalCost N containerDim boxDim ∅ = 1 / (N : ℝ) := by
  rw [activeTerminalCost_def, unloadedVolume_empty, zero_div, Int.ceil_zero, Int.cast_zero,
    mul_zero, add_zero]

/-- Absorbed-MDP stage cost on `Option (Finset ι)`: active state `some X` pays `activeStageCost`,
while the post-dispatch absorbed state `none` pays `0`. -/
noncomputable def mdpStageCost (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) : Option (Finset ι) → Fin 2 → ℝ
  | some X, s => activeStageCost N containerDim boxDim μ X s
  | none, _ => 0

@[simp]
theorem mdpStageCost_some (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) (s : Fin 2) :
    mdpStageCost N containerDim boxDim μ (some X) s =
      activeStageCost N containerDim boxDim μ X s :=
  rfl

@[simp]
theorem mdpStageCost_none (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (s : Fin 2) :
    mdpStageCost N containerDim boxDim μ none s = 0 :=
  rfl

/-- Absorbed-MDP terminal cost on `Option (Finset ι)`: active state `some X` pays
`activeTerminalCost`, while the post-dispatch absorbed state `none` pays `0`. -/
noncomputable def mdpTerminalCost (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    Option (Finset ι) → ℝ
  | some X => activeTerminalCost N containerDim boxDim X
  | none => 0

@[simp]
theorem mdpTerminalCost_some (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    mdpTerminalCost N containerDim boxDim (some X) =
      activeTerminalCost N containerDim boxDim X :=
  rfl

@[simp]
theorem mdpTerminalCost_none (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    mdpTerminalCost N containerDim boxDim none = 0 :=
  rfl

/-- Empty-set-conflated stage cost returning `0` on `X = ∅` and `activeStageCost` on nonempty box
sets. -/
noncomputable def paperStageCost (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) (s : Fin 2) : ℝ :=
  @ite ℝ (X = ∅) (Classical.propDecidable _) 0 (activeStageCost N containerDim boxDim μ X s)

theorem paperStageCost_def (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) (s : Fin 2) :
    paperStageCost N containerDim boxDim μ X s =
      @ite ℝ (X = ∅) (Classical.propDecidable _) 0
        (activeStageCost N containerDim boxDim μ X s) :=
  rfl

@[simp]
theorem paperStageCost_empty (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (s : Fin 2) :
    paperStageCost N containerDim boxDim μ ∅ s = 0 := by
  rw [paperStageCost_def, ite_eq_left rfl]

/-- On any nonempty available-box set, `paperStageCost` agrees with `activeStageCost`. -/
theorem paperStageCost_of_nonempty (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) {X : Finset ι} (hX : X.Nonempty) (s : Fin 2) :
    paperStageCost N containerDim boxDim μ X s = activeStageCost N containerDim boxDim μ X s := by
  rw [paperStageCost_def, ite_eq_right hX.ne_empty]

/-- Empty-set-conflated terminal cost returning `0` on `X = ∅` and `activeTerminalCost` on nonempty
box sets. -/
noncomputable def paperTerminalCost (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : ℝ :=
  @ite ℝ (X = ∅) (Classical.propDecidable _) 0 (activeTerminalCost N containerDim boxDim X)

theorem paperTerminalCost_def (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    paperTerminalCost N containerDim boxDim X =
      @ite ℝ (X = ∅) (Classical.propDecidable _) 0 (activeTerminalCost N containerDim boxDim X) :=
  rfl

@[simp]
theorem paperTerminalCost_empty (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    paperTerminalCost N containerDim boxDim ∅ = 0 := by
  rw [paperTerminalCost_def, ite_eq_left rfl]

/-- On any nonempty available-box set, `paperTerminalCost` agrees with `activeTerminalCost`. -/
theorem paperTerminalCost_of_nonempty (N : ℕ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    {X : Finset ι} (hX : X.Nonempty) :
    paperTerminalCost N containerDim boxDim X = activeTerminalCost N containerDim boxDim X := by
  rw [paperTerminalCost_def, ite_eq_right hX.ne_empty]

/-- Boundary discrepancy on the empty available-box set: for every horizon $N \ge 1$, the active
terminal cost `activeTerminalCost` evaluates to $1/N > 0$ at $\emptyset$, whereas the conflated
terminal cost `paperTerminalCost` evaluates to $0$. -/
theorem activeTerminalCost_empty_ne_paperTerminalCost {N : ℕ} (hN : 1 ≤ N)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    activeTerminalCost N containerDim boxDim (∅ : Finset ι) ≠
      paperTerminalCost N containerDim boxDim (∅ : Finset ι) := by
  rw [activeTerminalCost_empty, paperTerminalCost_empty]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  exact (one_div_pos.mpr hNpos).ne'

end CostFunctions

/-! ### Section 2: Controlled Absorbed-MDP Trajectory and Stopping-Time Equivalence -/

section TrajectoryAndStopping

/-- Controlled absorbed-MDP state trajectory on `Option S`: active (`some (X t ω)`) from period
`1` until the first load action `π t ω = 0`, after which the process stays absorbed at `none`. -/
def mdpTrajectory {Ω S : Type*} (X : ℕ → Ω → S) (π : ℕ → Ω → Fin 2) :
    ℕ → Ω → Option S
  | 0 => fun ω ↦ some (X 0 ω)
  | 1 => fun ω ↦ some (X 1 ω)
  | t + 2 => fun ω ↦
      match mdpTrajectory X π (t + 1) ω with
      | none => none
      | some _ => if π (t + 1) ω = 0 then none else some (X (t + 2) ω)

@[simp]
theorem mdpTrajectory_zero {Ω S : Type*} (X : ℕ → Ω → S) (π : ℕ → Ω → Fin 2) (ω : Ω) :
    mdpTrajectory X π 0 ω = some (X 0 ω) :=
  rfl

@[simp]
theorem mdpTrajectory_one {Ω S : Type*} (X : ℕ → Ω → S) (π : ℕ → Ω → Fin 2) (ω : Ω) :
    mdpTrajectory X π 1 ω = some (X 1 ω) :=
  rfl

/-- One-step transition identity for `mdpTrajectory` at any period $t \ge 1$. -/
theorem mdpTrajectory_succ_of_pos {Ω S : Type*} (X : ℕ → Ω → S) (π : ℕ → Ω → Fin 2)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    mdpTrajectory X π (t + 1) ω =
      match mdpTrajectory X π t ω with
      | none => none
      | some _ => if π t ω = 0 then none else some (X (t + 1) ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Total pathwise cost of a policy `π` under the absorbed-MDP cost structure across the horizon
`N`. -/
noncomputable def totalMdpCost {Ω ι : Type*} (N : ℕ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2)
    (ω : Ω) : ℝ :=
  (∑ t ∈ nonTerminalPeriods N,
      mdpStageCost N containerDim boxDim μ (mdpTrajectory X π t ω) (π t ω)) +
    mdpTerminalCost N containerDim boxDim (mdpTrajectory X π N ω)

theorem totalMdpCost_def {Ω ι : Type*} (N : ℕ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2)
    (ω : Ω) :
    totalMdpCost N containerDim boxDim μ X π ω =
      (∑ t ∈ nonTerminalPeriods N,
          mdpStageCost N containerDim boxDim μ (mdpTrajectory X π t ω) (π t ω)) +
        mdpTerminalCost N containerDim boxDim (mdpTrajectory X π N ω) :=
  rfl

/-- State trajectory on `Finset ι` that transitions to `∅` upon loading (`π t ω = 0`) and remains
at `∅` thereafter. -/
def paperTrajectory {Ω ι : Type*} (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2)
    (t : ℕ) (ω : Ω) : Finset ι :=
  (mdpTrajectory X π t ω).getD ∅

theorem paperTrajectory_def {Ω ι : Type*} (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2)
    (t : ℕ) (ω : Ω) :
    paperTrajectory X π t ω = (mdpTrajectory X π t ω).getD ∅ :=
  rfl

@[simp]
theorem paperTrajectory_one {Ω ι : Type*} (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2) (ω : Ω) :
    paperTrajectory X π 1 ω = X 1 ω :=
  rfl

/-- Total pathwise cost under the empty-set-conflated trajectory where stopping transitions to `∅`
and costs are evaluated by `paperStageCost` and `paperTerminalCost`. -/
noncomputable def paperTrajectoryCost {Ω ι : Type*} (N : ℕ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2)
    (ω : Ω) : ℝ :=
  (∑ t ∈ nonTerminalPeriods N,
      paperStageCost N containerDim boxDim μ (paperTrajectory X π t ω) (π t ω)) +
    paperTerminalCost N containerDim boxDim (paperTrajectory X π N ω)

theorem paperTrajectoryCost_def {Ω ι : Type*} (N : ℕ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2)
    (ω : Ω) :
    paperTrajectoryCost N containerDim boxDim μ X π ω =
      (∑ t ∈ nonTerminalPeriods N,
          paperStageCost N containerDim boxDim μ (paperTrajectory X π t ω) (π t ω)) +
        paperTerminalCost N containerDim boxDim (paperTrajectory X π N ω) :=
  rfl

/-- Pathwise optimal-stopping cost over a horizon of `N` periods with non-terminal stopping penalty
`stopPenalty` and terminal holding penalty `termPenalty`. -/
noncomputable def generalStoppingCost {Ω S : Type*} (N : ℕ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (τ : Ω → ℕ) (ω : Ω) : ℝ :=
  if τ ω < N then (τ ω : ℝ) / (N : ℝ) + stopPenalty (X (τ ω) ω)
  else 1 + termPenalty (X N ω)

theorem generalStoppingCost_def {Ω S : Type*} (N : ℕ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (τ : Ω → ℕ) (ω : Ω) :
    generalStoppingCost N stopPenalty termPenalty X τ ω =
      if τ ω < N then (τ ω : ℝ) / (N : ℝ) + stopPenalty (X (τ ω) ω)
      else 1 + termPenalty (X N ω) :=
  rfl

/-- Pathwise optimal-stopping cost specialized to the container loading empty-volume and
multi-container terminal penalties. -/
noncomputable def clptacStoppingCost {Ω ι : Type*} (N : ℕ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : ℕ → Ω → Finset ι) (τ : Ω → ℕ) (ω : Ω) : ℝ :=
  generalStoppingCost N
    (fun s ↦ μ * emptyVolumeFraction containerDim boxDim s)
    (fun s ↦ cuboidVolume containerDim *
      (⌈unloadedVolume containerDim boxDim s / cuboidVolume containerDim⌉ : ℝ))
    X τ ω

theorem clptacStoppingCost_def {Ω ι : Type*} (N : ℕ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : ℕ → Ω → Finset ι) (τ : Ω → ℕ) (ω : Ω) :
    clptacStoppingCost N containerDim boxDim μ X τ ω =
      generalStoppingCost N
        (fun s ↦ μ * emptyVolumeFraction containerDim boxDim s)
        (fun s ↦ cuboidVolume containerDim *
          (⌈unloadedVolume containerDim boxDim s / cuboidVolume containerDim⌉ : ℝ))
        X τ ω :=
  rfl

/-- First non-terminal period in which policy `π` selects the load decision `0`, or the terminal
period `N` if `π` waits throughout all non-terminal periods. -/
def policyStoppingTime {Ω : Type*} (N : ℕ) (π : ℕ → Ω → Fin 2) (ω : Ω) : ℕ :=
  if h : ((nonTerminalPeriods N).filter (fun t ↦ π t ω = 0)).Nonempty then
    ((nonTerminalPeriods N).filter (fun t ↦ π t ω = 0)).min' h
  else N

theorem policyStoppingTime_def {Ω : Type*} (N : ℕ) (π : ℕ → Ω → Fin 2) (ω : Ω) :
    policyStoppingTime N π ω =
      if h : ((nonTerminalPeriods N).filter (fun t ↦ π t ω = 0)).Nonempty then
        ((nonTerminalPeriods N).filter (fun t ↦ π t ω = 0)).min' h
      else N :=
  rfl

/-- Decision policy induced by a stopping time `τ`: load (`0`) once `τ ω ≤ t` and wait (`1`)
beforehand. -/
def stoppingTimePolicy {Ω : Type*} (τ : Ω → ℕ) (t : ℕ) (ω : Ω) : Fin 2 :=
  if τ ω ≤ t then 0 else 1

theorem stoppingTimePolicy_def {Ω : Type*} (τ : Ω → ℕ) (t : ℕ) (ω : Ω) :
    stoppingTimePolicy τ t ω = if τ ω ≤ t then 0 else 1 :=
  rfl

/-- A decision policy `π` is adapted to filtration `ℱ` on horizon `N` if the load-decision event
`{ω | π t ω = 0}` is `ℱ t`-measurable at every non-terminal period `t ∈ nonTerminalPeriods N`. -/
def IsAdaptedPolicy {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (N : ℕ) (π : ℕ → Ω → Fin 2) : Prop :=
  ∀ t ∈ nonTerminalPeriods N, MeasurableSet[ℱ t] {ω | π t ω = 0}

theorem isAdaptedPolicy_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (N : ℕ) (π : ℕ → Ω → Fin 2) :
    IsAdaptedPolicy ℱ N π =
      ∀ t ∈ nonTerminalPeriods N, MeasurableSet[ℱ t] {ω | π t ω = 0} :=
  rfl

@[simp, grind =]
theorem isAdaptedPolicy_iff {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {N : ℕ} {π : ℕ → Ω → Fin 2} :
    IsAdaptedPolicy ℱ N π ↔
      ∀ t ∈ nonTerminalPeriods N, MeasurableSet[ℱ t] {ω | π t ω = 0} :=
  Iff.rfl

/-- A random time `τ : Ω → ℕ` is a horizon-bounded stopping time for filtration `ℱ` on horizon `N`
if `τ` (viewed in `WithTop ℕ`) is an `ℱ`-stopping time taking values in `timePeriods N`. -/
def IsHorizonStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (N : ℕ) (τ : Ω → ℕ) : Prop :=
  IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ)) ∧ ∀ ω, τ ω ∈ timePeriods N

theorem isHorizonStoppingTime_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (N : ℕ) (τ : Ω → ℕ) :
    IsHorizonStoppingTime ℱ N τ =
      (IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ)) ∧ ∀ ω, τ ω ∈ timePeriods N) :=
  rfl

@[simp, grind =]
theorem isHorizonStoppingTime_iff {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {N : ℕ} {τ : Ω → ℕ} :
    IsHorizonStoppingTime ℱ N τ ↔
      IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ)) ∧ ∀ ω, τ ω ∈ timePeriods N :=
  Iff.rfl

/-- For every horizon $N \ge 1$, `policyStoppingTime N π ω` lies in `timePeriods N`. -/
theorem policyStoppingTime_mem_timePeriods {Ω : Type*} {N : ℕ} (hN : 1 ≤ N)
    (π : ℕ → Ω → Fin 2) (ω : Ω) :
    policyStoppingTime N π ω ∈ timePeriods N := by
  rw [policyStoppingTime_def]
  split_ifs with hne
  · exact nonTerminalPeriods_subset_timePeriods N
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  · exact mem_timePeriods_iff.mpr ⟨hN, le_rfl⟩

private lemma policyStoppingTime_le_iff_of_lt {Ω : Type*} {N k : ℕ} (hk : k < N)
    (π : ℕ → Ω → Fin 2) (ω : Ω) :
    policyStoppingTime N π ω ≤ k ↔ ∃ t ∈ nonTerminalPeriods N, t ≤ k ∧ π t ω = 0 := by
  rw [policyStoppingTime_def]
  split_ifs with hne
  · constructor
    · intro hle
      have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      exact ⟨_, hmem.1, hle, hmem.2⟩
    · rintro ⟨t, ht, htk, hπ⟩
      exact (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, hπ⟩)).trans htk
  · constructor
    · intro hle; exact False.elim (not_lt_of_ge hle hk)
    · rintro ⟨t, ht, _, hπ⟩
      exact absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hπ⟩⟩ hne

theorem policy_eq_zero_of_policyStoppingTime_lt {Ω : Type*} {N : ℕ}
    {π : ℕ → Ω → Fin 2} {ω : Ω} (hlt : policyStoppingTime N π ω < N) :
    π (policyStoppingTime N π ω) ω = 0 := by
  rw [policyStoppingTime_def] at hlt ⊢
  by_cases hne : ((nonTerminalPeriods N).filter (fun t ↦ π t ω = 0)).Nonempty
  · rw [dite_eq_left hne]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · rw [dite_eq_right hne] at hlt; exact absurd hlt (lt_irrefl N)

theorem policy_ne_zero_of_lt_policyStoppingTime {Ω : Type*} {N t : ℕ}
    {π : ℕ → Ω → Fin 2} {ω : Ω} (ht : t ∈ nonTerminalPeriods N)
    (hlt : t < policyStoppingTime N π ω) :
    π t ω ≠ 0 := by
  intro h0
  rw [policyStoppingTime_def] at hlt
  have hmem : t ∈ (nonTerminalPeriods N).filter (fun s ↦ π s ω = 0) :=
    Finset.mem_filter.mpr ⟨ht, h0⟩
  have hne : ((nonTerminalPeriods N).filter (fun s ↦ π s ω = 0)).Nonempty := ⟨t, hmem⟩
  rw [dite_eq_left hne] at hlt
  exact (not_lt_of_ge (Finset.min'_le _ t hmem)) hlt

/-- Every adapted policy induces a horizon-bounded stopping time. -/
theorem isHorizonStoppingTime_policyStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N) {π : ℕ → Ω → Fin 2}
    (hπ : IsAdaptedPolicy ℱ N π) :
    IsHorizonStoppingTime ℱ N (policyStoppingTime N π) := by
  refine ⟨fun k ↦ ?_, fun ω ↦ policyStoppingTime_mem_timePeriods hN π ω⟩
  have heq_set : {ω | (policyStoppingTime N π ω : WithTop ℕ) ≤ (k : WithTop ℕ)} =
      {ω | policyStoppingTime N π ω ≤ k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_le]
  change MeasurableSet[ℱ k] {ω | (policyStoppingTime N π ω : WithTop ℕ) ≤ (k : WithTop ℕ)}
  rw [heq_set]
  by_cases hk : k < N
  · have hset : {ω | policyStoppingTime N π ω ≤ k} =
        ⋃ t ∈ ((nonTerminalPeriods N).filter (· ≤ k) : Set ℕ), {ω | π t ω = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, policyStoppingTime_le_iff_of_lt hk, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_filter, exists_prop]
      exact ⟨fun ⟨t, ht, htk, h0⟩ ↦ ⟨t, ⟨ht, htk⟩, h0⟩,
        fun ⟨t, ⟨ht, htk⟩, h0⟩ ↦ ⟨t, ht, htk, h0⟩⟩
    rw [hset]
    refine MeasurableSet.biUnion (Set.to_countable _) fun t ht ↦ ?_
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htN, htk⟩
    exact ℱ.mono htk _ (hπ t htN)
  · have hset : {ω | policyStoppingTime N π ω ≤ k} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hle := (mem_timePeriods_iff.mp (policyStoppingTime_mem_timePeriods hN π ω)).2
      omega
    rw [hset]
    exact MeasurableSet.univ

/-- Every horizon-bounded stopping time induces an adapted policy. -/
theorem isAdaptedPolicy_stoppingTimePolicy {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {N : ℕ} {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) :
    IsAdaptedPolicy ℱ N (stoppingTimePolicy τ) := by
  intro t _
  have hset : {ω | stoppingTimePolicy τ t ω = 0} = {ω | (τ ω : WithTop ℕ) ≤ t} := by
    ext ω; simp [stoppingTimePolicy]
  rw [hset]
  exact hτ.1 t

/-- Recovering a horizon-valued stopping time from its induced policy. -/
theorem policyStoppingTime_stoppingTimePolicy {Ω : Type*} {N : ℕ} {τ : Ω → ℕ}
    (ω : Ω) (hτ : τ ω ∈ timePeriods N) :
    policyStoppingTime N (stoppingTimePolicy τ) ω = τ ω := by
  rcases mem_timePeriods_iff.mp hτ with ⟨h1, hN⟩
  rw [policyStoppingTime_def]
  by_cases hlt : τ ω < N
  · have hmem : τ ω ∈ (nonTerminalPeriods N).filter (fun t ↦ stoppingTimePolicy τ t ω = 0) :=
      Finset.mem_filter.mpr ⟨mem_nonTerminalPeriods_iff.mpr ⟨h1, hlt⟩, by simp [stoppingTimePolicy]⟩
    have hne : ((nonTerminalPeriods N).filter
        (fun t ↦ stoppingTimePolicy τ t ω = 0)).Nonempty := ⟨τ ω, hmem⟩
    rw [dite_eq_left hne]
    refine le_antisymm (Finset.min'_le _ (τ ω) hmem) ?_
    have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    rw [stoppingTimePolicy_def] at hmin_mem
    by_contra hnot
    rw [ite_eq_right hnot] at hmin_mem
    exact one_ne_zero hmin_mem
  · have hemp : ¬ ((nonTerminalPeriods N).filter
        (fun t ↦ stoppingTimePolicy τ t ω = 0)).Nonempty := by
      rintro ⟨t, ht⟩
      rcases Finset.mem_filter.mp ht with ⟨htN, h0⟩
      have hlt_t := (mem_nonTerminalPeriods_iff.mp htN).2
      have hle_t : τ ω ≤ t := by simpa [stoppingTimePolicy] using h0
      omega
    rw [dite_eq_right hemp]
    omega

private lemma mdpTrajectory_eq_ite_policyStoppingTime {Ω S : Type*} {N : ℕ} (hN : 1 ≤ N)
    (X : ℕ → Ω → S) (π : ℕ → Ω → Fin 2) (ω : Ω) {t : ℕ} (ht : t ∈ timePeriods N) :
    mdpTrajectory X π t ω = if t ≤ policyStoppingTime N π ω then some (X t ω) else none := by
  rcases mem_timePeriods_iff.mp ht with ⟨ht1, htN⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
  induction m with
  | zero =>
    have h1 : 1 ≤ policyStoppingTime N π ω :=
      (mem_timePeriods_iff.mp (policyStoppingTime_mem_timePeriods hN π ω)).1
    simp [h1]
  | succ m ih =>
    have hm_pos : 1 ≤ 1 + m := by omega
    have hm_lt : 1 + m < N := by omega
    have hm_mem : 1 + m ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨hm_pos, hm_lt.le⟩
    have hm_nt : 1 + m ∈ nonTerminalPeriods N := mem_nonTerminalPeriods_iff.mpr ⟨hm_pos, hm_lt⟩
    have hstep := mdpTrajectory_succ_of_pos X π hm_pos ω
    have hih := ih hm_mem hm_pos hm_lt.le
    have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hadd, hstep, hih]
    by_cases hle : (1 + m) + 1 ≤ policyStoppingTime N π ω
    · have hlt_prev : 1 + m < policyStoppingTime N π ω := by omega
      rw [ite_eq_left hlt_prev.le, ite_eq_left hle]
      exact ite_eq_right (policy_ne_zero_of_lt_policyStoppingTime hm_nt hlt_prev)
    · rw [ite_eq_right hle]
      by_cases hprev : 1 + m ≤ policyStoppingTime N π ω
      · rw [ite_eq_left hprev]
        have heq : policyStoppingTime N π ω = 1 + m := by omega
        have h0 : π (1 + m) ω = 0 := heq ▸ policy_eq_zero_of_policyStoppingTime_lt (by omega)
        exact ite_eq_left h0
      · rw [ite_eq_right hprev]

/-- Exact pathwise equivalence between the absorbed-MDP total objective and the optimal-stopping
cost evaluated at `policyStoppingTime N π`. -/
theorem totalMdpCost_eq_clptacStoppingCost {Ω ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2) (ω : Ω) :
    totalMdpCost N containerDim boxDim μ X π ω =
      clptacStoppingCost N containerDim boxDim μ X (policyStoppingTime N π) ω := by
  set τ := policyStoppingTime N π ω
  have hτ_mem : τ ∈ timePeriods N := policyStoppingTime_mem_timePeriods hN π ω
  rcases mem_timePeriods_iff.mp hτ_mem with ⟨hτ1, hτN⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [totalMdpCost_def, clptacStoppingCost_def, generalStoppingCost_def]
  have hterm_traj :=
    mdpTrajectory_eq_ite_policyStoppingTime hN X π ω (mem_timePeriods_iff.mpr ⟨hN, le_rfl⟩)
  by_cases hlt : τ < N
  · rw [ite_eq_left hlt, hterm_traj, ite_eq_right (by omega : ¬ (N ≤ τ)),
      mdpTerminalCost_none, add_zero]
    have hsum_congr :
        ∑ t ∈ nonTerminalPeriods N,
          mdpStageCost N containerDim boxDim μ (mdpTrajectory X π t ω) (π t ω) =
        ∑ t ∈ nonTerminalPeriods N,
          ((if t ≤ τ then 1 / (N : ℝ) else 0) +
            (if t = τ then μ * emptyVolumeFraction containerDim boxDim (X τ ω) else 0)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [mdpTrajectory_eq_ite_policyStoppingTime hN X π ω
        (nonTerminalPeriods_subset_timePeriods N ht)]
      rcases lt_trichotomy t τ with hlt_t | hEq | hgt_t
      · have hne0 : π t ω ≠ 0 := policy_ne_zero_of_lt_policyStoppingTime ht hlt_t
        have h1 : π t ω = 1 := Fin.ext (by
          have := (π t ω).isLt
          have : (π t ω).1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          omega)
        rw [ite_eq_left hlt_t.le, ite_eq_left hlt_t.le, ite_eq_right hlt_t.ne,
          mdpStageCost_some, h1, activeStageCost_one, add_zero]
      · have h0 : π τ ω = 0 := policy_eq_zero_of_policyStoppingTime_lt hlt
        rw [hEq, ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_left rfl,
          mdpStageCost_some, h0, activeStageCost_zero]
      · rw [ite_eq_right (not_le_of_gt hgt_t), ite_eq_right (not_le_of_gt hgt_t),
          ite_eq_right hgt_t.ne', mdpStageCost_none, add_zero]
    rw [hsum_congr, Finset.sum_add_distrib]
    have hfirst :
        ∑ t ∈ nonTerminalPeriods N, (if t ≤ τ then 1 / (N : ℝ) else 0) = (τ : ℝ) / (N : ℝ) := by
      rw [← Finset.sum_filter]
      have hflt : (nonTerminalPeriods N).filter (· ≤ τ) = Finset.Icc 1 τ := by
        ext s; simp only [Finset.mem_filter, mem_nonTerminalPeriods_iff, Finset.mem_Icc]; omega
      rw [hflt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : τ + 1 - 1 = τ := by omega
      rw [hcard, mul_one_div]
    have hsecond :
        ∑ t ∈ nonTerminalPeriods N,
          (if t = τ then μ * emptyVolumeFraction containerDim boxDim (X τ ω) else 0) =
        μ * emptyVolumeFraction containerDim boxDim (X τ ω) := by
      rw [Finset.sum_ite_eq' (nonTerminalPeriods N) τ]
      exact ite_eq_left (mem_nonTerminalPeriods_iff.mpr ⟨hτ1, hlt⟩)
    rw [hfirst, hsecond]
  · rw [ite_eq_right hlt]
    have hτ_eq : τ = N := by omega
    rw [hterm_traj, ite_eq_left (by omega : N ≤ τ), mdpTerminalCost_some, activeTerminalCost_def]
    have hsum_wait :
        ∑ t ∈ nonTerminalPeriods N,
          mdpStageCost N containerDim boxDim μ (mdpTrajectory X π t ω) (π t ω) =
        ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
      have hcongr :
          ∑ t ∈ nonTerminalPeriods N,
            mdpStageCost N containerDim boxDim μ (mdpTrajectory X π t ω) (π t ω) =
          ∑ _t ∈ nonTerminalPeriods N, (1 / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht_lt : t < τ := by have := (mem_nonTerminalPeriods_iff.mp ht).2; omega
        have htraj := mdpTrajectory_eq_ite_policyStoppingTime hN X π ω
          (nonTerminalPeriods_subset_timePeriods N ht)
        have hne0 : π t ω ≠ 0 := policy_ne_zero_of_lt_policyStoppingTime ht ht_lt
        have h1 : π t ω = 1 := Fin.ext (by
          have := (π t ω).isLt
          have : (π t ω).1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          omega)
        rw [htraj, ite_eq_left ht_lt.le, mdpStageCost_some, h1, activeStageCost_one]
      rw [hcongr, Finset.sum_const, nonTerminalPeriods_def, Nat.card_Ico, nsmul_eq_mul,
        mul_one_div]
    rw [hsum_wait, ← add_assoc]
    have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by norm_cast; exact Nat.sub_add_cancel hN
    rw [← add_div, hsub, div_self hNne]

/-- Evaluating the absorbed-MDP objective on `stoppingTimePolicy τ` recovers `clptacStoppingCost`
at `τ`. -/
theorem totalMdpCost_stoppingTimePolicy {Ω ι : Type*} {N : ℕ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) {τ : Ω → ℕ} {ω : Ω} (hτ : τ ω ∈ timePeriods N) :
    totalMdpCost N containerDim boxDim μ X (stoppingTimePolicy τ) ω =
      clptacStoppingCost N containerDim boxDim μ X τ ω := by
  have hN : 1 ≤ N := by rcases mem_timePeriods_iff.mp hτ with ⟨h1, h2⟩; omega
  rw [totalMdpCost_eq_clptacStoppingCost hN containerDim boxDim μ X (stoppingTimePolicy τ) ω,
    clptacStoppingCost_def, generalStoppingCost_def, clptacStoppingCost_def,
    generalStoppingCost_def, policyStoppingTime_stoppingTimePolicy ω hτ]

/-- Whenever the available-box state `X t ω` is nonempty at every period `t ∈ timePeriods N`, the
empty-set-conflated trajectory cost `paperTrajectoryCost` coincides with `totalMdpCost`. -/
theorem paperTrajectoryCost_eq_totalMdpCost_of_nonempty {Ω ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) (π : ℕ → Ω → Fin 2) {ω : Ω}
    (hne : ∀ t ∈ timePeriods N, (X t ω).Nonempty) :
    paperTrajectoryCost N containerDim boxDim μ X π ω =
      totalMdpCost N containerDim boxDim μ X π ω := by
  rw [paperTrajectoryCost_def, totalMdpCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [paperTrajectory_def, mdpTrajectory_eq_ite_policyStoppingTime hN X π ω
      (nonTerminalPeriods_subset_timePeriods N ht)]
    split_ifs
    · exact paperStageCost_of_nonempty N containerDim boxDim μ
        (hne t (nonTerminalPeriods_subset_timePeriods N ht)) (π t ω)
    · simp
  · rw [paperTrajectory_def, mdpTrajectory_eq_ite_policyStoppingTime hN X π ω
      (mem_timePeriods_iff.mpr ⟨hN, le_rfl⟩)]
    split_ifs
    · exact paperTerminalCost_of_nonempty N containerDim boxDim
        (hne N (mem_timePeriods_iff.mpr ⟨hN, le_rfl⟩))
    · simp

end TrajectoryAndStopping

end Papers.arxiv_1907_06701
