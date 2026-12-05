module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jafarzadeh, Cody Fleming, "Learning
   Model Predictive Control for Connected Autonomous Vehicles", arXiv:1908.02879v1,
   https://arxiv.org/abs/1908.02879. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02879.PlatoonMPC

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short Range Learning Model Predictive Control

Formalization under standard Lean axioms of the Short Range Learning Model Predictive Control
(SR-LMPC) formulation for connected autonomous vehicle platoons from Section IV-A
(`lmpc_cavs.tex`, lines 1–149; Assumptions 1–2, Eqs. (16)–(25)) of Hassan Jafarzadeh and Cody
Fleming, *Learning Model Predictive Control for Connected Autonomous Vehicles*
(`arXiv:1908.02879v1`):

1. **Dynamic safe set (`dynamicSafeSet`)**: inductive construction of $\mathcal{DS}^L$ over
   iteration index $L \in \mathbb{N}$ from stored horizon-$N$ trajectories (`k ∈ Fin N`, steps
   $1, \dots, N$), with base/step equations, membership equivalence, monotonicity across
   iterations, and safe-state inclusion.
2. **Backward cost-to-go recurrence (`backwardCostToGo`, `l1TerminalApprox`)**: backward
   dynamic-programming evaluation $q(\eta) = z(\eta) + q(\eta + 1)$ from terminal cost
   $q(N) = \mathrm{termVal}$, closed-form tail sum identity, nonnegativity, antitone ordering in
   time-to-go, and $\ell_1$-norm terminal approximation.
3. **Short-range MINLP formulation (`SrLmpcSpec`, `srHorizonStates`, `IsBinarySimplexSelector`,
   `IsSrLmpcMinlpFeasible`, `srLmpcMinlpCost`, `IsSrLmpcMinlpOptimal`)**: shortened $\nu$-step
   receding-horizon rollout, quadratic tracking/control objective, TTC safety, coordinate box
   constraints, and binary terminal selection across stored trajectories.
4. **Selection uniqueness, discrete equivalence, and receding-horizon shift**: unique unit-entry
   selection (`existsUnique_one_of_binary_simplex`), terminal state and cost collapse
   (`srLmpc_terminal_selection_eq`), exact equivalence with discrete pair selection
   (`srLmpc_minlp_iff_discrete_terminal`), initial window feasibility at $\tau = 0$
   (`srLmpc_feasible_at_tau_zero`), and one-step receding-horizon shift from $\tau$ to $\tau + 1$
   with Bellman cost decrease (`srLmpc_receding_horizon_shift`).
5. **Non-degenerate two-state witness (`srLmpc_witness_feasible`)**: concrete 2-state longitudinal
   platoon instance with $N = 4$, $\nu = 2$, $L = 2$.

## Main declarations

- `Papers.arxiv_1908_02879.dynamicSafeSet`, `dynamicSafeSet_zero`, `dynamicSafeSet_succ`,
  `mem_dynamicSafeSet_iff`, `dynamicSafeSet_mono`, `dynamicSafeSet_subset_safeState`.
- `Papers.arxiv_1908_02879.backwardCostToGo`, `backwardCostToGo_last`,
  `backwardCostToGo_castSucc`, `backwardCostToGo_eq_sum`, `backwardCostToGo_nonneg`,
  `backwardCostToGo_antitone`, `l1TerminalApprox`, `l1TerminalApprox_nonneg`,
  `l1TerminalApprox_self`.
- `Papers.arxiv_1908_02879.SrLmpcSpec`, `Papers.arxiv_1908_02879.srHorizonStates`,
  `srHorizonStates_zero`, `srHorizonStates_succ`, `eq_srHorizonStates_iff`,
  `Papers.arxiv_1908_02879.IsBinarySimplexSelector`,
  `Papers.arxiv_1908_02879.IsSrLmpcMinlpFeasible`,
  `Papers.arxiv_1908_02879.srLmpcMinlpCost`,
  `Papers.arxiv_1908_02879.IsSrLmpcMinlpOptimal`.
- `Papers.arxiv_1908_02879.existsUnique_one_of_binary_simplex`,
  `Papers.arxiv_1908_02879.srLmpc_terminal_selection_eq`,
  `Papers.arxiv_1908_02879.srLmpc_minlp_iff_discrete_terminal`,
  `Papers.arxiv_1908_02879.srLmpc_feasible_at_tau_zero`,
  `Papers.arxiv_1908_02879.srLmpc_receding_horizon_shift`,
  `Papers.arxiv_1908_02879.srLmpc_witness_feasible`.

## Source correspondence

In `lmpc_cavs.tex` (Section IV-A, lines 1–149):
- **Preceding-vehicle optimal trajectory (Assumption 1, Eq. (16)) & initial trajectory
  (Assumption 2, Eqs. (17a)–(17b))**: `IsStoredTrajFeasible`.
- **Dynamic safe set (Eq. (18))**: `dynamicSafeSet` and its inductive/order API.
- **Backward cost-to-go (Eq. (19), lines 69–74)**: `backwardCostToGo`, `l1TerminalApprox`.
- **Short-range MINLP (Eqs. (20), (21a)–(21c), (22))**: `SrLmpcSpec`, `srHorizonStates`,
  `IsBinarySimplexSelector`, `IsSrLmpcMinlpFeasible`, `srLmpcMinlpCost`, `IsSrLmpcMinlpOptimal`,
  `srPredictedStateSeq`, `srPlannedControlSeq`.
- **Terminal state selection (Eq. (23))**: `existsUnique_one_of_binary_simplex`,
  `srLmpc_terminal_selection_eq`, `srLmpc_minlp_iff_discrete_terminal`.
- **Receding-horizon execution & closed-loop trajectory (Eqs. (24)–(25))**: `srAppliedControl`,
  `srNextState`, `srLmpc_feasible_at_tau_zero`, `srLmpc_receding_horizon_shift`,
  `srClosedLoopStates`, `srClosedLoopControls`.

## Formalization notes

Clarifies the horizon index range $k \in \{t + \tau, \dots, t + \tau + \nu\}$ (printed with a sign
typo $t + \tau - \nu$ at `lmpc_cavs.tex`, line 88).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_1908_02879

/-! ### Dynamic Safe Set -/

section DynamicSafeSet

/-- Dynamic safe set $\mathcal{DS}^L$ built inductively over `L : ℕ` from stored iteration
trajectories `xTraj` at predicted steps `1, ..., N` (`k.succ` for `k : Fin N`) satisfying
`trajFeas`. -/
def dynamicSafeSet {n N : ℕ} (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (trajFeas : ℕ → Prop) : ℕ → Set (EuclideanSpace ℝ (Fin n))
  | 0 => {x | trajFeas 0 ∧ ∃ k : Fin N, xTraj 0 k.succ = x}
  | L + 1 => {x | trajFeas (L + 1) ∧ ∃ k : Fin N, xTraj (L + 1) k.succ = x} ∪
      dynamicSafeSet xTraj trajFeas L

/-- Definitional unfolding of `dynamicSafeSet`. -/
theorem dynamicSafeSet_def {n N : ℕ} (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (trajFeas : ℕ → Prop) (L : ℕ) :
    dynamicSafeSet xTraj trajFeas L = Nat.rec
      {x | trajFeas 0 ∧ ∃ k : Fin N, xTraj 0 k.succ = x}
      (fun j acc ↦ {x | trajFeas (j + 1) ∧ ∃ k : Fin N, xTraj (j + 1) k.succ = x} ∪ acc) L := by
  induction L with | zero => rfl | succ L ih => simp only [dynamicSafeSet, ih]

/-- Base case `L = 0` of `dynamicSafeSet`. -/
@[simp, grind =]
lemma dynamicSafeSet_zero {n N : ℕ} (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (trajFeas : ℕ → Prop) :
    dynamicSafeSet xTraj trajFeas 0 = {x | trajFeas 0 ∧ ∃ k : Fin N, xTraj 0 k.succ = x} := rfl

/-- Inductive step `L + 1` of `dynamicSafeSet`. -/
@[simp, grind =]
lemma dynamicSafeSet_succ {n N : ℕ} (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (trajFeas : ℕ → Prop) (L : ℕ) :
    dynamicSafeSet xTraj trajFeas (L + 1) =
      {x | trajFeas (L + 1) ∧ ∃ k : Fin N, xTraj (L + 1) k.succ = x} ∪
        dynamicSafeSet xTraj trajFeas L := rfl

/-- Pointwise membership characterization of `dynamicSafeSet`. -/
@[grind =]
theorem mem_dynamicSafeSet_iff {n N : ℕ}
    {xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {trajFeas : ℕ → Prop}
    {L : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ dynamicSafeSet xTraj trajFeas L ↔
      ∃ ℓ ≤ L, trajFeas ℓ ∧ ∃ k : Fin N, xTraj ℓ k.succ = x := by
  induction L with
  | zero =>
    rw [dynamicSafeSet_zero, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hf, k, hx⟩ ↦ ⟨0, le_rfl, hf, k, hx⟩, fun ⟨ℓ, hle, hf, k, hx⟩ ↦ ?_⟩
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hle
    exact ⟨hf, k, hx⟩
  | succ L ih =>
    rw [dynamicSafeSet_succ, Set.mem_union, Set.mem_ofPred_eq, ih]
    constructor
    · rintro (⟨hf, k, hx⟩ | ⟨ℓ, hle, hf, k, hx⟩)
      · exact ⟨L + 1, le_rfl, hf, k, hx⟩
      · exact ⟨ℓ, Nat.le_succ_of_le hle, hf, k, hx⟩
    · rintro ⟨ℓ, hle, hf, k, hx⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl ⟨hf, k, hx⟩
      · exact Or.inr ⟨ℓ, Nat.lt_succ_iff.mp hlt, hf, k, hx⟩

/-- Monotonicity of `dynamicSafeSet` across iteration counts: `L₁ ≤ L₂ → DS^{L₁} ⊆ DS^{L₂}`. -/
theorem dynamicSafeSet_mono {n N : ℕ} (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (trajFeas : ℕ → Prop) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    dynamicSafeSet xTraj trajFeas L₁ ⊆ dynamicSafeSet xTraj trajFeas L₂ := by
  intro x hx; obtain ⟨ℓ, hℓ, hf, k, rfl⟩ := mem_dynamicSafeSet_iff.mp hx
  exact mem_dynamicSafeSet_iff.mpr ⟨ℓ, hℓ.trans hL, hf, k, rfl⟩

/-- Every state in `dynamicSafeSet` belongs to `safeState` when all feasible stored
trajectories visit `safeState` at steps `1, ..., N`. -/
theorem dynamicSafeSet_subset_safeState {n N L : ℕ}
    (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (trajFeas : ℕ → Prop)
    (safeState : Set (EuclideanSpace ℝ (Fin n)))
    (hsafe : ∀ ℓ ≤ L, trajFeas ℓ → ∀ k : Fin N, xTraj ℓ k.succ ∈ safeState) :
    dynamicSafeSet xTraj trajFeas L ⊆ safeState := by
  intro x hx; obtain ⟨ℓ, hℓ, hf, k, rfl⟩ := mem_dynamicSafeSet_iff.mp hx; exact hsafe ℓ hℓ hf k

/-- Feasibility predicate for a full horizon-`N` stored trajectory `(x, u)` under dynamics `step`,
leader trajectory `xLead`, TTC thresholds `ttcMin`, and state/control box bounds. -/
def IsStoredTrajFeasible {n m d N : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xLead : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  (∀ k : Fin N, x k.succ = step (x k.castSucc) (u k)) ∧
  (∀ k : Fin (N + 1), (ttcMin k : WithTop ℝ) ≤ timeToCollision pos vel (x k) (xLead k)) ∧
  (∀ k : Fin (N + 1), InBox xMin xMax (x k)) ∧ (∀ k : Fin N, InBox uMin uMax (u k))

/-- Definitional unfolding of `IsStoredTrajFeasible`. -/
theorem isStoredTrajFeasible_def {n m d N : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xLead : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m)) :
    IsStoredTrajFeasible step pos vel xLead ttcMin xMin xMax uMin uMax x u =
      ((∀ k : Fin N, x k.succ = step (x k.castSucc) (u k)) ∧
      (∀ k : Fin (N + 1), (ttcMin k : WithTop ℝ) ≤ timeToCollision pos vel (x k) (xLead k)) ∧
      (∀ k : Fin (N + 1), InBox xMin xMax (x k)) ∧ (∀ k : Fin N, InBox uMin uMax (u k))) := rfl

/-- Pointwise equivalence for `IsStoredTrajFeasible`. -/
@[simp, grind =]
lemma isStoredTrajFeasible_iff {n m d N : ℕ}
    {step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {vel : EuclideanSpace ℝ (Fin n) → ℝ}
    {xLead : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {ttcMin : Fin (N + 1) → ℝ}
    {xMin xMax : EuclideanSpace ℝ (Fin n)} {uMin uMax : EuclideanSpace ℝ (Fin m)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)} {u : Fin N → EuclideanSpace ℝ (Fin m)} :
    IsStoredTrajFeasible step pos vel xLead ttcMin xMin xMax uMin uMax x u ↔
      (∀ k : Fin N, x k.succ = step (x k.castSucc) (u k)) ∧
      (∀ k : Fin (N + 1), (ttcMin k : WithTop ℝ) ≤ timeToCollision pos vel (x k) (xLead k)) ∧
      (∀ k : Fin (N + 1), InBox xMin xMax (x k)) ∧ (∀ k : Fin N, InBox uMin uMax (u k)) :=
  Iff.rfl

/-- Every state in `dynamicSafeSet` built from `IsStoredTrajFeasible` trajectories satisfies
state box constraints and TTC safety at some step `k : Fin N`. -/
theorem dynamicSafeSet_subset_safe_box {n m d N L : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xLead : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (ttcMin : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
    (xTraj : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uTraj : ℕ → Fin N → EuclideanSpace ℝ (Fin m)) :
    dynamicSafeSet xTraj
      (fun ℓ ↦ IsStoredTrajFeasible step pos vel xLead ttcMin xMin xMax uMin uMax
        (xTraj ℓ) (uTraj ℓ)) L ⊆
      {x | InBox xMin xMax x ∧
        ∃ k : Fin N, (ttcMin k.succ : WithTop ℝ) ≤ timeToCollision pos vel x (xLead k.succ)} :=
  dynamicSafeSet_subset_safeState xTraj _ _ fun _ _ hf k ↦ ⟨hf.2.2.1 k.succ, k, hf.2.1 k.succ⟩

end DynamicSafeSet

/-! ### Backward Cost-to-Go Recurrence and L1 Terminal Approximation -/

section BackwardCostToGo

/-- Backward cost-to-go $q_i^\ell(\eta)$ over `η : Fin (N + 1)` computed from terminal cost
`termVal` at `Fin.last N` via $q(\eta) = z(\eta) + q(\eta + 1)$. -/
def backwardCostToGo (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ) (η : Fin (N + 1)) : ℝ :=
  Fin.reverseInduction termVal (fun m acc ↦ stageCost m + acc) η

/-- Definitional unfolding of `backwardCostToGo`. -/
theorem backwardCostToGo_def (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ) (η : Fin (N + 1)) :
    backwardCostToGo N stageCost termVal η =
      Fin.reverseInduction termVal (fun m acc ↦ stageCost m + acc) η := rfl

/-- Terminal boundary condition $q(N) = \mathrm{termVal}$ for `backwardCostToGo`. -/
@[simp, grind =]
theorem backwardCostToGo_last (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ) :
    backwardCostToGo N stageCost termVal (Fin.last N) = termVal :=
  Fin.reverseInduction_last

/-- One-step backward recurrence $q(\eta) = z(\eta) + q(\eta + 1)$ for `η : Fin N`. -/
@[simp, grind =]
theorem backwardCostToGo_castSucc (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ) (η : Fin N) :
    backwardCostToGo N stageCost termVal η.castSucc =
      stageCost η + backwardCostToGo N stageCost termVal η.succ :=
  Fin.reverseInduction_castSucc η

/-- Closed-form sum representation $q(\eta) = \sum_{m \in [\eta, N)} z(m) + \mathrm{termVal}$. -/
theorem backwardCostToGo_eq_sum (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ) (η : Fin (N + 1)) :
    backwardCostToGo N stageCost termVal η =
      (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ η.val ≤ m.val), stageCost m) + termVal := by
  induction η using Fin.reverseInduction with
  | last =>
    have hempty : Finset.univ.filter (fun m : Fin N ↦ (Fin.last N).val ≤ m.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m _ ↦ Nat.not_le.mpr m.isLt
    rw [backwardCostToGo_last, hempty, Finset.sum_empty, zero_add]
  | cast j ih =>
    have hnot : j ∉ Finset.univ.filter (fun m : Fin N ↦ j.succ.val ≤ m.val) := by
      simp [Fin.val_succ]
    have hins : Finset.univ.filter (fun m : Fin N ↦ j.castSucc.val ≤ m.val) =
        insert j (Finset.univ.filter (fun m : Fin N ↦ j.succ.val ≤ m.val)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
    rw [backwardCostToGo_castSucc, ih, hins, Finset.sum_insert hnot, add_assoc]

/-- Nonnegativity of `backwardCostToGo` when stage costs and terminal value are nonnegative. -/
theorem backwardCostToGo_nonneg (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ)
    (hstage : ∀ m : Fin N, 0 ≤ stageCost m) (hterm : 0 ≤ termVal) (η : Fin (N + 1)) :
    0 ≤ backwardCostToGo N stageCost termVal η := by
  rw [backwardCostToGo_eq_sum]
  exact add_nonneg (Finset.sum_nonneg fun m _ ↦ hstage m) hterm

/-- Antitonicity of `backwardCostToGo` with respect to `η : Fin (N + 1)` when stage costs are
nonnegative: earlier states along a trajectory have larger or equal cost-to-go. -/
theorem backwardCostToGo_antitone (N : ℕ) (stageCost : Fin N → ℝ) (termVal : ℝ)
    (hstage : ∀ m : Fin N, 0 ≤ stageCost m) :
    Antitone (backwardCostToGo N stageCost termVal) := by
  intro η₁ η₂ hle
  rw [backwardCostToGo_eq_sum, backwardCostToGo_eq_sum]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦ hstage m) le_rfl
  intro m hm; rw [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, (Fin.le_iff_val_le_val.mp hle).trans hm.2⟩

/-- $\ell_1$-norm terminal cost-to-go approximation $\sum_{r=1}^n |x_r - x_{\mathrm{lead}, r}|$
between ego state `x` and preceding vehicle state `xLead`. -/
def l1TerminalApprox {n : ℕ} (x xLead : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ r : Fin n, |x r - xLead r|

/-- Definitional unfolding of `l1TerminalApprox`. -/
theorem l1TerminalApprox_def {n : ℕ} (x xLead : EuclideanSpace ℝ (Fin n)) :
    l1TerminalApprox x xLead = ∑ r : Fin n, |x r - xLead r| := rfl

/-- Pointwise evaluation identity for `l1TerminalApprox`. -/
lemma l1TerminalApprox_apply {n : ℕ} (x xLead : EuclideanSpace ℝ (Fin n)) :
    l1TerminalApprox x xLead = ∑ r : Fin n, |x r - xLead r| := rfl

/-- Nonnegativity of `l1TerminalApprox`. -/
theorem l1TerminalApprox_nonneg {n : ℕ} (x xLead : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l1TerminalApprox x xLead := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Self-evaluation of `l1TerminalApprox` vanishes. -/
@[simp, grind =]
lemma l1TerminalApprox_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1TerminalApprox x x = 0 := by
  simp only [l1TerminalApprox, sub_self, abs_zero, Finset.sum_const_zero]

end BackwardCostToGo

/-! ### Short-Range LMPC MINLP Formulation -/

section SrLmpcFormulation

/-- Short-Range Learning Model Predictive Control specification over shortened horizon `nu`
with `L` stored historical trajectories of length `N + 1`, state dimension `n`, control
dimension `m`, and spatial dimension `d`. -/
@[ext]
structure SrLmpcSpec (n m d N nu L : ℕ) where
  /-- Discrete-time vehicle transition map $f_i(x, u)$. -/
  step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Spatial position readout mapping vehicle state to $\mathbb{R}^d$. -/
  pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)
  /-- Scalar velocity readout mapping vehicle state to $\mathbb{R}$. -/
  vel : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Current initial state $x_i(t + \tau \mid t)$ at the start of the short-range window. -/
  xInit : EuclideanSpace ℝ (Fin n)
  /-- Predicted preceding-vehicle states $x_{i-1}^*(t + \tau + k \mid t)$ over `Fin (nu + 1)`. -/
  xLead : Fin (nu + 1) → EuclideanSpace ℝ (Fin n)
  /-- Preceding-vehicle state tracking weight matrix $P^1_i$. -/
  P1 : Matrix (Fin n) (Fin n) ℝ
  /-- Control input effort weight matrix $P^2_i$. -/
  P2 : Matrix (Fin m) (Fin m) ℝ
  /-- Minimum required time-to-collision safety threshold $\Gamma_i(t + \tau + k)$. -/
  ttcMin : Fin (nu + 1) → ℝ
  /-- Lower box bound $\underline{x}_i$ on vehicle states. -/
  xMin : EuclideanSpace ℝ (Fin n)
  /-- Upper box bound $\overline{x}_i$ on vehicle states. -/
  xMax : EuclideanSpace ℝ (Fin n)
  /-- Lower box bound $\underline{u}_i$ on control inputs. -/
  uMin : EuclideanSpace ℝ (Fin m)
  /-- Upper box bound $\overline{u}_i$ on control inputs. -/
  uMax : EuclideanSpace ℝ (Fin m)
  /-- Stored historical state trajectories $x_i^\ell(t + \eta \mid t)$ for
  $\ell < L, \eta \le N$. -/
  histStates : Fin L → Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  /-- Stored historical backward cost-to-go values $q_i^\ell(\eta)$ for $\ell < L, \eta \le N$. -/
  histCostToGo : Fin L → Fin (N + 1) → ℝ

/-- Construct a `nu`-step short-range specification at window offset `tau` (`tau + nu ≤ N`) from
full-horizon leader states `xLeadFull`, TTC thresholds `ttcMinFull`, and initial state `xInit`. -/
def SrLmpcSpec.windowAt {n m d N L : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xLeadFull : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 : Matrix (Fin n) (Fin n) ℝ) (P2 : Matrix (Fin m) (Fin m) ℝ)
    (ttcMinFull : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
    (histStates : Fin L → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (histCostToGo : Fin L → Fin (N + 1) → ℝ) (nu tau : ℕ) (htau : tau + nu ≤ N)
    (xInit : EuclideanSpace ℝ (Fin n)) : SrLmpcSpec n m d N nu L where
  step := step; pos := pos; vel := vel; xInit := xInit
  xLead := fun k ↦ xLeadFull ⟨tau + k.1, by omega⟩; P1 := P1; P2 := P2
  ttcMin := fun k ↦ ttcMinFull ⟨tau + k.1, by omega⟩
  xMin := xMin; xMax := xMax; uMin := uMin; uMax := uMax
  histStates := histStates; histCostToGo := histCostToGo

section WindowAtAPI

variable {n m d N L : ℕ}
  (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
  (vel : EuclideanSpace ℝ (Fin n) → ℝ)
  (xLeadFull : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
  (P1 : Matrix (Fin n) (Fin n) ℝ) (P2 : Matrix (Fin m) (Fin m) ℝ)
  (ttcMinFull : Fin (N + 1) → ℝ)
  (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
  (histStates : Fin L → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
  (histCostToGo : Fin L → Fin (N + 1) → ℝ) (nu tau : ℕ) (htau : tau + nu ≤ N)
  (xInit : EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `SrLmpcSpec.windowAt`. -/
theorem SrLmpcSpec.windowAt_def :
    SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull
      xMin xMax uMin uMax histStates histCostToGo nu tau htau xInit =
      { step := step, pos := pos, vel := vel, xInit := xInit,
        xLead := fun k ↦ xLeadFull ⟨tau + k.1, by omega⟩, P1 := P1, P2 := P2,
        ttcMin := fun k ↦ ttcMinFull ⟨tau + k.1, by omega⟩,
        xMin := xMin, xMax := xMax, uMin := uMin, uMax := uMax,
        histStates := histStates, histCostToGo := histCostToGo } := rfl

/-- Transition-map projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_step :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).step = step := rfl

/-- Position-readout projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_pos :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).pos = pos := rfl

/-- Velocity-readout projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_vel :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).vel = vel := rfl

/-- Initial-state projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_xInit :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).xInit = xInit := rfl

/-- Preceding-vehicle trajectory projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_xLead :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).xLead =
      fun k ↦ xLeadFull ⟨tau + k.1, by omega⟩ := rfl

/-- Preceding-vehicle tracking weight projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_P1 :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).P1 = P1 := rfl

/-- Control effort weight projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_P2 :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).P2 = P2 := rfl

/-- Minimum TTC threshold projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_ttcMin :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).ttcMin =
      fun k ↦ ttcMinFull ⟨tau + k.1, by omega⟩ := rfl

/-- Lower state box-bound projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_xMin :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).xMin = xMin := rfl

/-- Upper state box-bound projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_xMax :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).xMax = xMax := rfl

/-- Lower control box-bound projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_uMin :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).uMin = uMin := rfl

/-- Upper control box-bound projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_uMax :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).uMax = uMax := rfl

/-- Stored historical state trajectories projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_histStates :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).histStates = histStates := rfl

/-- Stored historical cost-to-go projection of `SrLmpcSpec.windowAt`. -/
@[simp, grind =] lemma SrLmpcSpec.windowAt_histCostToGo :
    (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull xMin xMax uMin uMax
      histStates histCostToGo nu tau htau xInit).histCostToGo = histCostToGo := rfl

end WindowAtAPI

/-- Shift a `nu`-step short-range specification by one receding-horizon step to new initial state
`xInitNext` with incoming terminal leader state `xLeadNext` and TTC threshold `ttcMinNext`. -/
def SrLmpcSpec.shiftWindow {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (xInitNext xLeadNext : EuclideanSpace ℝ (Fin n)) (ttcMinNext : ℝ) :
    SrLmpcSpec n m d N nu L where
  step := spec.step; pos := spec.pos; vel := spec.vel; xInit := xInitNext
  xLead := fun k ↦ if h : k.1 < nu then spec.xLead ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else xLeadNext
  P1 := spec.P1; P2 := spec.P2
  ttcMin := fun k ↦ if h : k.1 < nu then spec.ttcMin ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else ttcMinNext
  xMin := spec.xMin; xMax := spec.xMax; uMin := spec.uMin; uMax := spec.uMax
  histStates := spec.histStates; histCostToGo := spec.histCostToGo

section ShiftWindowAPI

variable {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
  (xInitNext xLeadNext : EuclideanSpace ℝ (Fin n)) (ttcMinNext : ℝ)

/-- Definitional unfolding of `SrLmpcSpec.shiftWindow`. -/
theorem SrLmpcSpec.shiftWindow_def :
    spec.shiftWindow xInitNext xLeadNext ttcMinNext =
      { step := spec.step, pos := spec.pos, vel := spec.vel, xInit := xInitNext,
        xLead := fun k ↦
          if h : k.1 < nu then spec.xLead ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else xLeadNext,
        P1 := spec.P1, P2 := spec.P2,
        ttcMin := fun k ↦
          if h : k.1 < nu then spec.ttcMin ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else ttcMinNext,
        xMin := spec.xMin, xMax := spec.xMax, uMin := spec.uMin, uMax := spec.uMax,
        histStates := spec.histStates, histCostToGo := spec.histCostToGo } := rfl

/-- Transition-map projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_step :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).step = spec.step := rfl

/-- Position-readout projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_pos :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).pos = spec.pos := rfl

/-- Velocity-readout projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_vel :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).vel = spec.vel := rfl

/-- Initial-state projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_xInit :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).xInit = xInitNext := rfl

/-- Preceding-vehicle trajectory projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_xLead :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).xLead =
      fun k ↦ if h : k.1 < nu then spec.xLead ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else xLeadNext :=
  rfl

/-- Preceding-vehicle tracking weight projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_P1 :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).P1 = spec.P1 := rfl

/-- Control effort weight projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_P2 :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).P2 = spec.P2 := rfl

/-- Minimum TTC threshold projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_ttcMin :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).ttcMin =
      fun k ↦ if h : k.1 < nu then spec.ttcMin ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else ttcMinNext :=
  rfl

/-- Lower state box-bound projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_xMin :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).xMin = spec.xMin := rfl

/-- Upper state box-bound projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_xMax :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).xMax = spec.xMax := rfl

/-- Lower control box-bound projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_uMin :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).uMin = spec.uMin := rfl

/-- Upper control box-bound projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_uMax :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).uMax = spec.uMax := rfl

/-- Stored historical state trajectories projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_histStates :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).histStates = spec.histStates := rfl

/-- Stored historical cost-to-go projection of `SrLmpcSpec.shiftWindow`. -/
@[simp, grind =] lemma SrLmpcSpec.shiftWindow_histCostToGo :
    (spec.shiftWindow xInitNext xLeadNext ttcMinNext).histCostToGo = spec.histCostToGo := rfl

end ShiftWindowAPI

/-- Rolled-out short-range state trajectory $k \mapsto x_i(t + \tau + k \mid t)$ over
`k : Fin (nu + 1)` from `spec.xInit` under `spec.step` and control sequence `u : Fin nu → ℝ^m`. -/
def srHorizonStates {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (k : Fin (nu + 1)) : EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ ↦ spec.step) spec.xInit
    (fun j ↦ if h : j < nu then u ⟨j, h⟩ else 0) k.val

/-- Definitional unfolding of `srHorizonStates`. -/
theorem srHorizonStates_def {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (k : Fin (nu + 1)) :
    srHorizonStates spec u k = Dynamics.stateRollout (fun _ ↦ spec.step) spec.xInit
      (fun j ↦ if h : j < nu then u ⟨j, h⟩ else 0) k.val := rfl

/-- Initial state $x_i(t + \tau \mid t) = \mathrm{spec.xInit}$ at `k = 0`. -/
@[simp, grind =]
lemma srHorizonStates_zero {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) : srHorizonStates spec u 0 = spec.xInit := rfl

/-- One-step prediction recurrence for `srHorizonStates` at `k : Fin nu`. -/
@[simp, grind =]
lemma srHorizonStates_succ {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (k : Fin nu) :
    srHorizonStates spec u k.succ =
      spec.step (srHorizonStates spec u k.castSucc) (u k) := by
  rw [srHorizonStates_def, Fin.val_succ, Dynamics.stateRollout_succ, dite_eq_left k.isLt]; rfl

/-- Uniqueness of rolled-out short-range state trajectories satisfying `x 0 = spec.xInit` and
`x k.succ = spec.step (x k.castSucc) (u k)`. -/
theorem eq_srHorizonStates_iff {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (x : Fin (nu + 1) → EuclideanSpace ℝ (Fin n)) :
    (x 0 = spec.xInit ∧ ∀ k : Fin nu, x k.succ = spec.step (x k.castSucc) (u k)) ↔
      x = srHorizonStates spec u := by
  refine ⟨fun ⟨hx0, hstep⟩ ↦ funext fun k ↦ ?_, fun heq ↦ ?_⟩
  · induction k using Fin.induction with
    | zero => exact hx0
    | succ k ih => rw [hstep k, ih, srHorizonStates_succ]
  · subst heq; exact ⟨srHorizonStates_zero spec u, srHorizonStates_succ spec u⟩

/-- Predicted future state vector $[x_i(t+\tau+1), \dots, x_i(t+\tau+\nu)]$. -/
def srPredictedStateSeq {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) : Fin nu → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ srHorizonStates spec u k.succ

/-- Definitional unfolding of `srPredictedStateSeq`. -/
theorem srPredictedStateSeq_def {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) :
    srPredictedStateSeq spec u = fun k ↦ srHorizonStates spec u k.succ := rfl

/-- Pointwise evaluation of `srPredictedStateSeq`. -/
@[simp, grind =]
lemma srPredictedStateSeq_apply {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (k : Fin nu) :
    srPredictedStateSeq spec u k = srHorizonStates spec u k.succ := rfl

/-- Planned active control vector $[u_i(t+\tau), \dots, u_i(t+\tau+\nu-1)]$. -/
def srPlannedControlSeq {m nu : ℕ} (u : Fin nu → EuclideanSpace ℝ (Fin m)) :
    Fin nu → EuclideanSpace ℝ (Fin m) := u

/-- Definitional unfolding of `srPlannedControlSeq`. -/
theorem srPlannedControlSeq_def {m nu : ℕ} (u : Fin nu → EuclideanSpace ℝ (Fin m)) :
    srPlannedControlSeq u = u := rfl

/-- Pointwise evaluation of `srPlannedControlSeq`. -/
@[simp, grind =]
lemma srPlannedControlSeq_apply {m nu : ℕ} (u : Fin nu → EuclideanSpace ℝ (Fin m)) (k : Fin nu) :
    srPlannedControlSeq u k = u k := rfl

/-- First receding-horizon control input $u_i(t + \tau \mid t)$ applied when `0 < nu`. -/
def srAppliedControl {m nu : ℕ} (u : Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    EuclideanSpace ℝ (Fin m) := u ⟨0, hnu⟩

/-- Definitional unfolding of `srAppliedControl`. -/
theorem srAppliedControl_def {m nu : ℕ} (u : Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    srAppliedControl u hnu = u ⟨0, hnu⟩ := rfl

/-- Evaluation identity for `srAppliedControl`. -/
@[simp, grind =]
lemma srAppliedControl_eq {m nu : ℕ} (u : Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    srAppliedControl u hnu = u ⟨0, hnu⟩ := rfl

/-- Next closed-loop state $x_i(t + \tau + 1 \mid t) = f_i(x_i(t+\tau), u_i(t+\tau))$ when
`0 < nu`. -/
def srNextState {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) : EuclideanSpace ℝ (Fin n) :=
  spec.step spec.xInit (u ⟨0, hnu⟩)

/-- Definitional unfolding of `srNextState`. -/
theorem srNextState_def {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    srNextState spec u hnu = spec.step spec.xInit (u ⟨0, hnu⟩) := rfl

/-- Closed-loop transition identity for `srNextState` in terms of `srAppliedControl`. -/
lemma srNextState_eq {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    srNextState spec u hnu = spec.step spec.xInit (srAppliedControl u hnu) := rfl

/-- Binary simplex selector predicate $\zeta_i^\ell(\eta) \in \{0, 1\}$ with
$\sum_{\ell=0}^{L-1} \sum_{\eta=0}^N \zeta_i^\ell(\eta) = 1$. -/
def IsBinarySimplexSelector {L N : ℕ} (zeta : Fin L → Fin (N + 1) → ℝ) : Prop :=
  (∀ ℓ : Fin L, ∀ η : Fin (N + 1), zeta ℓ η = 0 ∨ zeta ℓ η = 1) ∧
  (∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η = 1)

/-- Pointwise equivalence for `IsBinarySimplexSelector`. -/
@[simp, grind =]
lemma isBinarySimplexSelector_iff {L N : ℕ} {zeta : Fin L → Fin (N + 1) → ℝ} :
    IsBinarySimplexSelector zeta ↔
      (∀ ℓ : Fin L, ∀ η : Fin (N + 1), zeta ℓ η = 0 ∨ zeta ℓ η = 1) ∧
      (∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η = 1) := Iff.rfl

/-- Feasibility predicate `IsSrLmpcMinlpFeasible spec u zeta` for the short-range MINLP:
TTC safety bounds, state and control box constraints, terminal state selection in the stored
trajectory library, and binary simplex constraints on `zeta`. -/
def IsSrLmpcMinlpFeasible {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ) : Prop :=
  (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
    timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
  (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
  (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
  (srHorizonStates spec u (Fin.last nu) =
    ∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η • spec.histStates ℓ η) ∧
  IsBinarySimplexSelector zeta

/-- Definitional unfolding of `IsSrLmpcMinlpFeasible`. -/
theorem isSrLmpcMinlpFeasible_def {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ) :
    IsSrLmpcMinlpFeasible spec u zeta =
      ((∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
        timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
      (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
      (srHorizonStates spec u (Fin.last nu) =
        ∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η • spec.histStates ℓ η) ∧
      IsBinarySimplexSelector zeta) := rfl

/-- Pointwise equivalence for `IsSrLmpcMinlpFeasible`. -/
@[simp, grind =]
lemma isSrLmpcMinlpFeasible_iff {n m d N nu L : ℕ} {spec : SrLmpcSpec n m d N nu L}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (N + 1) → ℝ} :
    IsSrLmpcMinlpFeasible spec u zeta ↔
      (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
        timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
      (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
      (srHorizonStates spec u (Fin.last nu) =
        ∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η • spec.histStates ℓ η) ∧
      IsBinarySimplexSelector zeta := Iff.rfl

/-- Short-range MINLP objective cost $J_{t+\tau \to t+\tau+\nu}^L$ summing preceding-vehicle
state tracking error and control effort over the `nu`-step window plus the binary-selected
historical terminal cost-to-go. -/
def srLmpcMinlpCost {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ) : ℝ :=
  let x := srHorizonStates spec u
  (∑ k : Fin nu, (weightedNormSq spec.P1 (x k.succ - spec.xLead k.succ) +
    weightedNormSq spec.P2 (u k))) +
  ∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η * spec.histCostToGo ℓ η

/-- Definitional unfolding of `srLmpcMinlpCost`. -/
theorem srLmpcMinlpCost_def {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ) :
    srLmpcMinlpCost spec u zeta =
      (∑ k : Fin nu, (weightedNormSq spec.P1 (srHorizonStates spec u k.succ - spec.xLead k.succ) +
        weightedNormSq spec.P2 (u k))) +
      ∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η * spec.histCostToGo ℓ η := rfl

/-- Nonnegativity of `srLmpcMinlpCost` under positive semidefinite weights `P1, P2`, nonnegative
historical cost-to-go, and binary simplex selector `zeta`. -/
theorem srLmpcMinlpCost_nonneg {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (hP1 : spec.P1.PosSemidef) (hP2 : spec.P2.PosSemidef)
    (hq : ∀ ℓ η, 0 ≤ spec.histCostToGo ℓ η)
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (N + 1) → ℝ}
    (hzeta : IsBinarySimplexSelector zeta) : 0 ≤ srLmpcMinlpCost spec u zeta := by
  rw [srLmpcMinlpCost_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Finset.sum_nonneg fun ℓ _ ↦
    Finset.sum_nonneg fun η _ ↦ mul_nonneg ?_ (hq ℓ η))
  · exact add_nonneg (weightedNormSq_nonneg hP1 _) (weightedNormSq_nonneg hP2 _)
  · rcases hzeta.1 ℓ η with h | h <;> linarith

/-- Global optimality predicate `IsSrLmpcMinlpOptimal spec u zeta` for the short-range MINLP. -/
def IsSrLmpcMinlpOptimal {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ) : Prop :=
  IsSrLmpcMinlpFeasible spec u zeta ∧
  ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (xi : Fin L → Fin (N + 1) → ℝ),
    IsSrLmpcMinlpFeasible spec v xi → srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi

/-- Pointwise equivalence for `IsSrLmpcMinlpOptimal`. -/
@[simp, grind =]
lemma isSrLmpcMinlpOptimal_iff {n m d N nu L : ℕ} {spec : SrLmpcSpec n m d N nu L}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (N + 1) → ℝ} :
    IsSrLmpcMinlpOptimal spec u zeta ↔
      IsSrLmpcMinlpFeasible spec u zeta ∧
      ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (xi : Fin L → Fin (N + 1) → ℝ),
        IsSrLmpcMinlpFeasible spec v xi →
        srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi := Iff.rfl

/-- Feasibility projection from `IsSrLmpcMinlpOptimal`. -/
theorem IsSrLmpcMinlpOptimal.feasible {n m d N nu L : ℕ} {spec : SrLmpcSpec n m d N nu L}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (N + 1) → ℝ}
    (h : IsSrLmpcMinlpOptimal spec u zeta) : IsSrLmpcMinlpFeasible spec u zeta := h.1

/-- Optimality comparison projection from `IsSrLmpcMinlpOptimal`. -/
theorem IsSrLmpcMinlpOptimal.le_of_feasible {n m d N nu L : ℕ} {spec : SrLmpcSpec n m d N nu L}
    {u v : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta xi : Fin L → Fin (N + 1) → ℝ}
    (h : IsSrLmpcMinlpOptimal spec u zeta) (hv : IsSrLmpcMinlpFeasible spec v xi) :
    srLmpcMinlpCost spec u zeta ≤ srLmpcMinlpCost spec v xi := h.2 v xi hv

end SrLmpcFormulation

/-! ### Binary Simplex Selection, Terminal Equivalence, and Receding-Horizon Shift -/

section SrLmpcTheorems

/-- Any binary-valued function on a finite index type summing to `1` takes the value `1` at a
unique index `aStar` and vanishes at all other indices. -/
theorem existsUnique_one_of_binary_simplex {ι : Type*} [Fintype ι] (zeta : ι → ℝ)
    (hbin : ∀ a : ι, zeta a = 0 ∨ zeta a = 1) (hsum : ∑ a : ι, zeta a = 1) :
    ∃! aStar : ι, zeta aStar = 1 ∧ ∀ a ≠ aStar, zeta a = 0 := by
  classical
  have hnonneg : ∀ a : ι, 0 ≤ zeta a := fun a ↦ by rcases hbin a with h | h <;> linarith
  have hex : ∃ aStar : ι, zeta aStar = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ a : ι, zeta a = 0 := fun a ↦ (hbin a).resolve_right (hnone a)
    have hsum0 : (∑ a : ι, zeta a) = 0 := Finset.sum_eq_zero fun a _ ↦ hzero a
    linarith
  obtain ⟨aStar, haStar⟩ := hex
  have huniq : ∀ a : ι, a ≠ aStar → zeta a = 0 := by
    intro a hne; rcases hbin a with h0 | h1
    · exact h0
    · have hle : (∑ x ∈ ({aStar, a} : Finset ι), zeta x) ≤ ∑ x : ι, zeta x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnonneg x
      rw [Finset.sum_pair hne.symm, haStar, h1, hsum] at hle; linarith
  refine ⟨aStar, ⟨haStar, huniq⟩, fun a' ⟨ha', _⟩ ↦ ?_⟩
  by_contra hne; have h0 := huniq a' hne; linarith

private lemma sum_smul_eq_of_binary_simplex {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] [Module ℝ M] {zeta : ι → ℝ}
    (hbin : ∀ a : ι, zeta a = 0 ∨ zeta a = 1) (hsum : ∑ a : ι, zeta a = 1) (f : ι → M) :
    ∃! aStar : ι, zeta aStar = 1 ∧ (∀ a ≠ aStar, zeta a = 0) ∧
      (∑ a : ι, zeta a • f a) = f aStar := by
  classical
  obtain ⟨aStar, ⟨haStar, hzero⟩, huniq⟩ := existsUnique_one_of_binary_simplex zeta hbin hsum
  have hcollapse : (∑ a : ι, zeta a • f a) = f aStar := by
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ zeta a • f a) (Finset.mem_univ aStar)]
    have hrest : (∑ a ∈ Finset.univ.erase aStar, zeta a • f a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [hzero a (Finset.ne_of_mem_erase ha), zero_smul]
    rw [hrest, add_zero, haStar, one_smul]
  exact ⟨aStar, ⟨haStar, hzero, hcollapse⟩, fun a' ⟨ha', hzero', _⟩ ↦ huniq a' ⟨ha', hzero'⟩⟩

/-- Under `IsSrLmpcMinlpFeasible spec u zeta`, there exists a unique historical index pair
`(ℓStar, ηStar)` with `zeta ℓStar ηStar = 1`, collapsing the terminal state to
`spec.histStates ℓStar ηStar` and the terminal cost-to-go sum to `spec.histCostToGo ℓStar ηStar`. -/
theorem srLmpc_terminal_selection_eq {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {zeta : Fin L → Fin (N + 1) → ℝ}
    (hfeas : IsSrLmpcMinlpFeasible spec u zeta) :
    ∃! p : Fin L × Fin (N + 1),
      zeta p.1 p.2 = 1 ∧
      (∀ ℓ : Fin L, ∀ η : Fin (N + 1), (ℓ, η) ≠ p → zeta ℓ η = 0) ∧
      srHorizonStates spec u (Fin.last nu) = spec.histStates p.1 p.2 ∧
      (∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η * spec.histCostToGo ℓ η) =
        spec.histCostToGo p.1 p.2 := by
  have hbin : ∀ p : Fin L × Fin (N + 1), zeta p.1 p.2 = 0 ∨ zeta p.1 p.2 = 1 :=
    fun p ↦ hfeas.2.2.2.2.1 p.1 p.2
  have hsum : (∑ p : Fin L × Fin (N + 1), zeta p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type]; exact hfeas.2.2.2.2.2
  obtain ⟨pStar, ⟨hp1, hp0, hpS⟩, _⟩ :=
    sum_smul_eq_of_binary_simplex hbin hsum (fun p : Fin L × Fin (N + 1) ↦ spec.histStates p.1 p.2)
  have hstate : srHorizonStates spec u (Fin.last nu) = spec.histStates pStar.1 pStar.2 := by
    rw [hfeas.2.2.2.1, (Fintype.sum_prod_type (fun p : Fin L × Fin (N + 1) ↦
      zeta p.1 p.2 • spec.histStates p.1 p.2)).symm]
    exact hpS
  have hcost : (∑ ℓ : Fin L, ∑ η : Fin (N + 1), zeta ℓ η * spec.histCostToGo ℓ η) =
      spec.histCostToGo pStar.1 pStar.2 := by
    rw [(Fintype.sum_prod_type (fun p : Fin L × Fin (N + 1) ↦
      zeta p.1 p.2 * spec.histCostToGo p.1 p.2)).symm]
    have h1 : (∑ p : Fin L × Fin (N + 1), zeta p.1 p.2 * spec.histCostToGo p.1 p.2) =
        ∑ p : Fin L × Fin (N + 1), zeta p.1 p.2 • spec.histCostToGo p.1 p.2 := rfl
    rw [h1, ← Finset.add_sum_erase Finset.univ
      (fun p : Fin L × Fin (N + 1) ↦ zeta p.1 p.2 • spec.histCostToGo p.1 p.2)
      (Finset.mem_univ pStar)]
    have hrest : (∑ p ∈ Finset.univ.erase pStar,
        zeta p.1 p.2 • spec.histCostToGo p.1 p.2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [hp0 p (Finset.ne_of_mem_erase hp), zero_smul]
    rw [hrest, add_zero, hp1, one_smul]
  refine ⟨pStar, ⟨hp1, fun ℓ η hne ↦ hp0 (ℓ, η) hne, hstate, hcost⟩, fun p' ⟨hp'1, _, _⟩ ↦ ?_⟩
  by_contra hne; have h0 := hp0 p' hne; linarith

/-- Discrete terminal-pair feasibility predicate requiring
`srHorizonStates spec u (Fin.last nu) = spec.histStates ℓStar ηStar`. -/
def IsSrLmpcDiscreteFeasible {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (ℓStar : Fin L) (ηStar : Fin (N + 1)) : Prop :=
  (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
    timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
  (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
  (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
  srHorizonStates spec u (Fin.last nu) = spec.histStates ℓStar ηStar

/-- Pointwise equivalence for `IsSrLmpcDiscreteFeasible`. -/
@[simp, grind =]
lemma isSrLmpcDiscreteFeasible_iff {n m d N nu L : ℕ} {spec : SrLmpcSpec n m d N nu L}
    {u : Fin nu → EuclideanSpace ℝ (Fin m)} {ℓStar : Fin L} {ηStar : Fin (N + 1)} :
    IsSrLmpcDiscreteFeasible spec u ℓStar ηStar ↔
      (∀ k : Fin (nu + 1), (spec.ttcMin k : WithTop ℝ) ≤
        timeToCollision spec.pos spec.vel (srHorizonStates spec u k) (spec.xLead k)) ∧
      (∀ k : Fin (nu + 1), InBox spec.xMin spec.xMax (srHorizonStates spec u k)) ∧
      (∀ k : Fin nu, InBox spec.uMin spec.uMax (u k)) ∧
      srHorizonStates spec u (Fin.last nu) = spec.histStates ℓStar ηStar := Iff.rfl

/-- Discrete terminal-pair objective cost for `(u, ℓStar, ηStar)`. -/
def srLmpcDiscreteCost {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (ℓStar : Fin L) (ηStar : Fin (N + 1)) : ℝ :=
  let x := srHorizonStates spec u
  (∑ k : Fin nu, (weightedNormSq spec.P1 (x k.succ - spec.xLead k.succ) +
    weightedNormSq spec.P2 (u k))) +
  spec.histCostToGo ℓStar ηStar

/-- Definitional unfolding of `srLmpcDiscreteCost`. -/
theorem srLmpcDiscreteCost_def {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    srLmpcDiscreteCost spec u ℓStar ηStar =
      (∑ k : Fin nu, (weightedNormSq spec.P1 (srHorizonStates spec u k.succ - spec.xLead k.succ) +
        weightedNormSq spec.P2 (u k))) +
      spec.histCostToGo ℓStar ηStar := rfl

/-- Unit indicator selector taking `1` at `(ℓStar, ηStar)` and `0` elsewhere. -/
def indicatorSelector {L N : ℕ} (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    Fin L → Fin (N + 1) → ℝ :=
  fun ℓ η ↦ if ℓ = ℓStar ∧ η = ηStar then 1 else 0

/-- Definitional unfolding of `indicatorSelector`. -/
theorem indicatorSelector_def {L N : ℕ} (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    indicatorSelector ℓStar ηStar = fun ℓ η ↦ if ℓ = ℓStar ∧ η = ηStar then 1 else 0 := rfl

/-- Evaluation of `indicatorSelector ℓStar ηStar` at `(ℓStar, ηStar)`. -/
@[simp, grind =]
lemma indicatorSelector_apply_self {L N : ℕ} (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    indicatorSelector ℓStar ηStar ℓStar ηStar = 1 := by simp [indicatorSelector]

/-- Evaluation of `indicatorSelector ℓStar ηStar` off `(ℓStar, ηStar)`. -/
lemma indicatorSelector_apply_ne {L N : ℕ} {ℓStar ℓ : Fin L} {ηStar η : Fin (N + 1)}
    (hne : (ℓ, η) ≠ (ℓStar, ηStar)) : indicatorSelector ℓStar ηStar ℓ η = 0 := by
  rw [indicatorSelector_def]; dsimp only; rw [ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩; exact False.elim (hne rfl)

/-- Every `indicatorSelector ℓStar ηStar` satisfies `IsBinarySimplexSelector`. -/
theorem isBinarySimplexSelector_indicatorSelector {L N : ℕ}
    (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    IsBinarySimplexSelector (indicatorSelector ℓStar ηStar) := by
  refine ⟨fun ℓ η ↦ ?_, ?_⟩
  · dsimp only [indicatorSelector]; split_ifs <;> simp
  · rw [(Fintype.sum_prod_type (fun p : Fin L × Fin (N + 1) ↦
      indicatorSelector ℓStar ηStar p.1 p.2)).symm]
    rw [← Finset.add_sum_erase Finset.univ
      (fun p : Fin L × Fin (N + 1) ↦ indicatorSelector ℓStar ηStar p.1 p.2)
      (Finset.mem_univ (ℓStar, ηStar))]
    have hrest : (∑ p ∈ Finset.univ.erase (ℓStar, ηStar),
        indicatorSelector ℓStar ηStar p.1 p.2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ indicatorSelector_apply_ne (Finset.ne_of_mem_erase hp)
    rw [hrest, add_zero, indicatorSelector_apply_self]

/-- MINLP feasibility with `indicatorSelector ℓStar ηStar` is equivalent to discrete terminal
pair feasibility `IsSrLmpcDiscreteFeasible spec u ℓStar ηStar`. -/
theorem isSrLmpcMinlpFeasible_indicatorSelector_iff {n m d N nu L : ℕ}
    (spec : SrLmpcSpec n m d N nu L) (u : Fin nu → EuclideanSpace ℝ (Fin m))
    (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    IsSrLmpcMinlpFeasible spec u (indicatorSelector ℓStar ηStar) ↔
      IsSrLmpcDiscreteFeasible spec u ℓStar ηStar := by
  have hsum : (∑ ℓ : Fin L, ∑ η : Fin (N + 1),
      indicatorSelector ℓStar ηStar ℓ η • spec.histStates ℓ η) = spec.histStates ℓStar ηStar := by
    rw [(Fintype.sum_prod_type (fun p : Fin L × Fin (N + 1) ↦
      indicatorSelector ℓStar ηStar p.1 p.2 • spec.histStates p.1 p.2)).symm]
    rw [← Finset.add_sum_erase Finset.univ
      (fun p : Fin L × Fin (N + 1) ↦
        indicatorSelector ℓStar ηStar p.1 p.2 • spec.histStates p.1 p.2)
      (Finset.mem_univ (ℓStar, ηStar))]
    have hrest : (∑ p ∈ Finset.univ.erase (ℓStar, ηStar),
        indicatorSelector ℓStar ηStar p.1 p.2 • spec.histStates p.1 p.2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [indicatorSelector_apply_ne (Finset.ne_of_mem_erase hp), zero_smul]
    rw [hrest, add_zero, indicatorSelector_apply_self, one_smul]
  rw [isSrLmpcMinlpFeasible_iff, isSrLmpcDiscreteFeasible_iff, hsum]
  exact ⟨fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4, isBinarySimplexSelector_indicatorSelector ℓStar ηStar⟩⟩

/-- MINLP objective cost with `indicatorSelector ℓStar ηStar` equals `srLmpcDiscreteCost`. -/
theorem srLmpcMinlpCost_indicatorSelector {n m d N nu L : ℕ}
    (spec : SrLmpcSpec n m d N nu L) (u : Fin nu → EuclideanSpace ℝ (Fin m))
    (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    srLmpcMinlpCost spec u (indicatorSelector ℓStar ηStar) =
      srLmpcDiscreteCost spec u ℓStar ηStar := by
  rw [srLmpcMinlpCost_def, srLmpcDiscreteCost_def]
  congr 1
  rw [(Fintype.sum_prod_type (fun p : Fin L × Fin (N + 1) ↦
    indicatorSelector ℓStar ηStar p.1 p.2 * spec.histCostToGo p.1 p.2)).symm]
  rw [← Finset.add_sum_erase Finset.univ
    (fun p : Fin L × Fin (N + 1) ↦
      indicatorSelector ℓStar ηStar p.1 p.2 * spec.histCostToGo p.1 p.2)
    (Finset.mem_univ (ℓStar, ηStar))]
  have hrest : (∑ p ∈ Finset.univ.erase (ℓStar, ηStar),
      indicatorSelector ℓStar ηStar p.1 p.2 * spec.histCostToGo p.1 p.2) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [indicatorSelector_apply_ne (Finset.ne_of_mem_erase hp), zero_mul]
  rw [hrest, add_zero, indicatorSelector_apply_self, one_mul]

/-- Exact equivalence between MINLP feasibility/objective value and discrete terminal pair
`(ℓStar, ηStar)` selection. -/
theorem srLmpc_minlp_iff_discrete_terminal {n m d N nu L : ℕ}
    (spec : SrLmpcSpec n m d N nu L) (u : Fin nu → EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    (∃ zeta : Fin L → Fin (N + 1) → ℝ,
      IsSrLmpcMinlpFeasible spec u zeta ∧ srLmpcMinlpCost spec u zeta = c) ↔
    (∃ (ℓStar : Fin L) (ηStar : Fin (N + 1)),
      IsSrLmpcDiscreteFeasible spec u ℓStar ηStar ∧ srLmpcDiscreteCost spec u ℓStar ηStar = c) := by
  constructor
  · rintro ⟨zeta, hfeas, rfl⟩
    obtain ⟨⟨ℓStar, ηStar⟩, ⟨_, _, hstate, hcost⟩, _⟩ := srLmpc_terminal_selection_eq spec hfeas
    refine ⟨ℓStar, ηStar, ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hstate⟩, ?_⟩
    rw [srLmpcMinlpCost_def, srLmpcDiscreteCost_def, hcost]
  · rintro ⟨ℓStar, ηStar, hdisc, rfl⟩
    exact ⟨indicatorSelector ℓStar ηStar,
      (isSrLmpcMinlpFeasible_indicatorSelector_iff spec u ℓStar ηStar).mpr hdisc,
      srLmpcMinlpCost_indicatorSelector spec u ℓStar ηStar⟩

/-- Equivalence between global MINLP optimality at `(u, indicatorSelector ℓStar ηStar)` and
global discrete optimality over all `(v, ℓ', η')`. -/
theorem isSrLmpcMinlpOptimal_iff_discrete {n m d N nu L : ℕ}
    (spec : SrLmpcSpec n m d N nu L) (u : Fin nu → EuclideanSpace ℝ (Fin m))
    (ℓStar : Fin L) (ηStar : Fin (N + 1)) :
    IsSrLmpcMinlpOptimal spec u (indicatorSelector ℓStar ηStar) ↔
      IsSrLmpcDiscreteFeasible spec u ℓStar ηStar ∧
      ∀ (v : Fin nu → EuclideanSpace ℝ (Fin m)) (ℓ' : Fin L) (η' : Fin (N + 1)),
        IsSrLmpcDiscreteFeasible spec v ℓ' η' →
        srLmpcDiscreteCost spec u ℓStar ηStar ≤ srLmpcDiscreteCost spec v ℓ' η' := by
  rw [isSrLmpcMinlpOptimal_iff, isSrLmpcMinlpFeasible_indicatorSelector_iff,
    srLmpcMinlpCost_indicatorSelector]
  refine and_congr_right fun _ ↦ ⟨fun hopt v ℓ' η' hv ↦ ?_, fun hdisc v xi hxi ↦ ?_⟩
  · rw [← srLmpcMinlpCost_indicatorSelector spec v ℓ' η']
    exact hopt v (indicatorSelector ℓ' η')
      ((isSrLmpcMinlpFeasible_indicatorSelector_iff spec v ℓ' η').mpr hv)
  · obtain ⟨⟨ℓ', η'⟩, ⟨_, _, hstate, hcost⟩, _⟩ := srLmpc_terminal_selection_eq spec hxi
    have hcost_eq : srLmpcMinlpCost spec v xi = srLmpcDiscreteCost spec v ℓ' η' := by
      rw [srLmpcMinlpCost_def, srLmpcDiscreteCost_def, hcost]
    rw [hcost_eq]; exact hdisc v ℓ' η' ⟨hxi.1, hxi.2.1, hxi.2.2.1, hstate⟩

/-- Initial window feasibility at $\tau = 0$: given an initial feasible trajectory `(x0, u0)` over
horizon `N` stored at iteration `ℓ = 0` (`0 < L`, `nu ≤ N`), restricting `u0` to horizon `nu`
with binary selector `(ℓ = 0, η = nu)` is feasible for the $\tau = 0$ short-range MINLP. -/
theorem srLmpc_feasible_at_tau_zero {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (hL : 0 < L) (hnu : nu ≤ N)
    (xLeadFull : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (ttcMinFull : Fin (N + 1) → ℝ)
    (hxLead0 : ∀ k : Fin (nu + 1), spec.xLead k =
      xLeadFull ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hnu)⟩)
    (httcMin0 : ∀ k : Fin (nu + 1), spec.ttcMin k =
      ttcMinFull ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hnu)⟩)
    (x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (u0 : Fin N → EuclideanSpace ℝ (Fin m))
    (hx0_init : x0 0 = spec.xInit)
    (hx0_step : ∀ k : Fin N, x0 k.succ = spec.step (x0 k.castSucc) (u0 k))
    (hx0_hist : spec.histStates ⟨0, hL⟩ = x0)
    (httc0 : ∀ k : Fin (N + 1),
      (ttcMinFull k : WithTop ℝ) ≤ timeToCollision spec.pos spec.vel (x0 k) (xLeadFull k))
    (hxbox0 : ∀ k : Fin (N + 1), InBox spec.xMin spec.xMax (x0 k))
    (hubox0 : ∀ k : Fin N, InBox spec.uMin spec.uMax (u0 k)) :
    let uInit : Fin nu → EuclideanSpace ℝ (Fin m) := fun k ↦ u0 ⟨k.1, lt_of_lt_of_le k.isLt hnu⟩
    let zetaInit : Fin L → Fin (N + 1) → ℝ :=
      indicatorSelector ⟨0, hL⟩ ⟨nu, Nat.lt_succ_of_le hnu⟩
    IsSrLmpcMinlpFeasible spec uInit zetaInit := by
  intro uInit zetaInit
  have hroll : ∀ k : Fin (nu + 1), srHorizonStates spec uInit k =
      x0 ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hnu)⟩ := by
    intro k; induction k using Fin.induction with
    | zero => exact hx0_init.symm
    | succ k ih =>
      rw [srHorizonStates_succ, ih]
      have hcast : (⟨k.castSucc.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ k.castSucc.isLt) hnu)⟩ : Fin (N + 1)) =
          (⟨k.1, lt_of_lt_of_le k.isLt hnu⟩ : Fin N).castSucc := rfl
      have hsucc : (⟨k.succ.1, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.le_of_lt_succ k.succ.isLt) hnu)⟩ : Fin (N + 1)) =
          (⟨k.1, lt_of_lt_of_le k.isLt hnu⟩ : Fin N).succ := rfl
      rw [hcast, hsucc, ← hx0_step]
  rw [isSrLmpcMinlpFeasible_indicatorSelector_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [hroll k, hxLead0 k, httcMin0 k]
    exact httc0 ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hnu)⟩
  · rw [hroll k]
    exact hxbox0 ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hnu)⟩
  · exact hubox0 ⟨k.1, lt_of_lt_of_le k.isLt hnu⟩
  · rw [hroll (Fin.last nu), hx0_hist]; rfl

/-- One-step receding-horizon shift from window $\tau$ to $\tau + 1$ (`0 < nu`): when the stored
trajectory tail at `(ℓStar, ηStar + 1)` matches the incoming window step `(xLeadNext, ttcMinNext)`
and satisfies the Bellman inequality, shifting the control window preserves MINLP feasibility and
decreases the objective value by at least the first-step stage cost. -/
theorem srLmpc_receding_horizon_shift {n m d N nu L : ℕ} (spec : SrLmpcSpec n m d N nu L)
    (hnu : 0 < nu) (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ)
    (hfeas : IsSrLmpcMinlpFeasible spec u zeta)
    {ℓStar : Fin L} {ηStar : Fin (N + 1)} (hzeta : zeta ℓStar ηStar = 1)
    (hη : ηStar.1 < N) (uTail : EuclideanSpace ℝ (Fin m))
    (huTail_step : spec.step (spec.histStates ℓStar ηStar) uTail =
      spec.histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩)
    (huTail_box : InBox spec.uMin spec.uMax uTail)
    (hxNext_box : InBox spec.xMin spec.xMax
      (spec.histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩))
    (xLeadNext : EuclideanSpace ℝ (Fin n)) (ttcMinNext : ℝ)
    (hxNext_ttc : (ttcMinNext : WithTop ℝ) ≤
      timeToCollision spec.pos spec.vel
        (spec.histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩) xLeadNext)
    (hbellman :
      weightedNormSq spec.P1
        (spec.histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩ - xLeadNext) +
      weightedNormSq spec.P2 uTail +
      spec.histCostToGo ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩ ≤
      spec.histCostToGo ℓStar ηStar) :
    let specNext := spec.shiftWindow
      (srHorizonStates spec u ⟨1, Nat.succ_lt_succ hnu⟩) xLeadNext ttcMinNext
    ∃ (uNext : Fin nu → EuclideanSpace ℝ (Fin m)) (zetaNext : Fin L → Fin (N + 1) → ℝ),
      IsSrLmpcMinlpFeasible specNext uNext zetaNext ∧
      srLmpcMinlpCost specNext uNext zetaNext +
        (weightedNormSq spec.P1
          (srHorizonStates spec u ⟨1, Nat.succ_lt_succ hnu⟩ -
            spec.xLead ⟨1, Nat.succ_lt_succ hnu⟩) +
        weightedNormSq spec.P2 (u ⟨0, hnu⟩)) ≤
        srLmpcMinlpCost spec u zeta := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnu.ne'
  obtain ⟨pStar, ⟨_, hp0, hpS, hpC⟩, _⟩ := srLmpc_terminal_selection_eq spec hfeas
  have hp_eq : (ℓStar, ηStar) = pStar := by
    by_contra hne; have h0 := hp0 ℓStar ηStar hne; linarith
  subst hp_eq
  let ηNext : Fin (N + 1) := ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩
  let specNext := spec.shiftWindow
    (srHorizonStates spec u ⟨1, Nat.succ_lt_succ hnu⟩) xLeadNext ttcMinNext
  let uNext : Fin (m' + 1) → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ if h : k.1 < m' then u ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else uTail
  let zetaNext : Fin L → Fin (N + 1) → ℝ := indicatorSelector ℓStar ηNext
  have hu_cast : ∀ j : Fin m', uNext j.castSucc = u j.succ := fun j ↦ by
    simp only [uNext, Fin.val_castSucc, dite_eq_left j.isLt]; rfl
  have hu_last : uNext (Fin.last m') = uTail := by
    simp only [uNext, Fin.val_last, dite_eq_right (Nat.lt_irrefl m')]
  have hroll_prefix : ∀ k : Fin (m' + 1),
      srHorizonStates specNext uNext k.castSucc = srHorizonStates spec u k.succ := by
    intro k; induction k using Fin.induction with
    | zero => rw [Fin.castSucc_zero, srHorizonStates_zero, SrLmpcSpec.shiftWindow_xInit]; rfl
    | succ j ih =>
      rw [Fin.castSucc_succ, srHorizonStates_succ, ih, hu_cast j, SrLmpcSpec.shiftWindow_step,
        ← Fin.castSucc_succ, ← srHorizonStates_succ]
  have hroll_last :
      srHorizonStates specNext uNext (Fin.last (m' + 1)) = spec.histStates ℓStar ηNext := by
    have hlast : Fin.last (m' + 1) = (Fin.last m').succ := rfl
    rw [hlast, srHorizonStates_succ, hroll_prefix (Fin.last m'), hu_last,
      SrLmpcSpec.shiftWindow_step, ← hlast, hpS, huTail_step]
  refine ⟨uNext, zetaNext, ?_, ?_⟩
  · rw [isSrLmpcMinlpFeasible_indicatorSelector_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hroll_last⟩
    · induction k using Fin.lastCases with
      | cast j =>
        rw [hroll_prefix j, SrLmpcSpec.shiftWindow_pos, SrLmpcSpec.shiftWindow_vel]
        simp only [SrLmpcSpec.shiftWindow_xLead, SrLmpcSpec.shiftWindow_ttcMin,
          Fin.val_castSucc, dite_eq_left j.isLt]
        exact hfeas.1 j.succ
      | last =>
        rw [hroll_last, SrLmpcSpec.shiftWindow_pos, SrLmpcSpec.shiftWindow_vel]
        simp only [SrLmpcSpec.shiftWindow_xLead, SrLmpcSpec.shiftWindow_ttcMin,
          Fin.val_last, dite_eq_right (Nat.lt_irrefl _)]
        exact hxNext_ttc
    · induction k using Fin.lastCases with
      | cast j =>
        rw [hroll_prefix j, SrLmpcSpec.shiftWindow_xMin, SrLmpcSpec.shiftWindow_xMax]
        exact hfeas.2.1 j.succ
      | last =>
        rw [hroll_last, SrLmpcSpec.shiftWindow_xMin, SrLmpcSpec.shiftWindow_xMax]
        exact hxNext_box
    · rw [SrLmpcSpec.shiftWindow_uMin, SrLmpcSpec.shiftWindow_uMax]
      dsimp only [uNext]; split_ifs with hlt
      · exact hfeas.2.2.1 ⟨k.1 + 1, Nat.succ_lt_succ hlt⟩
      · exact huTail_box
  · rw [srLmpcMinlpCost_indicatorSelector, srLmpcDiscreteCost_def, srLmpcMinlpCost_def, hpC]
    let stage : (Fin (m' + 1) → EuclideanSpace ℝ (Fin m)) → SrLmpcSpec n m d N (m' + 1) L →
        Fin (m' + 1) → ℝ := fun v sp k ↦
      weightedNormSq sp.P1 (srHorizonStates sp v k.succ - sp.xLead k.succ) +
        weightedNormSq sp.P2 (v k)
    have hsum_next : (∑ k : Fin (m' + 1), stage uNext specNext k) =
        (∑ j : Fin m', stage u spec j.succ) +
          (weightedNormSq spec.P1 (spec.histStates ℓStar ηNext - xLeadNext) +
            weightedNormSq spec.P2 uTail) := by
      rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [stage]
        rw [SrLmpcSpec.shiftWindow_P1, SrLmpcSpec.shiftWindow_P2, ← Fin.castSucc_succ,
          hroll_prefix j.succ, hu_cast j, SrLmpcSpec.shiftWindow_xLead]
        simp only [Fin.val_castSucc, dite_eq_left j.succ.isLt]
        rfl
      · dsimp only [stage]
        have hlast_eq : (Fin.last m').succ = Fin.last (m' + 1) := rfl
        rw [SrLmpcSpec.shiftWindow_P1, SrLmpcSpec.shiftWindow_P2, hlast_eq, hroll_last, hu_last,
          SrLmpcSpec.shiftWindow_xLead]
        simp only [Fin.val_last, dite_eq_right (Nat.lt_irrefl _)]
    have hsum_curr : (∑ k : Fin (m' + 1), stage u spec k) =
        stage u spec ⟨0, hnu⟩ + ∑ j : Fin m', stage u spec j.succ := by
      have h0 : (⟨0, hnu⟩ : Fin (m' + 1)) = 0 := rfl
      rw [h0, Fin.sum_univ_succ]
    change (∑ k : Fin (m' + 1), stage uNext specNext k) + spec.histCostToGo ℓStar ηNext +
        stage u spec ⟨0, hnu⟩ ≤
      (∑ k : Fin (m' + 1), stage u spec k) + spec.histCostToGo ℓStar ηStar
    rw [hsum_next, hsum_curr]; linarith

/-- Receding-horizon shift specialization for `SrLmpcSpec.windowAt` from offset `tau` to
`tau + 1` (`tau + 1 + nu ≤ N`, `0 < nu`). -/
theorem srLmpc_receding_horizon_shift_windowAt {n m d N nu L : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (pos : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (vel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xLeadFull : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (P1 : Matrix (Fin n) (Fin n) ℝ) (P2 : Matrix (Fin m) (Fin m) ℝ)
    (ttcMinFull : Fin (N + 1) → ℝ)
    (xMin xMax : EuclideanSpace ℝ (Fin n)) (uMin uMax : EuclideanSpace ℝ (Fin m))
    (histStates : Fin L → Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (histCostToGo : Fin L → Fin (N + 1) → ℝ)
    (tau : ℕ) (htau : tau + 1 + nu ≤ N) (hnu : 0 < nu) (xInit : EuclideanSpace ℝ (Fin n))
    (u : Fin nu → EuclideanSpace ℝ (Fin m)) (zeta : Fin L → Fin (N + 1) → ℝ)
    (hfeas : IsSrLmpcMinlpFeasible
      (SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull
        xMin xMax uMin uMax histStates histCostToGo nu tau (by omega) xInit) u zeta)
    {ℓStar : Fin L} {ηStar : Fin (N + 1)} (hzeta : zeta ℓStar ηStar = 1)
    (hη : ηStar.1 < N) (uTail : EuclideanSpace ℝ (Fin m))
    (huTail_step : step (histStates ℓStar ηStar) uTail =
      histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩)
    (huTail_box : InBox uMin uMax uTail)
    (hxNext_box : InBox xMin xMax (histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩))
    (hxNext_ttc : (ttcMinFull ⟨tau + 1 + nu, by omega⟩ : WithTop ℝ) ≤
      timeToCollision pos vel (histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩)
        (xLeadFull ⟨tau + 1 + nu, by omega⟩))
    (hbellman :
      weightedNormSq P1 (histStates ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩ -
        xLeadFull ⟨tau + 1 + nu, by omega⟩) +
      weightedNormSq P2 uTail + histCostToGo ℓStar ⟨ηStar.1 + 1, Nat.succ_lt_succ hη⟩ ≤
      histCostToGo ℓStar ηStar) :
    let spec := SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull
      xMin xMax uMin uMax histStates histCostToGo nu tau (by omega) xInit
    let specNext := SrLmpcSpec.windowAt step pos vel xLeadFull P1 P2 ttcMinFull
      xMin xMax uMin uMax histStates histCostToGo nu (tau + 1) htau
      (srHorizonStates spec u ⟨1, Nat.succ_lt_succ hnu⟩)
    ∃ (uNext : Fin nu → EuclideanSpace ℝ (Fin m)) (zetaNext : Fin L → Fin (N + 1) → ℝ),
      IsSrLmpcMinlpFeasible specNext uNext zetaNext ∧
      srLmpcMinlpCost specNext uNext zetaNext +
        (weightedNormSq P1
          (srHorizonStates spec u ⟨1, Nat.succ_lt_succ hnu⟩ -
            xLeadFull ⟨tau + 1, by omega⟩) +
        weightedNormSq P2 (u ⟨0, hnu⟩)) ≤
        srLmpcMinlpCost spec u zeta := by
  intro spec specNext
  have hshift_eq : specNext = spec.shiftWindow
      (srHorizonStates spec u ⟨1, Nat.succ_lt_succ hnu⟩)
      (xLeadFull ⟨tau + 1 + nu, by omega⟩) (ttcMinFull ⟨tau + 1 + nu, by omega⟩) := by
    refine SrLmpcSpec.ext rfl rfl rfl rfl ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    · funext k
      simp only [spec, specNext, SrLmpcSpec.windowAt_xLead, SrLmpcSpec.shiftWindow_xLead]
      split_ifs with hlt <;> congr 1 <;> ext <;> dsimp only <;> omega
    · funext k
      simp only [spec, specNext, SrLmpcSpec.windowAt_ttcMin, SrLmpcSpec.shiftWindow_ttcMin]
      split_ifs with hlt <;> congr 1 <;> ext <;> dsimp only <;> omega
  rw [hshift_eq]
  exact srLmpc_receding_horizon_shift spec hnu u zeta hfeas hzeta hη uTail huTail_step
    huTail_box hxNext_box (xLeadFull ⟨tau + 1 + nu, by omega⟩)
    (ttcMinFull ⟨tau + 1 + nu, by omega⟩) hxNext_ttc hbellman

/-- Closed-loop control sequence $u_i^L(t + \tau \mid t) = \mathpzc{u}_i(t + \tau)$ assembled
across receding-horizon windows $\tau \in \{0, \dots, M - 1\}$. -/
def srClosedLoopControls {m nu M : ℕ}
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    Fin M → EuclideanSpace ℝ (Fin m) := fun τ ↦ srAppliedControl (uWin τ) hnu

/-- Definitional unfolding of `srClosedLoopControls`. -/
theorem srClosedLoopControls_def {m nu M : ℕ}
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    srClosedLoopControls uWin hnu = fun τ ↦ srAppliedControl (uWin τ) hnu := rfl

/-- Pointwise evaluation of `srClosedLoopControls`. -/
@[simp, grind =]
lemma srClosedLoopControls_apply {m nu M : ℕ}
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) (τ : Fin M) :
    srClosedLoopControls uWin hnu τ = srAppliedControl (uWin τ) hnu := rfl

/-- Closed-loop state trajectory $[x_i^L(t \mid t), \dots, x_i^L(t + M \mid t)]$ rolled out under
the applied first-step controls `srClosedLoopControls`. -/
def srClosedLoopStates {n m nu M : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xInit : EuclideanSpace ℝ (Fin n))
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu)
    (τ : Fin (M + 1)) : EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ ↦ step) xInit
    (fun j ↦ if h : j < M then srClosedLoopControls uWin hnu ⟨j, h⟩ else 0) τ.val

/-- Definitional unfolding of `srClosedLoopStates`. -/
theorem srClosedLoopStates_def {n m nu M : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xInit : EuclideanSpace ℝ (Fin n))
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu)
    (τ : Fin (M + 1)) :
    srClosedLoopStates step xInit uWin hnu τ =
      Dynamics.stateRollout (fun _ ↦ step) xInit
        (fun j ↦ if h : j < M then srClosedLoopControls uWin hnu ⟨j, h⟩ else 0) τ.val := rfl

/-- Initial state of `srClosedLoopStates` at `τ = 0`. -/
@[simp, grind =]
lemma srClosedLoopStates_zero {n m nu M : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xInit : EuclideanSpace ℝ (Fin n))
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) :
    srClosedLoopStates step xInit uWin hnu 0 = xInit := rfl

/-- One-step recurrence of `srClosedLoopStates` for `τ : Fin M`. -/
@[simp, grind =]
lemma srClosedLoopStates_succ {n m nu M : ℕ}
    (step : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xInit : EuclideanSpace ℝ (Fin n))
    (uWin : Fin M → Fin nu → EuclideanSpace ℝ (Fin m)) (hnu : 0 < nu) (τ : Fin M) :
    srClosedLoopStates step xInit uWin hnu τ.succ =
      step (srClosedLoopStates step xInit uWin hnu τ.castSucc)
        (srClosedLoopControls uWin hnu τ) := by
  rw [srClosedLoopStates_def, Fin.val_succ, Dynamics.stateRollout_succ, dite_eq_left τ.isLt]; rfl

end SrLmpcTheorems

/-! ### Concrete Non-Degenerate Two-State Witness (`N = 4, nu = 2, L = 2`) -/

section Witness

/-- Discrete double-integrator longitudinal vehicle dynamics on 2-dimensional states `(p, v)`
and 1-dimensional acceleration input `a` with unit sampling step. -/
def witnessSrStep (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 1, x 1 + u 0]

/-- Scalar longitudinal position readout `p` from 2-dimensional vehicle state `(p, v)`. -/
def witnessSrPos (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0]

/-- Scalar longitudinal velocity readout `v` from 2-dimensional vehicle state `(p, v)`. -/
def witnessSrVel (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

/-- Predicted lead-vehicle trajectory over horizon `N = 4` cruising at constant speed `10`. -/
def witnessSrLeadFull : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![30, 10], WithLp.toLp 2 ![40, 10], WithLp.toLp 2 ![50, 10],
    WithLp.toLp 2 ![60, 10], WithLp.toLp 2 ![70, 10]]

/-- Minimum time-to-collision safety threshold `Γ = 2` s across horizon `N = 4`. -/
def witnessSrTtcMinFull : Fin 5 → ℝ := fun _ ↦ 2

/-- Stored historical trajectories (`L = 2`, horizon `N = 4`): iteration `0` applies controls
`[-1, -1, 0, 0]` and iteration `1` applies controls `[0, -2, 0, 0]`. -/
def witnessSrHistStates : Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => ![WithLp.toLp 2 ![0, 12], WithLp.toLp 2 ![12, 11], WithLp.toLp 2 ![23, 10],
      WithLp.toLp 2 ![33, 10], WithLp.toLp 2 ![43, 10]]
  | ⟨1, _⟩ => ![WithLp.toLp 2 ![0, 12], WithLp.toLp 2 ![12, 12], WithLp.toLp 2 ![24, 10],
      WithLp.toLp 2 ![34, 10], WithLp.toLp 2 ![44, 10]]

/-- Stored historical controls (`L = 2`, horizon `N = 4`). -/
def witnessSrHistControls : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 1)
  | ⟨0, _⟩ => ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![-1], WithLp.toLp 2 ![0], WithLp.toLp 2 ![0]]
  | ⟨1, _⟩ => ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![-2], WithLp.toLp 2 ![0], WithLp.toLp 2 ![0]]

/-- Backward cost-to-go table for `witnessSrHistStates` computed via `backwardCostToGo` and
`l1TerminalApprox`. -/
def witnessSrHistCostToGo (ℓ : Fin 2) (η : Fin 5) : ℝ :=
  backwardCostToGo 4
    (fun k ↦ weightedNormSq 1 (witnessSrHistStates ℓ k.succ - witnessSrLeadFull k.succ) +
      weightedNormSq 1 (witnessSrHistControls ℓ k))
    (l1TerminalApprox (witnessSrHistStates ℓ (Fin.last 4)) (witnessSrLeadFull (Fin.last 4))) η

/-- Concrete short-range LMPC specification at `tau = 0` with `n = 2, m = 1, d = 1, N = 4, nu = 2,
L = 2`, positive TTC threshold `2`, and box bounds on `(p, v)` and `a`. -/
def witnessSrSpec : SrLmpcSpec 2 1 1 4 2 2 :=
  SrLmpcSpec.windowAt witnessSrStep witnessSrPos witnessSrVel witnessSrLeadFull 1 1
    witnessSrTtcMinFull (WithLp.toLp 2 ![-10, 0]) (WithLp.toLp 2 ![100, 20])
    (WithLp.toLp 2 ![-5]) (WithLp.toLp 2 ![5])
    witnessSrHistStates witnessSrHistCostToGo 2 0 (by omega) (WithLp.toLp 2 ![0, 12])

/-- Candidate 2-step control sequence `[0, -2]` at `tau = 0`. -/
def witnessSrControl : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![-2]]

/-- Binary selector choosing `(ℓ = 1, η = 2)`. -/
def witnessSrSelector : Fin 2 → Fin 5 → ℝ := indicatorSelector 1 2

private lemma witnessSrStep_apply (p v a : ℝ) :
    witnessSrStep (WithLp.toLp 2 ![p, v]) (WithLp.toLp 2 ![a]) =
      WithLp.toLp 2 ![p + v, v + a] := by
  refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [witnessSrStep]

private lemma witnessSr_horizonStates_eq :
    srHorizonStates witnessSrSpec witnessSrControl 0 = WithLp.toLp 2 ![0, 12] ∧
    srHorizonStates witnessSrSpec witnessSrControl 1 = WithLp.toLp 2 ![12, 12] ∧
    srHorizonStates witnessSrSpec witnessSrControl 2 = WithLp.toLp 2 ![24, 10] := by
  have h0 : srHorizonStates witnessSrSpec witnessSrControl 0 = WithLp.toLp 2 ![0, 12] :=
    srHorizonStates_zero witnessSrSpec witnessSrControl
  have h1 : srHorizonStates witnessSrSpec witnessSrControl 1 = WithLp.toLp 2 ![12, 12] := by
    have hs : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [hs, srHorizonStates_succ]
    change witnessSrStep (srHorizonStates witnessSrSpec witnessSrControl 0) (witnessSrControl 0) = _
    rw [h0]; change witnessSrStep (WithLp.toLp 2 ![0, 12]) (WithLp.toLp 2 ![0]) = _
    rw [witnessSrStep_apply]; norm_num
  have h2 : srHorizonStates witnessSrSpec witnessSrControl 2 = WithLp.toLp 2 ![24, 10] := by
    have hs : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [hs, srHorizonStates_succ]
    change witnessSrStep (srHorizonStates witnessSrSpec witnessSrControl 1) (witnessSrControl 1) = _
    rw [h1]; change witnessSrStep (WithLp.toLp 2 ![12, 12]) (WithLp.toLp 2 ![-2]) = _
    rw [witnessSrStep_apply]; norm_num
  exact ⟨h0, h1, h2⟩

private lemma witnessSr_ttc_check {xEgo xLead : EuclideanSpace ℝ (Fin 2)}
    (h : 2 * (witnessSrVel xEgo - witnessSrVel xLead) ≤
      |(witnessSrPos xEgo - witnessSrPos xLead) 0|) :
    ((2 : ℝ) : WithTop ℝ) ≤ timeToCollision witnessSrPos witnessSrVel xEgo xLead := by
  rw [timeToCollision_ge_coe_iff _ _ _ _ (by norm_num : (0 : ℝ) < 2)]
  exact h.trans (by simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (witnessSrPos xEgo - witnessSrPos xLead) (0 : Fin 1))

private lemma witnessSr_fin3_forall (P : Fin 3 → Prop) : (∀ k : Fin 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

/-- Joint satisfiability witness: `(witnessSrControl, witnessSrSelector)` is MINLP-feasible
for the concrete 2-state short-range LMPC specification `witnessSrSpec` (`N = 4, nu = 2, L = 2`). -/
theorem srLmpc_witness_feasible :
    IsSrLmpcMinlpFeasible witnessSrSpec witnessSrControl witnessSrSelector := by
  obtain ⟨h0, h1, h2⟩ := witnessSr_horizonStates_eq
  dsimp only [witnessSrSelector]
  rw [isSrLmpcMinlpFeasible_indicatorSelector_iff, isSrLmpcDiscreteFeasible_iff]
  refine ⟨?_, ?_, fun k j ↦ ?_, ?_⟩
  · change ∀ k : Fin 3, ((2 : ℝ) : WithTop ℝ) ≤
      timeToCollision witnessSrPos witnessSrVel
        (srHorizonStates witnessSrSpec witnessSrControl k) (witnessSrSpec.xLead k)
    rw [witnessSr_fin3_forall, h0, h1, h2]
    refine ⟨witnessSr_ttc_check ?_, witnessSr_ttc_check ?_, witnessSr_ttc_check ?_⟩
    · simp [witnessSrPos, witnessSrVel, witnessSrSpec, SrLmpcSpec.windowAt, witnessSrLeadFull]
      norm_num
    · simp [witnessSrPos, witnessSrVel, witnessSrSpec, SrLmpcSpec.windowAt, witnessSrLeadFull]
      norm_num
    · simp [witnessSrPos, witnessSrVel, witnessSrSpec, SrLmpcSpec.windowAt, witnessSrLeadFull]
  · change ∀ k : Fin 3, InBox witnessSrSpec.xMin witnessSrSpec.xMax
      (srHorizonStates witnessSrSpec witnessSrControl k)
    rw [witnessSr_fin3_forall, h0, h1, h2]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      (fin_cases j <;> simp [witnessSrSpec, SrLmpcSpec.windowAt] <;> norm_num)
  · fin_cases k
    · fin_cases j; simp [witnessSrSpec, SrLmpcSpec.windowAt, witnessSrControl]
    · fin_cases j; simp [witnessSrSpec, SrLmpcSpec.windowAt, witnessSrControl]; norm_num
  · rw [show (Fin.last 2 : Fin 3) = 2 from rfl, h2]; rfl

/-- One-step receding-horizon shift from `tau = 0` to `tau = 1` on the concrete 2-state witness,
preserving MINLP feasibility and decreasing the objective value by at least the first-step stage
cost. -/
theorem srLmpc_witness_shift :
    let specNext := SrLmpcSpec.windowAt witnessSrStep witnessSrPos witnessSrVel
      witnessSrLeadFull 1 1 witnessSrTtcMinFull
      (WithLp.toLp 2 ![-10, 0]) (WithLp.toLp 2 ![100, 20])
      (WithLp.toLp 2 ![-5]) (WithLp.toLp 2 ![5])
      witnessSrHistStates witnessSrHistCostToGo 2 1 (by omega)
      (srHorizonStates witnessSrSpec witnessSrControl ⟨1, Nat.succ_lt_succ (by omega : 0 < 2)⟩)
    ∃ (uNext : Fin 2 → EuclideanSpace ℝ (Fin 1)) (zetaNext : Fin 2 → Fin 5 → ℝ),
      IsSrLmpcMinlpFeasible specNext uNext zetaNext ∧
      srLmpcMinlpCost specNext uNext zetaNext +
        (weightedNormSq 1
          (srHorizonStates witnessSrSpec witnessSrControl
            ⟨1, Nat.succ_lt_succ (by omega : 0 < 2)⟩ - witnessSrLeadFull 1) +
        weightedNormSq 1 (witnessSrControl ⟨0, by omega⟩)) ≤
        srLmpcMinlpCost witnessSrSpec witnessSrControl witnessSrSelector := by
  have hzeta : witnessSrSelector 1 2 = 1 := indicatorSelector_apply_self 1 2
  have huTail_step : witnessSrStep (witnessSrHistStates 1 2) (witnessSrHistControls 1 2) =
      witnessSrHistStates 1 3 := by
    change witnessSrStep (WithLp.toLp 2 ![24, 10]) (WithLp.toLp 2 ![0]) = WithLp.toLp 2 ![34, 10]
    rw [witnessSrStep_apply]; norm_num
  have huTail_box : InBox (WithLp.toLp 2 ![-5]) (WithLp.toLp 2 ![5])
      (witnessSrHistControls 1 2) := by
    rw [inBox_iff]; intro j; fin_cases j; simp [witnessSrHistControls]
  have hxNext_box : InBox (WithLp.toLp 2 ![-10, 0]) (WithLp.toLp 2 ![100, 20])
      (witnessSrHistStates 1 3) := by
    rw [inBox_iff]; intro j; fin_cases j <;> (simp [witnessSrHistStates]; norm_num)
  have hxNext_ttc : (witnessSrTtcMinFull 3 : WithTop ℝ) ≤
      timeToCollision witnessSrPos witnessSrVel
        (witnessSrHistStates 1 3) (witnessSrLeadFull 3) := by
    refine witnessSr_ttc_check ?_
    simp [witnessSrPos, witnessSrVel, witnessSrHistStates, witnessSrLeadFull]
  have hbellman :
      weightedNormSq 1 (witnessSrHistStates 1 3 - witnessSrLeadFull 3) +
      weightedNormSq 1 (witnessSrHistControls 1 2) +
      witnessSrHistCostToGo 1 3 ≤ witnessSrHistCostToGo 1 2 := by
    have hrec := backwardCostToGo_castSucc 4
      (fun k ↦ weightedNormSq 1 (witnessSrHistStates 1 k.succ - witnessSrLeadFull k.succ) +
        weightedNormSq 1 (witnessSrHistControls 1 k))
      (l1TerminalApprox (witnessSrHistStates 1 (Fin.last 4)) (witnessSrLeadFull (Fin.last 4)))
      (2 : Fin 4)
    change _ + _ + witnessSrHistCostToGo 1 (2 : Fin 4).succ ≤
      witnessSrHistCostToGo 1 (2 : Fin 4).castSucc
    rw [witnessSrHistCostToGo, witnessSrHistCostToGo, hrec]; exact le_rfl
  exact srLmpc_receding_horizon_shift_windowAt witnessSrStep witnessSrPos witnessSrVel
    witnessSrLeadFull 1 1 witnessSrTtcMinFull
    (WithLp.toLp 2 ![-10, 0]) (WithLp.toLp 2 ![100, 20])
    (WithLp.toLp 2 ![-5]) (WithLp.toLp 2 ![5])
    witnessSrHistStates witnessSrHistCostToGo 0 (by omega) (by omega)
    (WithLp.toLp 2 ![0, 12]) witnessSrControl witnessSrSelector
    srLmpc_witness_feasible hzeta (by omega : (2 : Fin 5).1 < 4)
    (witnessSrHistControls 1 2) huTail_step huTail_box hxNext_box hxNext_ttc hbellman

end Witness

end Papers.arxiv_1908_02879
