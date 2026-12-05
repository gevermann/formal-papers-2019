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

public import Papers.arxiv_1907_06701.StoppingEquivalence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Bellman Recursion and Filtered-Markov Optimality for CLPTAC-Om

Backward Bellman dynamic programming recursion, model-independent filtered-Markov optimal stopping
and absorbed-MDP optimality theorems, and empty-volume penalty monotonicity for the output
maximization container loading problem with time availability constraints (`arXiv:1907.06701v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_06701.generalBellmanValue`, `Papers.arxiv_1907_06701.clptacValueFn`,
  `Papers.arxiv_1907_06701.generalBellmanPolicy`,
  `Papers.arxiv_1907_06701.generalBellmanStoppingTime`,
  `Papers.arxiv_1907_06701.clptacBellmanPolicy`,
  `Papers.arxiv_1907_06701.clptacBellmanStoppingTime`:
  backward Bellman dynamic programming value functions and greedy Bellman stopping policies.
* `Papers.arxiv_1907_06701.IsFilteredMarkovChain`,
  `Papers.arxiv_1907_06701.isLeast_expected_generalStoppingCost`,
  `Papers.arxiv_1907_06701.isLeast_expected_clptacStoppingCost`,
  `Papers.arxiv_1907_06701.isLeast_expected_totalMdpCost`:
  filtered finite-candidate Markov chain optimality theorems showing that the expected value
  $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ is the exact minimum expected cost over all horizon
  stopping times and adapted policies, independent of the specific arrival probability model.
* `Papers.arxiv_1907_06701.generalBellmanValue_mono`,
  `Papers.arxiv_1907_06701.clptacValueFn_mono_mu`,
  `Papers.arxiv_1907_06701.integral_clptacValueFn_mono_mu`:
  monotonicity of the Bellman value functions in the empty-volume penalty parameter $\mu$.

## Source correspondence

Formalizes `ms.tex` (`arXiv:1907.06701v1`), Section
 (lines 126--136, 149):
* Equations  and
   and optimality of
  $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ independent of the arrival model:
  `generalBellmanValue`, `clptacValueFn`, `clptacValueFn_step`, `clptacValueFn_terminal`,
  `IsFilteredMarkovChain`, `isLeast_expected_clptacStoppingCost`, `isLeast_expected_totalMdpCost`.

## Formalization Notes

None in this module (the terminal empty-set state-space separation in Equations
-- is formalized in `StoppingEquivalence`, and the
time-varying arrival normalization in Equation  is formalized in
`ArrivalProcess`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_1907_06701

/-! ### Backward Bellman Recursion and Filtered-Markov Optimality -/

section BellmanOptimality

/-- Recursive helper defining the backward Bellman value indexed by countdown `d = N - t`. -/
noncomputable def generalBellmanAux {S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, x => 1 / (N : ℝ) + termPenalty x
  | d + 1, t, x =>
      min
        (1 / (N : ℝ) + ∑ y ∈ candidates (t + 1),
          ρ t y x * generalBellmanAux N candidates ρ stopPenalty termPenalty d (t + 1) y)
        (1 / (N : ℝ) + stopPenalty x)

/-- Backward dynamic programming value function $\mathcal{V}_t(x)$ for a finite-horizon optimal
stopping problem with candidate state sets `candidates`, transition kernel `ρ t y x` (from period
`t` state `x` to period `t + 1` state `y`), and penalties `stopPenalty`, `termPenalty`. -/
noncomputable def generalBellmanValue {S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ) (t : ℕ) (x : S) : ℝ :=
  generalBellmanAux N candidates ρ stopPenalty termPenalty (N - t) t x

/-- For $t \ge N$, `generalBellmanValue` evaluates to the terminal cost
$1/N + \mathrm{termPenalty}(x)$. -/
theorem generalBellmanValue_of_ge {S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ) {t : ℕ} (ht : N ≤ t) (x : S) :
    generalBellmanValue N candidates ρ stopPenalty termPenalty t x =
      1 / (N : ℝ) + termPenalty x := by
  rw [generalBellmanValue, Nat.sub_eq_zero_of_le ht]
  rfl

@[simp]
theorem generalBellmanValue_terminal {S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ) (x : S) :
    generalBellmanValue N candidates ρ stopPenalty termPenalty N x =
      1 / (N : ℝ) + termPenalty x :=
  generalBellmanValue_of_ge N candidates ρ stopPenalty termPenalty le_rfl x

/-- One-step backward Bellman recursion for `generalBellmanValue` at any period $t < N$. -/
theorem generalBellmanValue_of_lt {S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ) {t : ℕ} (ht : t < N) (x : S) :
    generalBellmanValue N candidates ρ stopPenalty termPenalty t x =
      min
        (1 / (N : ℝ) + ∑ y ∈ candidates (t + 1),
          ρ t y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (t + 1) y)
        (1 / (N : ℝ) + stopPenalty x) := by
  have hsub : N - t = (N - (t + 1)) + 1 := by omega
  rw [generalBellmanValue, hsub]
  rfl

/-- Bellman dynamic programming value function $\mathcal{V}_t(X)$ specialized to CLPTAC-Om. -/
noncomputable def clptacValueFn {ι : Type*} (N : ℕ) (candidates : ℕ → Finset (Finset ι))
    (ρ : ℕ → Finset ι → Finset ι → ℝ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (t : ℕ) (X : Finset ι) : ℝ :=
  generalBellmanValue N candidates ρ
    (fun s ↦ μ * emptyVolumeFraction containerDim boxDim s)
    (fun s ↦ cuboidVolume containerDim *
      (⌈unloadedVolume containerDim boxDim s / cuboidVolume containerDim⌉ : ℝ))
    t X

theorem clptacValueFn_def {ι : Type*} (N : ℕ) (candidates : ℕ → Finset (Finset ι))
    (ρ : ℕ → Finset ι → Finset ι → ℝ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (t : ℕ) (X : Finset ι) :
    clptacValueFn N candidates ρ containerDim boxDim μ t X =
      generalBellmanValue N candidates ρ
        (fun s ↦ μ * emptyVolumeFraction containerDim boxDim s)
        (fun s ↦ cuboidVolume containerDim *
          (⌈unloadedVolume containerDim boxDim s / cuboidVolume containerDim⌉ : ℝ))
        t X :=
  rfl

@[simp]
theorem clptacValueFn_terminal {ι : Type*} (N : ℕ) (candidates : ℕ → Finset (Finset ι))
    (ρ : ℕ → Finset ι → Finset ι → ℝ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (X : Finset ι) :
    clptacValueFn N candidates ρ containerDim boxDim μ N X =
      1 / (N : ℝ) + cuboidVolume containerDim *
        (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ) :=
  generalBellmanValue_terminal N candidates ρ _ _ X

/-- Backward Bellman step for `clptacValueFn` at any non-terminal period
$t \in \mathrm{nonTerminalPeriods}\,N$. -/
theorem clptacValueFn_step {ι : Type*} (N : ℕ) (candidates : ℕ → Finset (Finset ι))
    (ρ : ℕ → Finset ι → Finset ι → ℝ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) {t : ℕ} (ht : t ∈ nonTerminalPeriods N) (X : Finset ι) :
    clptacValueFn N candidates ρ containerDim boxDim μ t X =
      min
        (1 / (N : ℝ) + ∑ y ∈ candidates (t + 1),
          ρ t y X * clptacValueFn N candidates ρ containerDim boxDim μ (t + 1) y)
        (1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim X) :=
  generalBellmanValue_of_lt N candidates ρ _ _ (mem_nonTerminalPeriods_iff.mp ht).2 X

/-- Greedy Bellman policy selecting load (`0`) whenever immediate stopping cost is at most the
expected continuation cost, and wait (`1`) otherwise. -/
noncomputable def generalBellmanPolicy {Ω S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (t : ℕ) (ω : Ω) : Fin 2 :=
  if 1 / (N : ℝ) + stopPenalty (X t ω) ≤
      1 / (N : ℝ) + ∑ y ∈ candidates (t + 1),
        ρ t y (X t ω) * generalBellmanValue N candidates ρ stopPenalty termPenalty (t + 1) y then
    0
  else 1

theorem generalBellmanPolicy_def {Ω S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (t : ℕ) (ω : Ω) :
    generalBellmanPolicy N candidates ρ stopPenalty termPenalty X t ω =
      if 1 / (N : ℝ) + stopPenalty (X t ω) ≤
          1 / (N : ℝ) + ∑ y ∈ candidates (t + 1),
            ρ t y (X t ω) *
              generalBellmanValue N candidates ρ stopPenalty termPenalty (t + 1) y then
        0
      else 1 :=
  rfl

/-- Optimal stopping time induced by `generalBellmanPolicy`. -/
noncomputable def generalBellmanStoppingTime {Ω S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (ω : Ω) : ℕ :=
  policyStoppingTime N (generalBellmanPolicy N candidates ρ stopPenalty termPenalty X) ω

theorem generalBellmanStoppingTime_def {Ω S : Type*} (N : ℕ) (candidates : ℕ → Finset S)
    (ρ : ℕ → S → S → ℝ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (ω : Ω) :
    generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X ω =
      policyStoppingTime N (generalBellmanPolicy N candidates ρ stopPenalty termPenalty X) ω :=
  rfl

/-- Greedy Bellman policy specialized to CLPTAC-Om. -/
noncomputable def clptacBellmanPolicy {Ω ι : Type*} (N : ℕ)
    (candidates : ℕ → Finset (Finset ι)) (ρ : ℕ → Finset ι → Finset ι → ℝ)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) (t : ℕ) (ω : Ω) : Fin 2 :=
  generalBellmanPolicy N candidates ρ
    (fun s ↦ μ * emptyVolumeFraction containerDim boxDim s)
    (fun s ↦ cuboidVolume containerDim *
      (⌈unloadedVolume containerDim boxDim s / cuboidVolume containerDim⌉ : ℝ))
    X t ω

theorem clptacBellmanPolicy_def {Ω ι : Type*} (N : ℕ)
    (candidates : ℕ → Finset (Finset ι)) (ρ : ℕ → Finset ι → Finset ι → ℝ)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) (t : ℕ) (ω : Ω) :
    clptacBellmanPolicy N candidates ρ containerDim boxDim μ X t ω =
      generalBellmanPolicy N candidates ρ
        (fun s ↦ μ * emptyVolumeFraction containerDim boxDim s)
        (fun s ↦ cuboidVolume containerDim *
          (⌈unloadedVolume containerDim boxDim s / cuboidVolume containerDim⌉ : ℝ))
        X t ω :=
  rfl

/-- Greedy Bellman stopping time specialized to CLPTAC-Om. -/
noncomputable def clptacBellmanStoppingTime {Ω ι : Type*} (N : ℕ)
    (candidates : ℕ → Finset (Finset ι)) (ρ : ℕ → Finset ι → Finset ι → ℝ)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) (ω : Ω) : ℕ :=
  policyStoppingTime N (clptacBellmanPolicy N candidates ρ containerDim boxDim μ X) ω

theorem clptacBellmanStoppingTime_def {Ω ι : Type*} (N : ℕ)
    (candidates : ℕ → Finset (Finset ι)) (ρ : ℕ → Finset ι → Finset ι → ℝ)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    (X : ℕ → Ω → Finset ι) (ω : Ω) :
    clptacBellmanStoppingTime N candidates ρ containerDim boxDim μ X ω =
      policyStoppingTime N (clptacBellmanPolicy N candidates ρ containerDim boxDim μ X) ω :=
  rfl

/-- A discrete-time process `X` on `(Ω, P, ℱ)` is a finite-candidate filtered Markov chain with
transition kernel `ρ` over horizon `N` if at each period `t ∈ timePeriods N` its values lie in the
finite candidate set `candidates t` with `ℱ t`-measurable level sets, and for every non-terminal
period `t`, states `x ∈ candidates t`, `y ∈ candidates (t + 1)`, and `ℱ t`-measurable event `E`,
$\mathbb{P}(E \cap \{X_t = x, X_{t+1} = y\}) = \rho_t(y \mid x)\,\mathbb{P}(E \cap \{X_t = x\})$. -/
def IsFilteredMarkovChain {Ω S : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ m0) (N : ℕ)
    (candidates : ℕ → Finset S) (ρ : ℕ → S → S → ℝ) (X : ℕ → Ω → S) : Prop :=
  (∀ t ∈ timePeriods N,
    (∀ ω, X t ω ∈ candidates t) ∧
    ∀ x ∈ candidates t, MeasurableSet[ℱ t] {ω | X t ω = x}) ∧
  (∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, ∀ y ∈ candidates (t + 1),
    ∀ E : Set Ω, MeasurableSet[ℱ t] E →
      P.real (E ∩ {ω | X t ω = x ∧ X (t + 1) ω = y}) =
        ρ t y x * P.real (E ∩ {ω | X t ω = x}))

theorem isFilteredMarkovChain_def {Ω S : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ m0) (N : ℕ)
    (candidates : ℕ → Finset S) (ρ : ℕ → S → S → ℝ) (X : ℕ → Ω → S) :
    IsFilteredMarkovChain P ℱ N candidates ρ X =
      ((∀ t ∈ timePeriods N,
        (∀ ω, X t ω ∈ candidates t) ∧
        ∀ x ∈ candidates t, MeasurableSet[ℱ t] {ω | X t ω = x}) ∧
      (∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, ∀ y ∈ candidates (t + 1),
        ∀ E : Set Ω, MeasurableSet[ℱ t] E →
          P.real (E ∩ {ω | X t ω = x ∧ X (t + 1) ω = y}) =
            ρ t y x * P.real (E ∩ {ω | X t ω = x}))) :=
  rfl

@[simp, grind =]
theorem isFilteredMarkovChain_iff {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ} {X : ℕ → Ω → S} :
    IsFilteredMarkovChain P ℱ N candidates ρ X ↔
      (∀ t ∈ timePeriods N,
        (∀ ω, X t ω ∈ candidates t) ∧
        ∀ x ∈ candidates t, MeasurableSet[ℱ t] {ω | X t ω = x}) ∧
      (∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, ∀ y ∈ candidates (t + 1),
        ∀ E : Set Ω, MeasurableSet[ℱ t] E →
          P.real (E ∩ {ω | X t ω = x ∧ X (t + 1) ω = y}) =
            ρ t y x * P.real (E ∩ {ω | X t ω = x})) :=
  Iff.rfl

/-- The greedy Bellman policy is adapted to `ℱ` for any filtered Markov chain `X`. -/
theorem isAdaptedPolicy_generalBellmanPolicy {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsAdaptedPolicy ℱ N
      (generalBellmanPolicy N candidates ρ stopPenalty termPenalty X) := by
  classical
  intro t ht
  have ht_mem : t ∈ timePeriods N := nonTerminalPeriods_subset_timePeriods N ht
  let cond : S → Prop := fun x ↦
    1 / (N : ℝ) + stopPenalty x ≤
      1 / (N : ℝ) + ∑ y ∈ candidates (t + 1),
        ρ t y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (t + 1) y
  have hset :
      {ω | generalBellmanPolicy N candidates ρ stopPenalty termPenalty X t ω = 0} =
        ⋃ x ∈ (candidates t).filter cond, {ω | X t ω = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, generalBellmanPolicy_def, Set.mem_iUnion, Finset.mem_filter,
      exists_prop, cond]
    constructor
    · intro h0
      have hc : cond (X t ω) := by
        by_contra hnc; rw [ite_eq_right hnc] at h0; exact one_ne_zero h0
      exact ⟨X t ω, ⟨(hM.1 t ht_mem).1 ω, hc⟩, rfl⟩
    · rintro ⟨x, ⟨_, hc⟩, hEq⟩; rw [hEq, ite_eq_left hc]
  rw [hset]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun x hx ↦
    (hM.1 t ht_mem).2 x (Finset.mem_filter.mp hx).1

/-- The greedy Bellman stopping time is a horizon-bounded stopping time. -/
theorem isHorizonStoppingTime_generalBellmanStoppingTime {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsHorizonStoppingTime ℱ N
      (generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X) :=
  isHorizonStoppingTime_policyStoppingTime hN
    (isAdaptedPolicy_generalBellmanPolicy stopPenalty termPenalty hM)

/-- The CLPTAC-Om greedy Bellman policy is adapted to `ℱ`. -/
theorem isAdaptedPolicy_clptacBellmanPolicy {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsAdaptedPolicy ℱ N
      (clptacBellmanPolicy N candidates ρ containerDim boxDim μ X) :=
  isAdaptedPolicy_generalBellmanPolicy _ _ hM

/-- The CLPTAC-Om greedy Bellman stopping time is a horizon-bounded stopping time. -/
theorem isHorizonStoppingTime_clptacBellmanStoppingTime {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsHorizonStoppingTime ℱ N
      (clptacBellmanStoppingTime N candidates ρ containerDim boxDim μ X) :=
  isHorizonStoppingTime_generalBellmanStoppingTime hN _ _ hM

/-! #### Integrability and Set-Integral Decomposition Helpers -/

private lemma measurableSet_state_eq {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ} {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {t : ℕ} (ht : t ∈ timePeriods N) {x : S} (hx : x ∈ candidates t) :
    MeasurableSet {ω | X t ω = x} :=
  ℱ.le t _ ((hM.1 t ht).2 x hx)

private lemma eq_sum_indicator_state {Ω S : Type*} {candidates : Finset S} {Y : Ω → S}
    (hY : ∀ ω, Y ω ∈ candidates) (g : Ω → ℝ) :
    g = fun ω ↦ ∑ x ∈ candidates, Set.indicator {ω' | Y ω' = x} g ω := by
  ext ω
  rw [Finset.sum_eq_single (Y ω)]
  · simp [Set.indicator]
  · intro x _ hne; simp [Set.indicator, Ne.symm hne]
  · intro hnot; exact absurd (hY ω) hnot

private lemma integrable_comp_state {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ} {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {t : ℕ} (ht : t ∈ timePeriods N) (f : S → ℝ) :
    Integrable (fun ω ↦ f (X t ω)) P := by
  have hfun : (fun ω ↦ f (X t ω)) =
      fun ω ↦ ∑ x ∈ candidates t, Set.indicator {ω' | X t ω' = x} (fun _ ↦ f x) ω := by
    ext ω
    rw [Finset.sum_eq_single (X t ω)]
    · simp [Set.indicator]
    · intro x _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd ((hM.1 t ht).1 ω) hnot
  rw [hfun]
  exact integrable_finsetSum (candidates t) fun x hx ↦
    (integrable_const (f x)).indicator (measurableSet_state_eq hM ht hx)

private lemma setIntegral_comp_state {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ} {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {t : ℕ} (ht : t ∈ timePeriods N) (f : S → ℝ) (E : Set Ω) :
    ∫ ω in E, f (X t ω) ∂P =
      ∑ x ∈ candidates t, f x * P.real (E ∩ {ω | X t ω = x}) := by
  have hfun : (fun ω ↦ f (X t ω)) =
      fun ω ↦ ∑ x ∈ candidates t, Set.indicator {ω' | X t ω' = x} (fun _ ↦ f x) ω := by
    ext ω
    rw [Finset.sum_eq_single (X t ω)]
    · simp [Set.indicator]
    · intro x _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd ((hM.1 t ht).1 ω) hnot
  rw [hfun, integral_finsetSum _ fun x hx ↦
    ((integrable_const (f x)).indicator (measurableSet_state_eq hM ht hx)).integrableOn]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [setIntegral_indicator (measurableSet_state_eq hM ht hx), setIntegral_const, smul_eq_mul,
    mul_comm]

private lemma setIntegral_eq_sum_state {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {N : ℕ}
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ} {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {t : ℕ} (ht : t ∈ timePeriods N) {g : Ω → ℝ} (hg : Integrable g P) (E : Set Ω) :
    ∫ ω in E, g ω ∂P =
      ∑ x ∈ candidates t, ∫ ω in E ∩ {ω' | X t ω' = x}, g ω ∂P := by
  have hfun := eq_sum_indicator_state (hM.1 t ht).1 g
  conv_lhs => rw [hfun]
  rw [integral_finsetSum _ fun x hx ↦
    (hg.indicator (measurableSet_state_eq hM ht hx)).integrableOn]
  exact Finset.sum_congr rfl fun x hx ↦ setIntegral_indicator (measurableSet_state_eq hM ht hx)

private lemma measurableSet_stoppingTime_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ))) (t : ℕ) :
    MeasurableSet {ω | τ ω = t} := by
  cases t with
  | zero =>
    have hset : {ω | τ ω = 0} = {ω | (τ ω : WithTop ℕ) ≤ (0 : ℕ)} := by ext ω; simp
    rw [hset]
    exact ℱ.le 0 _ (hτ 0)
  | succ n =>
    have hset : {ω | τ ω = n + 1} =
        {ω | (τ ω : WithTop ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ)} \
          {ω | (τ ω : WithTop ℕ) ≤ (n : ℕ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Nat.cast_le]; omega
    rw [hset]
    exact (ℱ.le (n + 1) _ (hτ (n + 1))).diff (ℱ.le n _ (hτ n))

private noncomputable def costToGo {Ω S : Type*} (N : ℕ) (stopPenalty termPenalty : S → ℝ)
    (X : ℕ → Ω → S) (τ : Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  if τ ω < N then ((τ ω - k : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) + stopPenalty (X (τ ω) ω)
  else ((N - k : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) + termPenalty (X N ω)

private lemma costToGo_one_eq_generalStoppingCost {Ω S : Type*} {N : ℕ} (hN : 1 ≤ N)
    (stopPenalty termPenalty : S → ℝ) (X : ℕ → Ω → S) {τ : Ω → ℕ} {ω : Ω}
    (hτ : τ ω ∈ timePeriods N) :
    costToGo N stopPenalty termPenalty X τ 1 ω =
      generalStoppingCost N stopPenalty termPenalty X τ ω := by
  rcases mem_timePeriods_iff.mp hτ with ⟨hτ1, _⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [costToGo, generalStoppingCost_def]
  split_ifs with hlt
  · have hsub : ((τ ω - 1 : ℕ) : ℝ) + 1 = (τ ω : ℝ) := by norm_cast; exact Nat.sub_add_cancel hτ1
    rw [← add_div, hsub]
  · have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by norm_cast; exact Nat.sub_add_cancel hN
    rw [← add_div, hsub, div_self hNne]

private lemma costToGo_terminal {Ω S : Type*} {N : ℕ}
    (stopPenalty termPenalty : S → ℝ) (X : ℕ → Ω → S) {τ : Ω → ℕ} {ω : Ω}
    (hge : N ≤ τ ω) :
    costToGo N stopPenalty termPenalty X τ N ω = 1 / (N : ℝ) + termPenalty (X N ω) := by
  rw [costToGo, ite_eq_right (not_lt_of_ge hge)]
  simp

private lemma costToGo_eq_stop {Ω S : Type*} {N k : ℕ} (hk : k < N)
    (stopPenalty termPenalty : S → ℝ) (X : ℕ → Ω → S) {τ : Ω → ℕ} {ω : Ω}
    (hτk : τ ω = k) :
    costToGo N stopPenalty termPenalty X τ k ω = 1 / (N : ℝ) + stopPenalty (X k ω) := by
  rw [costToGo, hτk, ite_eq_left hk]
  simp

private lemma costToGo_eq_wait {Ω S : Type*} {N k : ℕ} (hk : k < N)
    (stopPenalty termPenalty : S → ℝ) (X : ℕ → Ω → S) {τ : Ω → ℕ} {ω : Ω}
    (hgt : k < τ ω) :
    costToGo N stopPenalty termPenalty X τ k ω =
      1 / (N : ℝ) + costToGo N stopPenalty termPenalty X τ (k + 1) ω := by
  rw [costToGo, costToGo]
  split_ifs with hlt
  · have hsub : τ ω - k = (τ ω - (k + 1)) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, add_div]; ring
  · have hsub : N - k = (N - (k + 1)) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, add_div]; ring

private lemma integrable_costToGo {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) (k : ℕ) :
    Integrable (costToGo N stopPenalty termPenalty X τ k) P := by
  have hfun : costToGo N stopPenalty termPenalty X τ k =
      fun ω ↦ ∑ t ∈ timePeriods N, Set.indicator {ω' | τ ω' = t}
        (fun ω' ↦
          if t < N then ((t - k : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) + stopPenalty (X t ω')
          else ((N - k : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) + termPenalty (X N ω')) ω := by
    ext ω
    rw [Finset.sum_eq_single (τ ω)]
    · simp [Set.indicator, costToGo]
    · intro t _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd (hτ.2 ω) hnot
  rw [hfun]
  refine integrable_finsetSum (timePeriods N) fun t ht ↦
    Integrable.indicator ?_ (measurableSet_stoppingTime_eq hτ.1 t)
  by_cases hlt : t < N
  · simp only [hlt, ↓reduceIte]
    exact (integrable_const _).add (integrable_comp_state hM ht stopPenalty)
  · simp only [hlt, ↓reduceIte]
    exact (integrable_const _).add
      (integrable_comp_state hM (mem_timePeriods_iff.mpr ⟨hN, le_rfl⟩) termPenalty)

/-- The general optimal-stopping cost is integrable for every horizon-bounded stopping time. -/
theorem integrable_generalStoppingCost {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) :
    Integrable (generalStoppingCost N stopPenalty termPenalty X τ) P := by
  have heq : generalStoppingCost N stopPenalty termPenalty X τ =
      costToGo N stopPenalty termPenalty X τ 1 :=
    funext fun ω ↦ (costToGo_one_eq_generalStoppingCost hN stopPenalty termPenalty X (hτ.2 ω)).symm
  rw [heq]
  exact integrable_costToGo hN stopPenalty termPenalty hM hτ 1

/-- The CLPTAC-Om stopping cost is integrable for every horizon-bounded stopping time. -/
theorem integrable_clptacStoppingCost {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) :
    Integrable (clptacStoppingCost N containerDim boxDim μ X τ) P :=
  integrable_generalStoppingCost hN _ _ hM hτ

/-- The absorbed-MDP total cost is integrable for every adapted policy. -/
theorem integrable_totalMdpCost {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {π : ℕ → Ω → Fin 2} (hπ : IsAdaptedPolicy ℱ N π) :
    Integrable (totalMdpCost N containerDim boxDim μ X π) P := by
  have heq : totalMdpCost N containerDim boxDim μ X π =
      clptacStoppingCost N containerDim boxDim μ X (policyStoppingTime N π) :=
    funext fun ω ↦ totalMdpCost_eq_clptacStoppingCost hN containerDim boxDim μ X π ω
  rw [heq]
  exact integrable_clptacStoppingCost hN containerDim boxDim μ hM
    (isHorizonStoppingTime_policyStoppingTime hN hπ)

/-- The period-1 Bellman value `fun ω ↦ generalBellmanValue ... 1 (X 1 ω)` is integrable. -/
theorem integrable_generalBellmanValue_one {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    Integrable
      (fun ω ↦ generalBellmanValue N candidates ρ stopPenalty termPenalty 1 (X 1 ω)) P :=
  integrable_comp_state hM (mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩) _

/-- The period-1 CLPTAC-Om Bellman value `fun ω ↦ clptacValueFn ... 1 (X 1 ω)` is integrable. -/
theorem integrable_clptacValueFn_one {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    Integrable
      (fun ω ↦ clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω)) P :=
  integrable_generalBellmanValue_one hN _ _ hM

/-! #### Backward Induction for Bellman Optimality -/

private lemma setIntegral_next_bellmanValue {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N k : ℕ}
    (hk : k ∈ nonTerminalPeriods N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {E : Set Ω} (hE : MeasurableSet[ℱ k] E) {x : S} (hx : x ∈ candidates k) :
    ∫ ω in E ∩ {ω' | X k ω' = x},
      generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) (X (k + 1) ω) ∂P =
      (∑ y ∈ candidates (k + 1),
        ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y) *
      P.real (E ∩ {ω' | X k ω' = x}) := by
  have hk1 : k + 1 ∈ timePeriods N := by
    rcases mem_nonTerminalPeriods_iff.mp hk with ⟨h1, hlt⟩
    exact mem_timePeriods_iff.mpr ⟨by omega, hlt⟩
  rw [setIntegral_comp_state hM hk1
    (generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1))
    (E ∩ {ω' | X k ω' = x}), Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hinter : (E ∩ {ω' | X k ω' = x}) ∩ {ω' | X (k + 1) ω' = y} =
      E ∩ {ω' | X k ω' = x ∧ X (k + 1) ω' = y} := by
    ext ω; simp [Set.mem_inter_iff, and_assoc]
  rw [hinter, hM.2 k hk x hx y hy E hE]
  ring

private lemma setIntegral_generalBellmanValue_le_costToGo {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) :
    ∀ d k, k ∈ timePeriods N → N - k = d →
      ∀ A : Set Ω, MeasurableSet[ℱ k] A → (∀ ω ∈ A, k ≤ τ ω) →
        ∫ ω in A,
          generalBellmanValue N candidates ρ stopPenalty termPenalty k (X k ω) ∂P ≤
        ∫ ω in A, costToGo N stopPenalty termPenalty X τ k ω ∂P := by
  intro d
  induction d with
  | zero =>
    intro k hk hdiff A hA hge
    have hkN : k = N := by have := (mem_timePeriods_iff.mp hk).2; omega
    have hcongr : Set.EqOn
        (fun ω ↦ generalBellmanValue N candidates ρ stopPenalty termPenalty k (X k ω))
        (costToGo N stopPenalty termPenalty X τ k) A := fun ω hω ↦ by
      have hgeN : N ≤ τ ω := hkN ▸ hge ω hω
      dsimp only
      rw [hkN, generalBellmanValue_terminal, costToGo_terminal stopPenalty termPenalty X hgeN]
    exact (setIntegral_congr_fun (ℱ.le k A hA) hcongr).le
  | succ d ih =>
    intro k hk hdiff A hA hge
    have hk_lt : k < N := by omega
    have hk_nt : k ∈ nonTerminalPeriods N :=
      mem_nonTerminalPeriods_iff.mpr ⟨(mem_timePeriods_iff.mp hk).1, hk_lt⟩
    have hk1_mem : k + 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨by omega, hk_lt⟩
    let Astop : Set Ω := A ∩ {ω | (τ ω : WithTop ℕ) ≤ (k : ℕ)}
    let Await : Set Ω := A ∩ {ω | (τ ω : WithTop ℕ) ≤ (k : ℕ)}ᶜ
    have hAstop_F : MeasurableSet[ℱ k] Astop := hA.inter (hτ.1 k)
    have hAwait_F : MeasurableSet[ℱ k] Await := hA.inter (hτ.1 k).compl
    have hAwait_m : MeasurableSet Await := ℱ.le k _ hAwait_F
    have hdisj : Disjoint Astop Await := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hunion : Astop ∪ Await = A := by
      ext ω; simp only [Set.mem_union, Astop, Await, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hV_int : Integrable
        (fun ω ↦ generalBellmanValue N candidates ρ stopPenalty termPenalty k (X k ω)) P :=
      integrable_comp_state hM hk _
    have hc_int : Integrable (costToGo N stopPenalty termPenalty X τ k) P :=
      integrable_costToGo hN stopPenalty termPenalty hM hτ k
    rw [← hunion,
      setIntegral_union hdisj hAwait_m hV_int.integrableOn hV_int.integrableOn,
      setIntegral_union hdisj hAwait_m hc_int.integrableOn hc_int.integrableOn]
    refine add_le_add ?_ ?_
    · have hstop_eq : Set.EqOn (costToGo N stopPenalty termPenalty X τ k)
          (fun ω ↦ 1 / (N : ℝ) + stopPenalty (X k ω)) Astop := fun ω hω ↦ by
        have hle : τ ω ≤ k := Nat.cast_le.mp (Set.mem_ofPred_eq.mp hω.2)
        exact costToGo_eq_stop hk_lt stopPenalty termPenalty X (le_antisymm hle (hge ω hω.1))
      rw [setIntegral_congr_fun (ℱ.le k _ hAstop_F) hstop_eq,
        setIntegral_comp_state hM hk
          (generalBellmanValue N candidates ρ stopPenalty termPenalty k) Astop,
        setIntegral_comp_state hM hk (fun x ↦ 1 / (N : ℝ) + stopPenalty x) Astop]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [generalBellmanValue_of_lt _ _ _ _ _ hk_lt]
      exact min_le_right _ _
    · rw [setIntegral_comp_state hM hk
          (generalBellmanValue N candidates ρ stopPenalty termPenalty k) Await,
        setIntegral_eq_sum_state hM hk hc_int Await]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      let Bx : Set Ω := Await ∩ {ω | X k ω = x}
      have hBx_Fk : MeasurableSet[ℱ k] Bx := hAwait_F.inter ((hM.1 k hk).2 x hx)
      have hBx_ge : ∀ ω ∈ Bx, k + 1 ≤ τ ω := fun ω hω ↦ by
        have hnot : ¬ (τ ω ≤ k) := fun hle ↦ hω.1.2 (Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr hle))
        omega
      have hwait_congr : Set.EqOn (costToGo N stopPenalty termPenalty X τ k)
          (fun ω ↦ 1 / (N : ℝ) + costToGo N stopPenalty termPenalty X τ (k + 1) ω) Bx :=
        fun ω hω ↦ costToGo_eq_wait hk_lt stopPenalty termPenalty X (by have := hBx_ge ω hω; omega)
      have hc1_int : Integrable (costToGo N stopPenalty termPenalty X τ (k + 1)) P :=
        integrable_costToGo hN stopPenalty termPenalty hM hτ (k + 1)
      have hih := ih (k + 1) hk1_mem (by omega) Bx (ℱ.mono (Nat.le_succ k) _ hBx_Fk) hBx_ge
      have hnext := setIntegral_next_bellmanValue hk_nt stopPenalty termPenalty hM hAwait_F hx
      have hle_val : generalBellmanValue N candidates ρ stopPenalty termPenalty k x ≤
          1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
            ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y := by
        rw [generalBellmanValue_of_lt _ _ _ _ _ hk_lt]
        exact min_le_left _ _
      calc
        generalBellmanValue N candidates ρ stopPenalty termPenalty k x * P.real Bx
            ≤ (1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
                ρ k y x *
                  generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y) *
              P.real Bx := mul_le_mul_of_nonneg_right hle_val measureReal_nonneg
        _ = ∫ _ in Bx, (1 / (N : ℝ)) ∂P +
              ∫ ω in Bx, generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1)
                (X (k + 1) ω) ∂P := by
              rw [add_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real Bx), ← hnext]
        _ ≤ ∫ _ in Bx, (1 / (N : ℝ)) ∂P +
              ∫ ω in Bx, costToGo N stopPenalty termPenalty X τ (k + 1) ω ∂P :=
              add_le_add_right hih _
        _ = ∫ ω in Bx, costToGo N stopPenalty termPenalty X τ k ω ∂P := by
              rw [← integral_add (integrable_const _).integrableOn hc1_int.integrableOn]
              exact (setIntegral_congr_fun (ℱ.le k _ hBx_Fk) hwait_congr).symm

private lemma setIntegral_costToGo_generalBellmanStoppingTime_eq {Ω S : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    ∀ d k, k ∈ timePeriods N → N - k = d →
      ∀ A : Set Ω, MeasurableSet[ℱ k] A →
        (∀ ω ∈ A, k ≤ generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X ω) →
        ∫ ω in A, costToGo N stopPenalty termPenalty X
          (generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X) k ω ∂P =
        ∫ ω in A,
          generalBellmanValue N candidates ρ stopPenalty termPenalty k (X k ω) ∂P := by
  let πStar := generalBellmanPolicy N candidates ρ stopPenalty termPenalty X
  let τStar := generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X
  have hτStar : IsHorizonStoppingTime ℱ N τStar :=
    isHorizonStoppingTime_generalBellmanStoppingTime hN stopPenalty termPenalty hM
  intro d
  induction d with
  | zero =>
    intro k hk hdiff A hA hge
    have hkN : k = N := by have := (mem_timePeriods_iff.mp hk).2; omega
    have hcongr : Set.EqOn (costToGo N stopPenalty termPenalty X τStar k)
        (fun ω ↦ generalBellmanValue N candidates ρ stopPenalty termPenalty k (X k ω)) A :=
      fun ω hω ↦ by
        have hgeN : N ≤ τStar ω := hkN ▸ hge ω hω
        dsimp only
        rw [hkN, generalBellmanValue_terminal, costToGo_terminal stopPenalty termPenalty X hgeN]
    exact setIntegral_congr_fun (ℱ.le k A hA) hcongr
  | succ d ih =>
    intro k hk hdiff A hA hge
    have hk_lt : k < N := by omega
    have hk_nt : k ∈ nonTerminalPeriods N :=
      mem_nonTerminalPeriods_iff.mpr ⟨(mem_timePeriods_iff.mp hk).1, hk_lt⟩
    have hk1_mem : k + 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨by omega, hk_lt⟩
    let Astop : Set Ω := A ∩ {ω | (τStar ω : WithTop ℕ) ≤ (k : ℕ)}
    let Await : Set Ω := A ∩ {ω | (τStar ω : WithTop ℕ) ≤ (k : ℕ)}ᶜ
    have hAstop_F : MeasurableSet[ℱ k] Astop := hA.inter (hτStar.1 k)
    have hAwait_F : MeasurableSet[ℱ k] Await := hA.inter (hτStar.1 k).compl
    have hAwait_m : MeasurableSet Await := ℱ.le k _ hAwait_F
    have hdisj : Disjoint Astop Await := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hunion : Astop ∪ Await = A := by
      ext ω; simp only [Set.mem_union, Astop, Await, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hV_int : Integrable
        (fun ω ↦ generalBellmanValue N candidates ρ stopPenalty termPenalty k (X k ω)) P :=
      integrable_comp_state hM hk _
    have hc_int : Integrable (costToGo N stopPenalty termPenalty X τStar k) P :=
      integrable_costToGo hN stopPenalty termPenalty hM hτStar k
    rw [← hunion,
      setIntegral_union hdisj hAwait_m hc_int.integrableOn hc_int.integrableOn,
      setIntegral_union hdisj hAwait_m hV_int.integrableOn hV_int.integrableOn]
    congr 1
    · have hstop_eq : Set.EqOn (costToGo N stopPenalty termPenalty X τStar k)
          (fun ω ↦ 1 / (N : ℝ) + stopPenalty (X k ω)) Astop := fun ω hω ↦ by
        have hle : τStar ω ≤ k := Nat.cast_le.mp (Set.mem_ofPred_eq.mp hω.2)
        exact costToGo_eq_stop hk_lt stopPenalty termPenalty X (le_antisymm hle (hge ω hω.1))
      rw [setIntegral_congr_fun (ℱ.le k _ hAstop_F) hstop_eq,
        setIntegral_comp_state hM hk (fun x ↦ 1 / (N : ℝ) + stopPenalty x) Astop,
        setIntegral_comp_state hM hk
          (generalBellmanValue N candidates ρ stopPenalty termPenalty k) Astop]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hne : (Astop ∩ {ω | X k ω = x}).Nonempty
      · rcases hne with ⟨ω₀, hω₀_stop, hω₀_x⟩
        have hτk : τStar ω₀ = k :=
          le_antisymm (Nat.cast_le.mp (Set.mem_ofPred_eq.mp hω₀_stop.2)) (hge ω₀ hω₀_stop.1)
        have hπ0 : πStar k ω₀ = 0 := by
          have hlt0 : policyStoppingTime N πStar ω₀ < N := by change τStar ω₀ < N; omega
          have h0 := policy_eq_zero_of_policyStoppingTime_lt hlt0
          have hτeq : policyStoppingTime N πStar ω₀ = k := hτk
          rwa [hτeq] at h0
        have hle_cond : 1 / (N : ℝ) + stopPenalty x ≤
            1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
              ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y := by
          by_contra hnc
          have hXeq : X k ω₀ = x := hω₀_x
          have hπ_val : πStar k ω₀ = 1 := by
            change generalBellmanPolicy N candidates ρ stopPenalty termPenalty X k ω₀ = 1
            rw [generalBellmanPolicy_def, hXeq]
            exact ite_eq_right hnc
          exact one_ne_zero (hπ_val.symm.trans hπ0)
        rw [generalBellmanValue_of_lt _ _ _ _ _ hk_lt, min_eq_right hle_cond]
      · have hemp : Astop ∩ {ω | X k ω = x} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hemp]
    · rw [setIntegral_eq_sum_state hM hk hc_int Await,
        setIntegral_comp_state hM hk
          (generalBellmanValue N candidates ρ stopPenalty termPenalty k) Await]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      let Bx : Set Ω := Await ∩ {ω | X k ω = x}
      have hBx_Fk : MeasurableSet[ℱ k] Bx := hAwait_F.inter ((hM.1 k hk).2 x hx)
      have hBx_ge : ∀ ω ∈ Bx, k + 1 ≤ τStar ω := fun ω hω ↦ by
        have hnot : ¬ (τStar ω ≤ k) :=
          fun hle ↦ hω.1.2 (Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr hle))
        omega
      have hwait_congr : Set.EqOn (costToGo N stopPenalty termPenalty X τStar k)
          (fun ω ↦ 1 / (N : ℝ) + costToGo N stopPenalty termPenalty X τStar (k + 1) ω) Bx :=
        fun ω hω ↦ costToGo_eq_wait hk_lt stopPenalty termPenalty X (by have := hBx_ge ω hω; omega)
      have hc1_int : Integrable (costToGo N stopPenalty termPenalty X τStar (k + 1)) P :=
        integrable_costToGo hN stopPenalty termPenalty hM hτStar (k + 1)
      have hih := ih (k + 1) hk1_mem (by omega) Bx (ℱ.mono (Nat.le_succ k) _ hBx_Fk) hBx_ge
      have hnext := setIntegral_next_bellmanValue hk_nt stopPenalty termPenalty hM hAwait_F hx
      have hBx_calc : ∫ ω in Bx, costToGo N stopPenalty termPenalty X τStar k ω ∂P =
          (1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
            ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y) *
          P.real Bx := by
        calc
          ∫ ω in Bx, costToGo N stopPenalty termPenalty X τStar k ω ∂P
              = ∫ ω in Bx,
                  (1 / (N : ℝ) + costToGo N stopPenalty termPenalty X τStar (k + 1) ω) ∂P :=
                setIntegral_congr_fun (ℱ.le k _ hBx_Fk) hwait_congr
          _ = ∫ _ in Bx, (1 / (N : ℝ)) ∂P +
                ∫ ω in Bx, costToGo N stopPenalty termPenalty X τStar (k + 1) ω ∂P :=
                integral_add (integrable_const _).integrableOn hc1_int.integrableOn
          _ = (1 / (N : ℝ)) * P.real Bx +
                ∫ ω in Bx, generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1)
                  (X (k + 1) ω) ∂P := by
                rw [setIntegral_const, smul_eq_mul, mul_comm (P.real Bx), hih]
          _ = (1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
                ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y) *
              P.real Bx := by rw [hnext, add_mul]
      rw [hBx_calc]
      by_cases hne : Bx.Nonempty
      · rcases hne with ⟨ω₀, hω₀_wait, hω₀_x⟩
        have hlt_k : k < policyStoppingTime N πStar ω₀ := by
          have hnot : ¬ (τStar ω₀ ≤ k) :=
            fun hle ↦ hω₀_wait.2 (Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr hle))
          change k < τStar ω₀
          omega
        have hπne0 : πStar k ω₀ ≠ 0 := policy_ne_zero_of_lt_policyStoppingTime hk_nt hlt_k
        have hlt_cond :
            1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
              ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y <
            1 / (N : ℝ) + stopPenalty x := by
          apply lt_of_not_ge
          intro hle
          apply hπne0
          have hXeq : X k ω₀ = x := hω₀_x
          change generalBellmanPolicy N candidates ρ stopPenalty termPenalty X k ω₀ = 0
          rw [generalBellmanPolicy_def, hXeq]
          exact ite_eq_left hle
        rw [generalBellmanValue_of_lt _ _ _ _ _ hk_lt, min_eq_left hlt_cond.le]
      · have hemp : Bx = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        have hemp' : Await ∩ {ω | X k ω = x} = ∅ := hemp
        change (1 / (N : ℝ) + ∑ y ∈ candidates (k + 1),
            ρ k y x * generalBellmanValue N candidates ρ stopPenalty termPenalty (k + 1) y) *
            P.real (Await ∩ {ω | X k ω = x}) =
          generalBellmanValue N candidates ρ stopPenalty termPenalty k x *
            P.real (Await ∩ {ω | X k ω = x})
        rw [hemp', measureReal_empty, mul_zero, mul_zero]

/-- Bellman lower bound: for any filtered Markov chain and any horizon-bounded stopping time `τ`,
the expected period-1 Bellman value is at most the expected stopping cost of `τ`. -/
theorem integral_generalBellmanValue_le_generalStoppingCost {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) :
    ∫ ω, generalBellmanValue N candidates ρ stopPenalty termPenalty 1 (X 1 ω) ∂P ≤
      ∫ ω, generalStoppingCost N stopPenalty termPenalty X τ ω ∂P := by
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  have hle := setIntegral_generalBellmanValue_le_costToGo hN stopPenalty termPenalty hM hτ
    (N - 1) 1 h1 rfl Set.univ MeasurableSet.univ fun ω _ ↦ (mem_timePeriods_iff.mp (hτ.2 ω)).1
  have heq : costToGo N stopPenalty termPenalty X τ 1 =
      generalStoppingCost N stopPenalty termPenalty X τ :=
    funext fun ω ↦ costToGo_one_eq_generalStoppingCost hN stopPenalty termPenalty X (hτ.2 ω)
  simpa [setIntegral_univ, heq] using hle

/-- Exact attainment: the greedy Bellman stopping time attains expected stopping cost equal to
$\mathbb{E}[\mathcal{V}_1(X_1)]$. -/
theorem integral_generalStoppingCost_generalBellmanStoppingTime_eq {Ω S : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    ∫ ω, generalStoppingCost N stopPenalty termPenalty X
        (generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X) ω ∂P =
      ∫ ω, generalBellmanValue N candidates ρ stopPenalty termPenalty 1 (X 1 ω) ∂P := by
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  have hτ := isHorizonStoppingTime_generalBellmanStoppingTime hN stopPenalty termPenalty hM
  have heq_set := setIntegral_costToGo_generalBellmanStoppingTime_eq hN stopPenalty termPenalty hM
    (N - 1) 1 h1 rfl Set.univ MeasurableSet.univ fun ω _ ↦ (mem_timePeriods_iff.mp (hτ.2 ω)).1
  have heq : costToGo N stopPenalty termPenalty X
      (generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X) 1 =
      generalStoppingCost N stopPenalty termPenalty X
        (generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X) :=
    funext fun ω ↦ costToGo_one_eq_generalStoppingCost hN stopPenalty termPenalty X (hτ.2 ω)
  simpa [setIntegral_univ, heq] using heq_set

/-- General filtered-Markov Bellman optimality theorem: $\mathbb{E}[\mathcal{V}_1(X_1)]$ is the
least expected stopping cost over all horizon-bounded stopping times. -/
theorem isLeast_expected_generalStoppingCost {Ω S : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset S} {ρ : ℕ → S → S → ℝ}
    (stopPenalty termPenalty : S → ℝ) {X : ℕ → Ω → S}
    (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsLeast
      {v : ℝ | ∃ τ : Ω → ℕ, IsHorizonStoppingTime ℱ N τ ∧
        v = ∫ ω, generalStoppingCost N stopPenalty termPenalty X τ ω ∂P}
      (∫ ω, generalBellmanValue N candidates ρ stopPenalty termPenalty 1 (X 1 ω) ∂P) := by
  refine ⟨⟨generalBellmanStoppingTime N candidates ρ stopPenalty termPenalty X,
    isHorizonStoppingTime_generalBellmanStoppingTime hN stopPenalty termPenalty hM,
    (integral_generalStoppingCost_generalBellmanStoppingTime_eq hN stopPenalty termPenalty
      hM).symm⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact integral_generalBellmanValue_le_generalStoppingCost hN stopPenalty termPenalty hM hτ

/-- CLPTAC-Om Bellman lower bound for horizon-bounded stopping times. -/
theorem integral_clptacValueFn_le_clptacStoppingCost {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {τ : Ω → ℕ} (hτ : IsHorizonStoppingTime ℱ N τ) :
    ∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω) ∂P ≤
      ∫ ω, clptacStoppingCost N containerDim boxDim μ X τ ω ∂P :=
  integral_generalBellmanValue_le_generalStoppingCost hN _ _ hM hτ

/-- Exact attainment of $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ by `clptacBellmanStoppingTime`
for the CLPTAC-Om stopping cost. -/
theorem integral_clptacStoppingCost_bellman_eq {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    ∫ ω, clptacStoppingCost N containerDim boxDim μ X
        (clptacBellmanStoppingTime N candidates ρ containerDim boxDim μ X) ω ∂P =
      ∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω) ∂P :=
  integral_generalStoppingCost_generalBellmanStoppingTime_eq hN _ _ hM

/-- Optimality of $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ over all horizon-bounded stopping
times for CLPTAC-Om, independent of the specific arrival probability model. -/
theorem isLeast_expected_clptacStoppingCost {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsLeast
      {v : ℝ | ∃ τ : Ω → ℕ, IsHorizonStoppingTime ℱ N τ ∧
        v = ∫ ω, clptacStoppingCost N containerDim boxDim μ X τ ω ∂P}
      (∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω) ∂P) :=
  isLeast_expected_generalStoppingCost hN _ _ hM

/-- CLPTAC-Om Bellman lower bound for adapted policies under the absorbed-MDP objective. -/
theorem integral_clptacValueFn_le_totalMdpCost {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    {π : ℕ → Ω → Fin 2} (hπ : IsAdaptedPolicy ℱ N π) :
    ∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω) ∂P ≤
      ∫ ω, totalMdpCost N containerDim boxDim μ X π ω ∂P := by
  have heq : totalMdpCost N containerDim boxDim μ X π =
      clptacStoppingCost N containerDim boxDim μ X (policyStoppingTime N π) :=
    funext fun ω ↦ totalMdpCost_eq_clptacStoppingCost hN containerDim boxDim μ X π ω
  rw [heq]
  exact integral_clptacValueFn_le_clptacStoppingCost hN containerDim boxDim μ hM
    (isHorizonStoppingTime_policyStoppingTime hN hπ)

/-- Exact attainment of $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ by `clptacBellmanPolicy` under
the absorbed-MDP objective. -/
theorem integral_totalMdpCost_bellman_eq {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    ∫ ω, totalMdpCost N containerDim boxDim μ X
        (clptacBellmanPolicy N candidates ρ containerDim boxDim μ X) ω ∂P =
      ∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω) ∂P := by
  have heq : totalMdpCost N containerDim boxDim μ X
      (clptacBellmanPolicy N candidates ρ containerDim boxDim μ X) =
      clptacStoppingCost N containerDim boxDim μ X
        (clptacBellmanStoppingTime N candidates ρ containerDim boxDim μ X) :=
    funext fun ω ↦ totalMdpCost_eq_clptacStoppingCost hN containerDim boxDim μ X _ ω
  rw [heq]
  exact integral_clptacStoppingCost_bellman_eq hN containerDim boxDim μ hM

/-- Model-independent Bellman optimality theorem for the absorbed-MDP objective:
$\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ is the least expected total cost over all adapted
loading-or-waiting policies. -/
theorem isLeast_expected_totalMdpCost {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X) :
    IsLeast
      {v : ℝ | ∃ π : ℕ → Ω → Fin 2, IsAdaptedPolicy ℱ N π ∧
        v = ∫ ω, totalMdpCost N containerDim boxDim μ X π ω ∂P}
      (∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ 1 (X 1 ω) ∂P) := by
  refine ⟨⟨clptacBellmanPolicy N candidates ρ containerDim boxDim μ X,
    isAdaptedPolicy_clptacBellmanPolicy containerDim boxDim μ hM,
    (integral_totalMdpCost_bellman_eq hN containerDim boxDim μ hM).symm⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact integral_clptacValueFn_le_totalMdpCost hN containerDim boxDim μ hM hπ

end BellmanOptimality

/-! ### Section 4: Monotonicity in Penalties and Empty-Volume Parameter -/

section Monotonicity

/-- Monotonicity of `generalBellmanValue` with respect to stopping and terminal penalties under a
nonnegative transition kernel `ρ`. -/
theorem generalBellmanValue_mono {S : Type*} {N : ℕ} {candidates : ℕ → Finset S}
    {ρ : ℕ → S → S → ℝ} {stopPenalty₁ stopPenalty₂ termPenalty₁ termPenalty₂ : S → ℝ}
    (hstop : ∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, stopPenalty₁ x ≤ stopPenalty₂ x)
    (hterm : ∀ x ∈ candidates N, termPenalty₁ x ≤ termPenalty₂ x)
    (hρ : ∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, ∀ y ∈ candidates (t + 1), 0 ≤ ρ t y x)
    {t : ℕ} (ht : t ∈ timePeriods N) {x : S} (hx : x ∈ candidates t) :
    generalBellmanValue N candidates ρ stopPenalty₁ termPenalty₁ t x ≤
      generalBellmanValue N candidates ρ stopPenalty₂ termPenalty₂ t x := by
  suffices hmain : ∀ d k, k ∈ timePeriods N → N - k = d → ∀ y ∈ candidates k,
      generalBellmanValue N candidates ρ stopPenalty₁ termPenalty₁ k y ≤
        generalBellmanValue N candidates ρ stopPenalty₂ termPenalty₂ k y from
    hmain (N - t) t ht rfl x hx
  intro d
  induction d with
  | zero =>
    intro k hk hdiff y hy
    have hkN : k = N := by have := (mem_timePeriods_iff.mp hk).2; omega
    rw [hkN, generalBellmanValue_terminal, generalBellmanValue_terminal]
    exact add_le_add_right (hterm y (hkN ▸ hy)) (1 / (N : ℝ))
  | succ d ih =>
    intro k hk hdiff y hy
    have hk_lt : k < N := by omega
    have hk_nt : k ∈ nonTerminalPeriods N :=
      mem_nonTerminalPeriods_iff.mpr ⟨(mem_timePeriods_iff.mp hk).1, hk_lt⟩
    have hk1_mem : k + 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨by omega, hk_lt⟩
    rw [generalBellmanValue_of_lt _ _ _ _ _ hk_lt, generalBellmanValue_of_lt _ _ _ _ _ hk_lt]
    refine min_le_min ?_ (add_le_add_right (hstop k hk_nt y hy) (1 / (N : ℝ)))
    refine add_le_add_right (Finset.sum_le_sum fun z hz ↦ ?_) (1 / (N : ℝ))
    exact mul_le_mul_of_nonneg_left (ih (k + 1) hk1_mem (by omega) z hz) (hρ k hk_nt y hy z hz)

/-- Monotonicity of the CLPTAC-Om Bellman value function with respect to the empty-volume cost
parameter $\mu$: increasing $\mu$ from $\mu_1$ to $\mu_2$ cannot decrease $\mathcal{V}_t(X)$ for
any period $t \in \mathcal{T}$ and candidate box set $X$. -/
theorem clptacValueFn_mono_mu {ι : Type*} {N : ℕ} {candidates : ℕ → Finset (Finset ι)}
    {ρ : ℕ → Finset ι → Finset ι → ℝ} {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {μ₁ μ₂ : ℝ} (hL : ∀ k, 0 < containerDim k)
    (hbox : ∀ t ∈ timePeriods N, ∀ X ∈ candidates t, ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k)
    (hρ : ∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, ∀ y ∈ candidates (t + 1), 0 ≤ ρ t y x)
    (hμ : μ₁ ≤ μ₂) {t : ℕ} (ht : t ∈ timePeriods N) {X : Finset ι} (hX : X ∈ candidates t) :
    clptacValueFn N candidates ρ containerDim boxDim μ₁ t X ≤
      clptacValueFn N candidates ρ containerDim boxDim μ₂ t X := by
  refine generalBellmanValue_mono (fun s hs Y hY ↦ ?_) (fun _ _ ↦ le_rfl) hρ ht hX
  have hs_mem : s ∈ timePeriods N := nonTerminalPeriods_subset_timePeriods N hs
  exact mul_le_mul_of_nonneg_right hμ (emptyVolumeFraction_nonneg hL (hbox s hs_mem Y hY))

/-- Monotonicity of the optimal expected CLPTAC-Om cost $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$
with respect to the empty-volume penalty parameter $\mu$. -/
theorem integral_clptacValueFn_mono_mu {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {N : ℕ} (hN : 1 ≤ N)
    {candidates : ℕ → Finset (Finset ι)} {ρ : ℕ → Finset ι → Finset ι → ℝ}
    {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ} {μ₁ μ₂ : ℝ}
    {X : ℕ → Ω → Finset ι} (hM : IsFilteredMarkovChain P ℱ N candidates ρ X)
    (hL : ∀ k, 0 < containerDim k)
    (hbox : ∀ t ∈ timePeriods N, ∀ s ∈ candidates t, ∀ i ∈ s, ∀ k, 0 ≤ boxDim i k)
    (hρ : ∀ t ∈ nonTerminalPeriods N, ∀ x ∈ candidates t, ∀ y ∈ candidates (t + 1), 0 ≤ ρ t y x)
    (hμ : μ₁ ≤ μ₂) :
    ∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ₁ 1 (X 1 ω) ∂P ≤
      ∫ ω, clptacValueFn N candidates ρ containerDim boxDim μ₂ 1 (X 1 ω) ∂P := by
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  exact integral_mono
    (integrable_clptacValueFn_one hN containerDim boxDim μ₁ hM)
    (integrable_clptacValueFn_one hN containerDim boxDim μ₂ hM)
    fun ω ↦ clptacValueFn_mono_mu hL hbox hρ hμ h1 ((hM.1 1 h1).1 ω)

end Monotonicity

end Papers.arxiv_1907_06701
