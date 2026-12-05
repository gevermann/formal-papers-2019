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

public import Papers.arxiv_1907_06701.BellmanStopping
public import Papers.arxiv_1907_06701.BoxArrivalKernel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Stochastic Dynamic Programming for CLPTAC-Om

Synthesis of three-dimensional orthogonal container packing (`ContainerLoading`), independent
shipment arrivals (`ArrivalProcess`), pushed-forward box transition kernels (`BoxArrivalKernel`),
and backward Bellman optimality (`BellmanStopping`) on `(ShipmentSampleSpace N, shipmentMeasure)`,
together with the deterministic $\alpha = 1$ reduction, the three-period transition diagram, and
a concrete three-dimensional two-unit container benchmark (`arXiv:1907.06701v1`).

## Main declarations

* `Papers.arxiv_1907_06701.isFilteredMarkovChain_arrivedShipments` and
  `Papers.arxiv_1907_06701.isFilteredMarkovChain_arrivedBoxes`: verification that both the
  shipment-index process and the physical arrived-box process form finite-candidate filtered
  Markov chains on `(ShipmentSampleSpace N, shipmentMeasure N α hα)`.
* `Papers.arxiv_1907_06701.clptacBoxValueFn`,
  `Papers.arxiv_1907_06701.clptacShipmentValueFn`,
  `Papers.arxiv_1907_06701.clptacBoxValueFn_step_powerset`, and
  `Papers.arxiv_1907_06701.clptacBoxValueFn_boxesOfShipments`: CLPTAC-Om Bellman value functions
  on box states and shipment subsets, powerset form of the stochastic Bellman recursion, and exact
  equivalence under pairwise disjoint nonempty shipments.
* `Papers.arxiv_1907_06701.isLeast_expected_clptacStoppingCost_arrivedBoxes`,
  `Papers.arxiv_1907_06701.isLeast_expected_totalMdpCost_arrivedBoxes`,
  `Papers.arxiv_1907_06701.integral_clptacBoxValueFn_one_eq`, and
  `Papers.arxiv_1907_06701.integral_clptacBoxValueFn_mono_mu`: end-to-end optimality of
  $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$, closed-form initial expectation, and monotonicity in
  the empty-volume penalty $\mu$.
* `Papers.arxiv_1907_06701.deterministicCumulativeCost`,
  `Papers.arxiv_1907_06701.clptacBoxValueFn_deterministic_step`,
  `Papers.arxiv_1907_06701.integral_clptacBoxValueFn_deterministic_isLeast`, and
  `Papers.arxiv_1907_06701.figureOneBoxTransitions`: deterministic $\alpha = 1$ reduction to the
  static minimum over deterministic stopping periods and box-level Figure 1 transitions.
* `Papers.arxiv_1907_06701.benchmarkShipment`,
  `Papers.arxiv_1907_06701.areDisjointNonemptyShipments_benchmarkShipment`,
  `Papers.arxiv_1907_06701.clptacBoxValueFn_benchmark_one_singleton`,
  `Papers.arxiv_1907_06701.integral_clptacBoxValueFn_benchmark_one`,
  `Papers.arxiv_1907_06701.clptacBellmanPolicy_benchmark_load_of_le`, and
  `Papers.arxiv_1907_06701.clptacBellmanPolicy_benchmark_wait_of_gt`: concrete
  $2 \times 1 \times 1$ container benchmark with three unit cubes exhibiting closed-form Bellman
  values and optimal load-versus-wait regime switching.

## Source correspondence

Formalizes `ms.tex` (`arXiv:1907.06701v1`):
* Section  and Section  (lines 93--158):
  - End-to-end stochastic dynamic programming optimality on the physical box state process:
    `isFilteredMarkovChain_arrivedBoxes`, `clptacBoxValueFn`, `clptacBoxValueFn_step_powerset`,
    `clptacBoxValueFn_boxesOfShipments`, `isLeast_expected_clptacStoppingCost_arrivedBoxes`,
    `isLeast_expected_totalMdpCost_arrivedBoxes`.
  - Deterministic specialization $\alpha_{it} = 1$ (lines 95, 147--148):
    `deterministicCumulativeCost`, `clptacBoxValueFn_deterministic_step`,
    `integral_clptacBoxValueFn_deterministic_isLeast`.
  - Figure  box-state transitions (lines 150--158):
    `figureOneBoxTransitions`.

## Formalization Notes

None in this module (the time-varying arrival normalization in Equation
 and the empty-set state separation in Equations
-- are documented in `ArrivalProcess` and
`StoppingEquivalence`, respectively).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_1907_06701

/-! ### Section 1: Filtered Markov Chain Instantiation and Bellman Equivalence -/

section StochasticSynthesis

/-- On `(ShipmentSampleSpace N, shipmentMeasure N α hα)`, the cumulative arrived-shipment process
`arrivedShipments N` is a finite-candidate filtered Markov chain with respect to
`shipmentFiltration N` and transition kernel `shipmentTransitionProb α`. -/
theorem isFilteredMarkovChain_arrivedShipments {N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) :
    IsFilteredMarkovChain (shipmentMeasure N α hα) (shipmentFiltration N) N
      (fun t ↦ (Finset.Icc 1 t).powerset) (shipmentTransitionProb α) (arrivedShipments N) := by
  refine ⟨fun t ht ↦ ⟨fun ω ↦ Finset.mem_powerset.mpr
      (arrivedShipments_subset_Icc_of_mem_timePeriods ht ω), fun J _ ↦ ?_⟩, ?_⟩
  · have hpre : {ω : ShipmentSampleSpace N | arrivedShipments N t ω = J} =
        arrivedShipments N t ⁻¹' ({J} : Set (Finset ℕ)) := rfl
    rw [hpre]
    exact measurable_arrivedShipments N t (Set.to_countable _).measurableSet
  · intro t ht J hJ J' hJ' E hE
    exact shipmentMeasure_real_inter_arrivedShipments_succ ht hα hJ hJ' hE

/-- Under pairwise disjoint nonempty shipments across $\mathcal{T} = \{1, \ldots, N\}$, the
cumulative arrived-box process `arrivedBoxes N shipment` is a finite-candidate filtered Markov
chain on `(ShipmentSampleSpace N, shipmentMeasure N α hα)` with candidate state sets
`candidateBoxStates shipment` and transition kernel `boxTransitionProb shipment α`. -/
theorem isFilteredMarkovChain_arrivedBoxes {ι : Type*} {N : ℕ}
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) :
    IsFilteredMarkovChain (shipmentMeasure N α hα) (shipmentFiltration N) N
      (candidateBoxStates shipment) (boxTransitionProb shipment α) (arrivedBoxes N shipment) := by
  refine ⟨fun t ht ↦ ⟨fun ω ↦ arrivedBoxes_mem_candidateBoxStates ht shipment ω,
      fun X _ ↦ measurableSet_arrivedBoxes_eq N shipment t X⟩, ?_⟩
  intro t ht X hX Y hY E hE
  exact shipmentMeasure_real_inter_arrivedBoxes_succ hship ht hα hX hY hE

/-- CLPTAC-Om backward Bellman value function $\mathcal{V}_t(X)$ on physical available-box states
$X : \mathrm{Finset}\,\iota$ driven by the pushed-forward arrival kernel `boxTransitionProb`. -/
noncomputable def clptacBoxValueFn {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (t : ℕ) (X : Finset ι) : ℝ :=
  clptacValueFn N (candidateBoxStates shipment) (boxTransitionProb shipment α)
    containerDim boxDim μ t X

theorem clptacBoxValueFn_def {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (t : ℕ) (X : Finset ι) :
    clptacBoxValueFn N shipment α containerDim boxDim μ t X =
      clptacValueFn N (candidateBoxStates shipment) (boxTransitionProb shipment α)
        containerDim boxDim μ t X :=
  rfl

@[simp]
theorem clptacBoxValueFn_terminal {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (X : Finset ι) :
    clptacBoxValueFn N shipment α containerDim boxDim μ N X =
      1 / (N : ℝ) + cuboidVolume containerDim *
        (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ) :=
  clptacValueFn_terminal N (candidateBoxStates shipment) (boxTransitionProb shipment α)
    containerDim boxDim μ X

/-- One-step backward Bellman recursion for `clptacBoxValueFn` at any non-terminal period
$t \in \mathcal{T}^*$. -/
theorem clptacBoxValueFn_step {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) {t : ℕ} (ht : t ∈ nonTerminalPeriods N) (X : Finset ι) :
    clptacBoxValueFn N shipment α containerDim boxDim μ t X =
      min
        (1 / (N : ℝ) + ∑ Y ∈ candidateBoxStates shipment (t + 1),
          boxTransitionProb shipment α t Y X *
            clptacBoxValueFn N shipment α containerDim boxDim μ (t + 1) Y)
        (1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim X) :=
  clptacValueFn_step N (candidateBoxStates shipment) (boxTransitionProb shipment α)
    containerDim boxDim μ ht X

/-- Powerset form of the backward Bellman recursion `clptacBoxValueFn_step`, summing over all
subsets of the cumulative scheduled boxes $\overline{\mathcal{B}}_{t+1}$. -/
theorem clptacBoxValueFn_step_powerset {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) {t : ℕ} (ht : t ∈ nonTerminalPeriods N) (X : Finset ι) :
    clptacBoxValueFn N shipment α containerDim boxDim μ t X =
      min
        (1 / (N : ℝ) +
          ∑ Y ∈ (let _ := Classical.decEq ι; (cumulativeScheduledBoxes shipment (t + 1)).powerset),
            boxTransitionProb shipment α t Y X *
              clptacBoxValueFn N shipment α containerDim boxDim μ (t + 1) Y)
        (1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim X) := by
  rw [clptacBoxValueFn_step N shipment α containerDim boxDim μ ht X,
    sum_boxTransitionProb_mul_eq_powerset]

/-- Equivalent CLPTAC-Om backward Bellman value function formulated directly on shipment index
subsets $J \subseteq \{1, \ldots, t\}$. -/
noncomputable def clptacShipmentValueFn {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (t : ℕ) (J : Finset ℕ) : ℝ :=
  generalBellmanValue N (fun s ↦ (Finset.Icc 1 s).powerset) (shipmentTransitionProb α)
    (fun K ↦ μ * emptyVolumeFraction containerDim boxDim (boxesOfShipments shipment K))
    (fun K ↦ cuboidVolume containerDim *
      (⌈unloadedVolume containerDim boxDim (boxesOfShipments shipment K) /
        cuboidVolume containerDim⌉ : ℝ))
    t J

theorem clptacShipmentValueFn_def {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (α : ℕ → ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (μ : ℝ) (t : ℕ) (J : Finset ℕ) :
    clptacShipmentValueFn N shipment α containerDim boxDim μ t J =
      generalBellmanValue N (fun s ↦ (Finset.Icc 1 s).powerset) (shipmentTransitionProb α)
        (fun K ↦ μ * emptyVolumeFraction containerDim boxDim (boxesOfShipments shipment K))
        (fun K ↦ cuboidVolume containerDim *
          (⌈unloadedVolume containerDim boxDim (boxesOfShipments shipment K) /
            cuboidVolume containerDim⌉ : ℝ))
        t J :=
  rfl

/-- Under pairwise disjoint nonempty shipments, evaluating the box-state Bellman value function on
$\bigcup_{s \in J} \mathcal{B}_s$ coincides identically with the shipment-subset Bellman value
function at $J$ for every period $t \in \mathcal{T}$ and $J \subseteq \{1, \ldots, t\}$. -/
theorem clptacBoxValueFn_boxesOfShipments {ι : Type*} {N : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) (α : ℕ → ℝ)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {t : ℕ} (ht : t ∈ timePeriods N) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 t) :
    clptacBoxValueFn N shipment α containerDim boxDim μ t (boxesOfShipments shipment J) =
      clptacShipmentValueFn N shipment α containerDim boxDim μ t J := by
  suffices hmain : ∀ d k, k ∈ timePeriods N → N - k = d → ∀ K ⊆ Finset.Icc 1 k,
      clptacBoxValueFn N shipment α containerDim boxDim μ k (boxesOfShipments shipment K) =
        clptacShipmentValueFn N shipment α containerDim boxDim μ k K from
    hmain (N - t) t ht rfl J hJ
  intro d
  induction d with
  | zero =>
    intro k hk hdiff K _
    have hkN : k = N := by have := (mem_timePeriods_iff.mp hk).2; omega
    subst hkN
    rw [clptacBoxValueFn_terminal, clptacShipmentValueFn_def, generalBellmanValue_terminal]
  | succ d ih =>
    intro k hk hdiff K hK
    have hk_lt : k < N := by omega
    have hk_nt : k ∈ nonTerminalPeriods N :=
      mem_nonTerminalPeriods_iff.mpr ⟨(mem_timePeriods_iff.mp hk).1, hk_lt⟩
    have hk1_mem : k + 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨by omega, hk_lt⟩
    rw [clptacBoxValueFn_step N shipment α containerDim boxDim μ hk_nt,
      clptacShipmentValueFn_def, generalBellmanValue_of_lt _ _ _ _ _ hk_lt,
      sum_boxTransitionProb_mul_boxesOfShipments hship hk_nt α hK]
    congr 2
    refine Finset.sum_congr rfl fun K' hK' ↦ ?_
    rw [ih (k + 1) hk1_mem (by omega) K' (Finset.mem_powerset.mp hK'), clptacShipmentValueFn_def]

/-- End-to-end optimal stopping theorem for CLPTAC-Om on the canonical shipment probability space:
under pairwise disjoint nonempty shipments, $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ is the
exact minimum expected stopping cost over all horizon-bounded stopping times. -/
theorem isLeast_expected_clptacStoppingCost_arrivedBoxes {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) :
    IsLeast
      {v : ℝ | ∃ τ : ShipmentSampleSpace N → ℕ,
        IsHorizonStoppingTime (shipmentFiltration N) N τ ∧
        v = ∫ ω, clptacStoppingCost N containerDim boxDim μ (arrivedBoxes N shipment) τ ω
          ∂shipmentMeasure N α hα}
      (∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα) :=
  isLeast_expected_clptacStoppingCost hN containerDim boxDim μ
    (isFilteredMarkovChain_arrivedBoxes hship hα)

/-- End-to-end absorbed-MDP policy optimality theorem for CLPTAC-Om on the canonical shipment
probability space: $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ is the exact minimum expected total
cost over all adapted loading-or-waiting policies. -/
theorem isLeast_expected_totalMdpCost_arrivedBoxes {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) :
    IsLeast
      {v : ℝ | ∃ π : ℕ → ShipmentSampleSpace N → Fin 2,
        IsAdaptedPolicy (shipmentFiltration N) N π ∧
        v = ∫ ω, totalMdpCost N containerDim boxDim μ (arrivedBoxes N shipment) π ω
          ∂shipmentMeasure N α hα}
      (∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα) :=
  isLeast_expected_totalMdpCost hN containerDim boxDim μ
    (isFilteredMarkovChain_arrivedBoxes hship hα)

/-- Closed-form initial expectation $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)] =
\alpha_1 \mathcal{V}_1(\mathcal{B}_1) + (1 - \alpha_1) \mathcal{V}_1(\emptyset)$ for any
horizon $N \ge 1$ under pairwise disjoint nonempty shipments. -/
theorem integral_clptacBoxValueFn_one_eq {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) :
    ∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα =
      α 1 * clptacBoxValueFn N shipment α containerDim boxDim μ 1 (shipment 1) +
        (1 - α 1) * clptacBoxValueFn N shipment α containerDim boxDim μ 1 ∅ := by
  classical
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  have hne1 : shipment 1 ≠ ∅ := (hship.2 1 h1).ne_empty
  have hdecomp :
      (fun ω : ShipmentSampleSpace N ↦
        clptacBoxValueFn N shipment α containerDim boxDim μ 1 (arrivedBoxes N shipment 1 ω)) =
      fun ω ↦
        Set.indicator {ω' | arrivedBoxes N shipment 1 ω' = shipment 1}
          (fun _ ↦ clptacBoxValueFn N shipment α containerDim boxDim μ 1 (shipment 1)) ω +
        Set.indicator {ω' | arrivedBoxes N shipment 1 ω' = ∅}
          (fun _ ↦ clptacBoxValueFn N shipment α containerDim boxDim μ 1 ∅) ω := by
    ext ω
    have hsub : arrivedShipments N 1 ω ⊆ {1} := by
      have h1eq : Finset.Icc 1 1 = ({1} : Finset ℕ) := Finset.Icc_self 1
      exact h1eq ▸ arrivedShipments_subset_Icc_of_mem_timePeriods h1 ω
    rcases Finset.subset_singleton_iff.mp hsub with h0 | h1'
    · have harr0 : arrivedBoxes N shipment 1 ω = ∅ := by
        rw [arrivedBoxes_def, h0, boxesOfShipments_empty]
      simp [harr0, hne1.symm]
    · have harr1 : arrivedBoxes N shipment 1 ω = shipment 1 := by
        rw [arrivedBoxes_def, h1', boxesOfShipments_singleton]
      simp [harr1, hne1]
  have hmeas1 : MeasurableSet
      {ω : ShipmentSampleSpace N | arrivedBoxes N shipment 1 ω = shipment 1} :=
    (shipmentFiltration N).le 1 _ (measurableSet_arrivedBoxes_eq N shipment 1 (shipment 1))
  have hmeas0 : MeasurableSet
      {ω : ShipmentSampleSpace N | arrivedBoxes N shipment 1 ω = ∅} :=
    (shipmentFiltration N).le 1 _ (measurableSet_arrivedBoxes_eq N shipment 1 ∅)
  rw [hdecomp, integral_add
      ((integrable_const _).indicator hmeas1) ((integrable_const _).indicator hmeas0),
    integral_indicator hmeas1, integral_indicator hmeas0,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    shipmentMeasure_real_arrivedBoxes_one hN hship hα (shipment 1),
    shipmentMeasure_real_arrivedBoxes_one hN hship hα ∅]
  simp only [hne1.symm, ↓reduceIte]

/-- Monotonicity of the optimal expected CLPTAC-Om cost $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$
on `shipmentMeasure N α hα` with respect to the empty-volume penalty parameter $\mu$. -/
theorem integral_clptacBoxValueFn_mono_mu {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ} {μ₁ μ₂ : ℝ}
    (hL : ∀ k, 0 < containerDim k)
    (hbox : ∀ s ∈ timePeriods N, ∀ i ∈ shipment s, ∀ k, 0 ≤ boxDim i k)
    (hμ : μ₁ ≤ μ₂) :
    ∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ₁ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα ≤
      ∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ₂ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα := by
  refine integral_clptacValueFn_mono_mu hN
    (isFilteredMarkovChain_arrivedBoxes hship hα) hL ?_ ?_ hμ
  · intro t ht X hX i hi k
    rcases mem_candidateBoxStates_iff.mp hX with ⟨J, hJ, rfl⟩
    rcases mem_boxesOfShipments_iff.mp hi with ⟨s, hsJ, his⟩
    have hsT : s ∈ timePeriods N :=
      (Finset.Icc_subset_Icc_right (mem_timePeriods_iff.mp ht).2) (hJ hsJ)
    exact hbox s hsT i his k
  · intro t ht _ _ Y _
    have ht1 : ∀ s ∈ Finset.Icc 1 (t + 1), α s ∈ Set.Icc 0 1 := fun s hs ↦ by
      have hb := Finset.mem_Icc.mp hs
      have htN := (mem_nonTerminalPeriods_iff.mp ht).2
      exact hα s (mem_timePeriods_iff.mpr ⟨hb.1, le_trans hb.2 htN⟩)
    exact boxTransitionProb_nonneg shipment ht1 Y _

end StochasticSynthesis

/-! ### Section 2: Deterministic Specialization ($\alpha_s = 1$) and Figure 1 Box Transitions -/

section DeterministicAndFigureOne

/-- Total deterministic cost incurred when loading at period $t \in \mathcal{T}^*$, or reaching
the terminal period $N$ without loading earlier, given cumulative scheduled boxes
$\overline{\mathcal{B}}_t$. -/
noncomputable def deterministicCumulativeCost {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (t : ℕ) : ℝ :=
  if t < N then
    (t : ℝ) / (N : ℝ) +
      μ * emptyVolumeFraction containerDim boxDim (cumulativeScheduledBoxes shipment t)
  else
    1 + cuboidVolume containerDim *
      (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
        cuboidVolume containerDim⌉ : ℝ)

theorem deterministicCumulativeCost_def {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) (t : ℕ) :
    deterministicCumulativeCost N shipment containerDim boxDim μ t =
      if t < N then
        (t : ℝ) / (N : ℝ) +
          μ * emptyVolumeFraction containerDim boxDim (cumulativeScheduledBoxes shipment t)
      else
        1 + cuboidVolume containerDim *
          (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
            cuboidVolume containerDim⌉ : ℝ) :=
  rfl

/-- In the deterministic regime $\alpha_s = 1$ for all $s \in \mathcal{T}$, the backward Bellman
step at $t \in \mathcal{T}^*$ on $\overline{\mathcal{B}}_t$ simplifies to the two-branch
deterministic recursion. -/
theorem clptacBoxValueFn_deterministic_step {ι : Type*} {N : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) {t : ℕ} (ht : t ∈ nonTerminalPeriods N)
    {α : ℕ → ℝ} (hα1 : ∀ s ∈ timePeriods N, α s = 1)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) :
    clptacBoxValueFn N shipment α containerDim boxDim μ t (cumulativeScheduledBoxes shipment t) =
      min
        (1 / (N : ℝ) + clptacBoxValueFn N shipment α containerDim boxDim μ (t + 1)
          (cumulativeScheduledBoxes shipment (t + 1)))
        (1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim
          (cumulativeScheduledBoxes shipment t)) := by
  rw [clptacBoxValueFn_step N shipment α containerDim boxDim μ ht]
  have hmem := cumulativeScheduledBoxes_mem_candidateBoxStates shipment (t + 1)
  have hsum :
      ∑ Y ∈ candidateBoxStates shipment (t + 1),
        boxTransitionProb shipment α t Y (cumulativeScheduledBoxes shipment t) *
          clptacBoxValueFn N shipment α containerDim boxDim μ (t + 1) Y =
      clptacBoxValueFn N shipment α containerDim boxDim μ (t + 1)
        (cumulativeScheduledBoxes shipment (t + 1)) := by
    rw [Finset.sum_eq_single (cumulativeScheduledBoxes shipment (t + 1))]
    · rw [boxTransitionProb_deterministic hship ht hα1 (cumulativeScheduledBoxes shipment (t + 1)),
        ite_eq_left rfl, one_mul]
    · intro Y _ hne
      rw [boxTransitionProb_deterministic hship ht hα1 Y, ite_eq_right hne, zero_mul]
    · intro hnot; exact absurd hmem hnot
  rw [hsum]

/-- In the deterministic regime $\alpha_s = 1$ for all $s \in \mathcal{T}$, at every period
$t \in \mathcal{T}$ the value $\mathcal{V}_t(\overline{\mathcal{B}}_t)$ equals the exact minimum
of the remaining deterministic stopping costs over periods $k \in \{t, \ldots, N\}$. -/
theorem clptacBoxValueFn_deterministic_isLeast_from {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα1 : ∀ s ∈ timePeriods N, α s = 1)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ)
    {t : ℕ} (ht : t ∈ timePeriods N) :
    IsLeast
      (((Finset.Icc t N).image (deterministicCumulativeCost N shipment containerDim boxDim μ) :
        Finset ℝ) : Set ℝ)
      (clptacBoxValueFn N shipment α containerDim boxDim μ t (cumulativeScheduledBoxes shipment t) +
        ((t - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  suffices hmain : ∀ d k, k ∈ timePeriods N → N - k = d →
      IsLeast
        (((Finset.Icc k N).image (deterministicCumulativeCost N shipment containerDim boxDim μ) :
          Finset ℝ) : Set ℝ)
        (clptacBoxValueFn N shipment α containerDim boxDim μ k
          (cumulativeScheduledBoxes shipment k) + ((k - 1 : ℕ) : ℝ) / (N : ℝ)) from
    hmain (N - t) t ht rfl
  intro d
  induction d with
  | zero =>
    intro k hk hdiff
    have hkN : k = N := by have := (mem_timePeriods_iff.mp hk).2; omega
    subst k
    have hIcc : Finset.Icc N N = {N} := Finset.Icc_self N
    rw [hIcc, Finset.image_singleton, Finset.coe_singleton,
      clptacBoxValueFn_terminal, deterministicCumulativeCost_def, ite_eq_right (lt_irrefl N)]
    have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by norm_cast; exact Nat.sub_add_cancel hN
    have heq :
        1 / (N : ℝ) + cuboidVolume containerDim *
            (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
              cuboidVolume containerDim⌉ : ℝ) +
            ((N - 1 : ℕ) : ℝ) / (N : ℝ) =
        1 + cuboidVolume containerDim *
            (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
              cuboidVolume containerDim⌉ : ℝ) := by
      calc
        1 / (N : ℝ) + cuboidVolume containerDim *
            (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
              cuboidVolume containerDim⌉ : ℝ) +
            ((N - 1 : ℕ) : ℝ) / (N : ℝ)
            = (((N - 1 : ℕ) : ℝ) + 1) / (N : ℝ) + cuboidVolume containerDim *
                (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
                  cuboidVolume containerDim⌉ : ℝ) := by rw [add_div]; ring
        _ = 1 + cuboidVolume containerDim *
              (⌈unloadedVolume containerDim boxDim (cumulativeScheduledBoxes shipment N) /
                cuboidVolume containerDim⌉ : ℝ) := by rw [hsub, div_self hNne]
    refine ⟨Set.mem_singleton_iff.mpr heq, fun z hz ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hz, heq]
  | succ d ih =>
    intro k hk hdiff
    rcases mem_timePeriods_iff.mp hk with ⟨hk1, _⟩
    have hk_lt : k < N := by omega
    have hk_nt : k ∈ nonTerminalPeriods N := mem_nonTerminalPeriods_iff.mpr ⟨hk1, hk_lt⟩
    have hk1_mem : k + 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨by omega, hk_lt⟩
    have hih := ih (k + 1) hk1_mem (by omega)
    have hIcc : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.image_insert, Finset.coe_insert,
      clptacBoxValueFn_deterministic_step hship hk_nt hα1 containerDim boxDim μ]
    have hshift :
        min
          (1 / (N : ℝ) + clptacBoxValueFn N shipment α containerDim boxDim μ (k + 1)
            (cumulativeScheduledBoxes shipment (k + 1)))
          (1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim
            (cumulativeScheduledBoxes shipment k)) +
          ((k - 1 : ℕ) : ℝ) / (N : ℝ) =
        min
          (clptacBoxValueFn N shipment α containerDim boxDim μ (k + 1)
            (cumulativeScheduledBoxes shipment (k + 1)) +
            (((k + 1) - 1 : ℕ) : ℝ) / (N : ℝ))
          (deterministicCumulativeCost N shipment containerDim boxDim μ k) := by
      rw [min_add, deterministicCumulativeCost_def, ite_eq_left hk_lt]
      have hsub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by norm_cast; exact Nat.sub_add_cancel hk1
      have hsub1 : (((k + 1) - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        norm_cast; omega
      congr 1
      · rw [hsub1, add_div]; ring
      · calc
          1 / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim
              (cumulativeScheduledBoxes shipment k) + ((k - 1 : ℕ) : ℝ) / (N : ℝ)
              = (((k - 1 : ℕ) : ℝ) + 1) / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim
                  (cumulativeScheduledBoxes shipment k) := by rw [add_div]; ring
          _ = (k : ℝ) / (N : ℝ) + μ * emptyVolumeFraction containerDim boxDim
                (cumulativeScheduledBoxes shipment k) := by rw [hsub]
    rw [hshift]
    refine ⟨?_, ?_⟩
    · rcases le_total
        (clptacBoxValueFn N shipment α containerDim boxDim μ (k + 1)
          (cumulativeScheduledBoxes shipment (k + 1)) +
          (((k + 1) - 1 : ℕ) : ℝ) / (N : ℝ))
        (deterministicCumulativeCost N shipment containerDim boxDim μ k) with hle | hge
      · rw [min_eq_left hle]; exact Set.mem_insert_of_mem _ hih.1
      · rw [min_eq_right hge]; exact Set.mem_insert _ _
    · rintro y (rfl | hy)
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hih.2 hy)

/-- Complete deterministic reduction ($\alpha_s = 1$ for all $s \in \mathcal{T}$): the expected
optimal Bellman value $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ equals
$\mathcal{V}_1(\overline{\mathcal{B}}_1)$, which is the exact minimum of the static deterministic
stopping objective over all $t \in \mathcal{T} = \{1, \ldots, N\}$. -/
theorem integral_clptacBoxValueFn_deterministic_isLeast {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (hα1 : ∀ s ∈ timePeriods N, α s = 1)
    (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (μ : ℝ) :
    IsLeast
      (((timePeriods N).image (deterministicCumulativeCost N shipment containerDim boxDim μ) :
        Finset ℝ) : Set ℝ)
      (∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα) := by
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  have hcum1 : cumulativeScheduledBoxes shipment 1 = shipment 1 := by
    rw [cumulativeScheduledBoxes_def, Finset.Icc_self, boxesOfShipments_singleton]
  have hint :
      ∫ ω, clptacBoxValueFn N shipment α containerDim boxDim μ 1
        (arrivedBoxes N shipment 1 ω) ∂shipmentMeasure N α hα =
      clptacBoxValueFn N shipment α containerDim boxDim μ 1
        (cumulativeScheduledBoxes shipment 1) := by
    rw [integral_clptacBoxValueFn_one_eq hN hship hα containerDim boxDim μ,
      hα1 1 h1, hcum1]
    ring
  rw [hint, timePeriods_def]
  have hbase := clptacBoxValueFn_deterministic_isLeast_from hN hship hα1 containerDim boxDim μ h1
  simpa using hbase

/-- Box-state realization of the three-period transition diagram (`fig:dynProgImpl`, $N = 3$)
for any constant interior reliability $\alpha_0 \in (0, 1)$ under pairwise disjoint nonempty
shipments: from state $\mathcal{B}_2$ (bit array $010$) at period $t = 2$, the realizable box
states in `candidateBoxStates shipment 3` with strictly positive transition probability are
precisely $\mathcal{B}_2$, $\mathcal{B}_1 \cup \mathcal{B}_2$, $\mathcal{B}_2 \cup \mathcal{B}_3$,
and $\mathcal{B}_1 \cup \mathcal{B}_2 \cup \mathcal{B}_3$. -/
theorem figureOneBoxTransitions {ι : Type*} [DecidableEq ι] {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments 3 shipment) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    ((candidateBoxStates shipment 3).filter fun Y ↦
        0 < boxTransitionProb shipment (fun _ ↦ α₀) 2 Y (shipment 2)) =
      ({shipment 2, shipment 1 ∪ shipment 2, shipment 2 ∪ shipment 3,
        shipment 1 ∪ shipment 2 ∪ shipment 3} : Finset (Finset ι)) := by
  have ht2 : 2 ∈ nonTerminalPeriods 3 := by decide
  have hsub2 : ({2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
  have hX2 : shipment 2 = boxesOfShipments shipment {2} := (boxesOfShipments_singleton _ 2).symm
  ext Y
  rw [Finset.mem_filter, mem_candidateBoxStates_iff]
  constructor
  · rintro ⟨⟨J', hJ', rfl⟩, hpos⟩
    rw [hX2, boxTransitionProb_boxesOfShipments hship ht2 (fun _ ↦ α₀) hsub2 hJ'] at hpos
    have hmem : J' ∈ (Finset.Icc 1 3).powerset.filter
        (fun K' ↦ 0 < shipmentTransitionProb (fun _ ↦ α₀) 2 K' {2}) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ', hpos⟩
    rw [figureOneBlueTransitions hα₀] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl
    · left; exact boxesOfShipments_singleton shipment 2
    · right; left
      have h12 : ({1, 2} : Finset ℕ) = {1} ∪ {2} := rfl
      rw [h12, boxesOfShipments_union, boxesOfShipments_singleton, boxesOfShipments_singleton]
    · right; right; left
      have h23 : ({2, 3} : Finset ℕ) = {2} ∪ {3} := rfl
      rw [h23, boxesOfShipments_union, boxesOfShipments_singleton, boxesOfShipments_singleton]
    · right; right; right
      have h123 : ({1, 2, 3} : Finset ℕ) = ({1} ∪ {2}) ∪ {3} := by decide
      rw [h123, boxesOfShipments_union, boxesOfShipments_union,
        boxesOfShipments_singleton, boxesOfShipments_singleton, boxesOfShipments_singleton]
  · intro hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl | rfl | rfl
    · refine ⟨⟨{2}, by decide, boxesOfShipments_singleton shipment 2⟩, ?_⟩
      rw [hX2, boxTransitionProb_boxesOfShipments hship ht2 (fun _ ↦ α₀) hsub2 (by decide)]
      have hmem : ({2} : Finset ℕ) ∈ (Finset.Icc 1 3).powerset.filter
          (fun K' ↦ 0 < shipmentTransitionProb (fun _ ↦ α₀) 2 K' {2}) := by
        rw [figureOneBlueTransitions hα₀]; simp
      exact (Finset.mem_filter.mp hmem).2
    · have h12 : shipment 1 ∪ shipment 2 = boxesOfShipments shipment {1, 2} := by
        have hu : ({1, 2} : Finset ℕ) = {1} ∪ {2} := rfl
        rw [hu, boxesOfShipments_union, boxesOfShipments_singleton, boxesOfShipments_singleton]
      refine ⟨⟨{1, 2}, by decide, h12.symm⟩, ?_⟩
      rw [hX2]
      have h12' : shipment 1 ∪ boxesOfShipments shipment {2} =
          boxesOfShipments shipment {1, 2} := by rwa [← hX2]
      rw [h12', boxTransitionProb_boxesOfShipments hship ht2 (fun _ ↦ α₀) hsub2 (by decide)]
      have hmem : ({1, 2} : Finset ℕ) ∈ (Finset.Icc 1 3).powerset.filter
          (fun K' ↦ 0 < shipmentTransitionProb (fun _ ↦ α₀) 2 K' {2}) := by
        rw [figureOneBlueTransitions hα₀]; simp
      exact (Finset.mem_filter.mp hmem).2
    · have h23 : shipment 2 ∪ shipment 3 = boxesOfShipments shipment {2, 3} := by
        have hu : ({2, 3} : Finset ℕ) = {2} ∪ {3} := rfl
        rw [hu, boxesOfShipments_union, boxesOfShipments_singleton, boxesOfShipments_singleton]
      refine ⟨⟨{2, 3}, by decide, h23.symm⟩, ?_⟩
      rw [hX2]
      have h23' : boxesOfShipments shipment {2} ∪ shipment 3 =
          boxesOfShipments shipment {2, 3} := by rwa [← hX2]
      rw [h23', boxTransitionProb_boxesOfShipments hship ht2 (fun _ ↦ α₀) hsub2 (by decide)]
      have hmem : ({2, 3} : Finset ℕ) ∈ (Finset.Icc 1 3).powerset.filter
          (fun K' ↦ 0 < shipmentTransitionProb (fun _ ↦ α₀) 2 K' {2}) := by
        rw [figureOneBlueTransitions hα₀]; simp
      exact (Finset.mem_filter.mp hmem).2
    · have h123 : shipment 1 ∪ shipment 2 ∪ shipment 3 = boxesOfShipments shipment {1, 2, 3} := by
        have hu : ({1, 2, 3} : Finset ℕ) = ({1} ∪ {2}) ∪ {3} := by decide
        rw [hu, boxesOfShipments_union, boxesOfShipments_union,
          boxesOfShipments_singleton, boxesOfShipments_singleton, boxesOfShipments_singleton]
      refine ⟨⟨{1, 2, 3}, by decide, h123.symm⟩, ?_⟩
      rw [hX2]
      have h123' : shipment 1 ∪ boxesOfShipments shipment {2} ∪ shipment 3 =
          boxesOfShipments shipment {1, 2, 3} := by rwa [← hX2]
      rw [h123', boxTransitionProb_boxesOfShipments hship ht2 (fun _ ↦ α₀) hsub2 (by decide)]
      have hmem : ({1, 2, 3} : Finset ℕ) ∈ (Finset.Icc 1 3).powerset.filter
          (fun K' ↦ 0 < shipmentTransitionProb (fun _ ↦ α₀) 2 K' {2}) := by
        rw [figureOneBlueTransitions hα₀]; simp
      exact (Finset.mem_filter.mp hmem).2

end DeterministicAndFigureOne

/-! ### Section 3: Non-Vacuity & Three-Dimensional $2 \times 1 \times 1$ Benchmark -/

section Benchmark

/-- Two-period shipment schedule on three unit cubes (`Fin 3`): shipment `1` contains cube `0`,
and shipment `2` contains cubes `1` and `2`. -/
def benchmarkShipment (s : ℕ) : Finset (Fin 3) :=
  if s = 1 then {0} else if s = 2 then {1, 2} else ∅

theorem benchmarkShipment_def (s : ℕ) :
    benchmarkShipment s = if s = 1 then {0} else if s = 2 then {1, 2} else ∅ :=
  rfl

@[simp]
theorem benchmarkShipment_one : benchmarkShipment 1 = ({0} : Finset (Fin 3)) := rfl

@[simp]
theorem benchmarkShipment_two : benchmarkShipment 2 = ({1, 2} : Finset (Fin 3)) := rfl

/-- The two shipments in `benchmarkShipment` are pairwise disjoint and nonempty across
$\mathcal{T} = \{1, 2\}$, jointly witnessing non-vacuity of all stochastic DP hypotheses. -/
theorem areDisjointNonemptyShipments_benchmarkShipment :
    AreDisjointNonemptyShipments 2 benchmarkShipment := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [Finset.mem_coe, timePeriods_def, Finset.mem_Icc] at hs₁ hs₂
    have hs₁_cases : s₁ = 1 ∨ s₁ = 2 := by omega
    have hs₂_cases : s₂ = 1 ∨ s₂ = 2 := by omega
    rcases hs₁_cases with rfl | rfl <;> rcases hs₂_cases with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · simp only [timePeriods_def, Finset.mem_Icc] at hs
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private lemma benchmark_boxesOfShipments_one_two :
    boxesOfShipments benchmarkShipment {1, 2} = (Finset.univ : Finset (Fin 3)) := by
  have hu : ({1, 2} : Finset ℕ) = {1} ∪ {2} := rfl
  rw [hu, boxesOfShipments_union, boxesOfShipments_singleton, boxesOfShipments_singleton,
    benchmarkShipment_one, benchmarkShipment_two]
  decide

private lemma benchmark_candidateBoxStates_two :
    candidateBoxStates benchmarkShipment 2 =
      ({∅, ({0} : Finset (Fin 3)), {1, 2}, Finset.univ} : Finset (Finset (Fin 3))) := by
  have hpow : (Finset.Icc 1 2).powerset =
      ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by decide
  ext X
  rw [mem_candidateBoxStates_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    have hmem : J ∈ (Finset.Icc 1 2).powerset := Finset.mem_powerset.mpr hJ
    rw [hpow] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · left; exact boxesOfShipments_empty benchmarkShipment
    · right; left; rw [boxesOfShipments_singleton, benchmarkShipment_one]
    · right; right; left; rw [boxesOfShipments_singleton, benchmarkShipment_two]
    · right; right; right; exact benchmark_boxesOfShipments_one_two
  · intro hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨∅, by decide, boxesOfShipments_empty benchmarkShipment⟩
    · exact ⟨{1}, by decide, by rw [boxesOfShipments_singleton, benchmarkShipment_one]⟩
    · exact ⟨{2}, by decide, by rw [boxesOfShipments_singleton, benchmarkShipment_two]⟩
    · exact ⟨{1, 2}, by decide, benchmark_boxesOfShipments_one_two⟩

private lemma benchmark_emptyVolumeFraction_empty :
    emptyVolumeFraction twoUnitContainerDim (unitCubeBoxDim (ι := Fin 3)) ∅ = 1 := by
  rw [emptyVolumeFraction_def, maxLoadedVolume_twoUnitContainerDim_of_card_le_two (by decide),
    cuboidVolume_twoUnitContainerDim]
  norm_num

private lemma benchmark_emptyVolumeFraction_singleton :
    emptyVolumeFraction twoUnitContainerDim (unitCubeBoxDim (ι := Fin 3)) {0} = 1 / 2 := by
  rw [emptyVolumeFraction_def, maxLoadedVolume_twoUnitContainerDim_of_card_le_two (by decide),
    cuboidVolume_twoUnitContainerDim]
  norm_num

private lemma benchmark_terminal_of_card_le_two (α : ℕ → ℝ) (μ : ℝ)
    {S : Finset (Fin 3)} (hS : S.card ≤ 2) :
    clptacBoxValueFn 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ 2 S = 1 / 2 := by
  rw [clptacBoxValueFn_terminal, unloadedVolume_twoUnitContainerDim_of_card_le_two hS,
    cuboidVolume_twoUnitContainerDim]
  norm_num

private lemma benchmark_terminal_univ (α : ℕ → ℝ) (μ : ℝ) :
    clptacBoxValueFn 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ 2
      (Finset.univ : Finset (Fin 3)) = 5 / 2 := by
  rw [clptacBoxValueFn_terminal, unloadedVolume_twoUnitContainerDim_univ,
    cuboidVolume_twoUnitContainerDim]
  norm_num

private lemma benchmark_continuation_singleton (α : ℕ → ℝ) (μ : ℝ) :
    1 / (2 : ℝ) + ∑ Y ∈ candidateBoxStates benchmarkShipment 2,
      boxTransitionProb benchmarkShipment α 1 Y {0} *
        clptacBoxValueFn 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ 2 Y =
    1 + 2 * α 2 := by
  have ht1 : 1 ∈ nonTerminalPeriods 2 := by decide
  have hsub1 : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1 := by decide
  have h0_eq : ({0} : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {1} := by
    rw [boxesOfShipments_singleton, benchmarkShipment_one]
  rw [benchmark_candidateBoxStates_two]
  have h012 : (∅ : Finset (Fin 3)) ∉ ({({0} : Finset (Fin 3)), {1, 2}, Finset.univ} :
      Finset (Finset (Fin 3))) := by decide
  have h02 : ({0} : Finset (Fin 3)) ∉ ({({1, 2} : Finset (Fin 3)), Finset.univ} :
      Finset (Finset (Fin 3))) := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ∉ ({(Finset.univ : Finset (Fin 3))} :
      Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert h012, Finset.sum_insert h02, Finset.sum_insert h12, Finset.sum_singleton]
  have hY0 : (∅ : Finset (Fin 3)) = boxesOfShipments benchmarkShipment ∅ :=
    (boxesOfShipments_empty benchmarkShipment).symm
  have hY1 : ({0} : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {1} := h0_eq
  have hY2 : ({1, 2} : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {2} := by
    rw [boxesOfShipments_singleton, benchmarkShipment_two]
  have hY12 : (Finset.univ : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {1, 2} :=
    benchmark_boxesOfShipments_one_two.symm
  have hship := areDisjointNonemptyShipments_benchmarkShipment
  rw [h0_eq, hY0, hY2, hY12,
    boxTransitionProb_boxesOfShipments hship ht1 α hsub1 (by decide),
    boxTransitionProb_boxesOfShipments hship ht1 α hsub1 (by decide),
    boxTransitionProb_boxesOfShipments hship ht1 α hsub1 (by decide),
    boxTransitionProb_boxesOfShipments hship ht1 α hsub1 (by decide)]
  rw [← hY0, ← hY1, ← hY2, ← hY12,
    benchmark_terminal_of_card_le_two α μ (by decide),
    benchmark_terminal_of_card_le_two α μ (by decide),
    benchmark_terminal_of_card_le_two α μ (by decide),
    benchmark_terminal_univ α μ]
  have hp0 : shipmentTransitionProb α 1 ∅ {1} = 0 := by
    rw [shipmentTransitionProb_def, ite_eq_right (by decide)]
  have hp1 : shipmentTransitionProb α 1 {1} {1} = 1 - α 2 := by
    rw [shipmentTransitionProb_def, ite_eq_left (by decide)]
    have hs1 : ({1} : Finset ℕ) \ {1} = ∅ := by decide
    have hs2 : Finset.Icc 1 2 \ {1} = {2} := by decide
    rw [hs1, hs2, Finset.prod_empty, Finset.prod_singleton, one_mul]
  have hp2 : shipmentTransitionProb α 1 {2} {1} = 0 := by
    rw [shipmentTransitionProb_def, ite_eq_right (by decide)]
  have hp12 : shipmentTransitionProb α 1 {1, 2} {1} = α 2 := by
    rw [shipmentTransitionProb_def, ite_eq_left (by decide)]
    have hs1 : ({1, 2} : Finset ℕ) \ {1} = {2} := by decide
    have hs2 : Finset.Icc 1 2 \ {1, 2} = ∅ := by decide
    rw [hs1, hs2, Finset.prod_singleton, Finset.prod_empty, mul_one]
  rw [hp0, hp1, hp2, hp12]
  ring

/-- Closed-form period-1 Bellman value $\mathcal{V}_1(\{0\}) = \min(1 + 2\alpha_2, 1/2 + \mu/2)$
on the $2 \times 1 \times 1$ container benchmark when shipment `1` has arrived at $t = 1$. -/
theorem clptacBoxValueFn_benchmark_one_singleton (α : ℕ → ℝ) (μ : ℝ) :
    clptacBoxValueFn 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ 1 {0} =
      min (1 + 2 * α 2) (1 / 2 + μ / 2) := by
  have ht1 : 1 ∈ nonTerminalPeriods 2 := by decide
  rw [clptacBoxValueFn_step 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ ht1]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [benchmark_continuation_singleton, benchmark_emptyVolumeFraction_singleton]
  congr 1
  ring

/-- Closed-form period-1 Bellman value $\mathcal{V}_1(\emptyset) = \min(1 + 2\alpha_1\alpha_2,
1/2 + \mu)$ on the $2 \times 1 \times 1$ container benchmark when no shipment has arrived at
$t = 1$. -/
theorem clptacBoxValueFn_benchmark_one_empty (α : ℕ → ℝ) (μ : ℝ) :
    clptacBoxValueFn 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ 1 ∅ =
      min (1 + 2 * α 1 * α 2) (1 / 2 + μ) := by
  have ht1 : 1 ∈ nonTerminalPeriods 2 := by decide
  have hsub0 : (∅ : Finset ℕ) ⊆ Finset.Icc 1 1 := by decide
  have hemp_eq : (∅ : Finset (Fin 3)) = boxesOfShipments benchmarkShipment ∅ :=
    (boxesOfShipments_empty benchmarkShipment).symm
  rw [clptacBoxValueFn_step 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ ht1]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [benchmark_candidateBoxStates_two, benchmark_emptyVolumeFraction_empty]
  have h012 : (∅ : Finset (Fin 3)) ∉ ({({0} : Finset (Fin 3)), {1, 2}, Finset.univ} :
      Finset (Finset (Fin 3))) := by decide
  have h02 : ({0} : Finset (Fin 3)) ∉ ({({1, 2} : Finset (Fin 3)), Finset.univ} :
      Finset (Finset (Fin 3))) := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ∉ ({(Finset.univ : Finset (Fin 3))} :
      Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert h012, Finset.sum_insert h02, Finset.sum_insert h12, Finset.sum_singleton]
  have hY0 : (∅ : Finset (Fin 3)) = boxesOfShipments benchmarkShipment ∅ := hemp_eq
  have hY1 : ({0} : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {1} := by
    rw [boxesOfShipments_singleton, benchmarkShipment_one]
  have hY2 : ({1, 2} : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {2} := by
    rw [boxesOfShipments_singleton, benchmarkShipment_two]
  have hY12 : (Finset.univ : Finset (Fin 3)) = boxesOfShipments benchmarkShipment {1, 2} :=
    benchmark_boxesOfShipments_one_two.symm
  have hship := areDisjointNonemptyShipments_benchmarkShipment
  rw [hemp_eq, hY1, hY2, hY12,
    boxTransitionProb_boxesOfShipments hship ht1 α hsub0 (by decide),
    boxTransitionProb_boxesOfShipments hship ht1 α hsub0 (by decide),
    boxTransitionProb_boxesOfShipments hship ht1 α hsub0 (by decide),
    boxTransitionProb_boxesOfShipments hship ht1 α hsub0 (by decide)]
  rw [← hY0, ← hY1, ← hY2, ← hY12,
    benchmark_terminal_of_card_le_two α μ (by decide),
    benchmark_terminal_of_card_le_two α μ (by decide),
    benchmark_terminal_of_card_le_two α μ (by decide),
    benchmark_terminal_univ α μ]
  have hp0 : shipmentTransitionProb α 1 ∅ ∅ = (1 - α 1) * (1 - α 2) := by
    rw [shipmentTransitionProb_def, ite_eq_left (by decide)]
    have hs1 : (∅ : Finset ℕ) \ ∅ = ∅ := by decide
    have hs2 : Finset.Icc 1 2 \ ∅ = {1, 2} := by decide
    rw [hs1, hs2, Finset.prod_empty, one_mul, Finset.prod_pair (by decide)]
  have hp1 : shipmentTransitionProb α 1 {1} ∅ = α 1 * (1 - α 2) := by
    rw [shipmentTransitionProb_def, ite_eq_left (by decide)]
    have hs1 : ({1} : Finset ℕ) \ ∅ = {1} := by decide
    have hs2 : Finset.Icc 1 2 \ {1} = {2} := by decide
    rw [hs1, hs2, Finset.prod_singleton, Finset.prod_singleton]
  have hp2 : shipmentTransitionProb α 1 {2} ∅ = α 2 * (1 - α 1) := by
    rw [shipmentTransitionProb_def, ite_eq_left (by decide)]
    have hs1 : ({2} : Finset ℕ) \ ∅ = {2} := by decide
    have hs2 : Finset.Icc 1 2 \ {2} = {1} := by decide
    rw [hs1, hs2, Finset.prod_singleton, Finset.prod_singleton]
  have hp12 : shipmentTransitionProb α 1 {1, 2} ∅ = α 1 * α 2 := by
    rw [shipmentTransitionProb_def, ite_eq_left (by decide)]
    have hs1 : ({1, 2} : Finset ℕ) \ ∅ = {1, 2} := by decide
    have hs2 : Finset.Icc 1 2 \ {1, 2} = ∅ := by decide
    rw [hs1, hs2, Finset.prod_pair (by decide), Finset.prod_empty, mul_one]
  rw [hp0, hp1, hp2, hp12]
  congr 1 <;> ring

/-- Exact optimal expected cost $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ on the
$2 \times 1 \times 1$ container benchmark with three unit cubes. -/
theorem integral_clptacBoxValueFn_benchmark_one {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods 2, α s ∈ Set.Icc 0 1) (μ : ℝ) :
    ∫ ω, clptacBoxValueFn 2 benchmarkShipment α twoUnitContainerDim unitCubeBoxDim μ 1
        (arrivedBoxes 2 benchmarkShipment 1 ω) ∂shipmentMeasure 2 α hα =
      α 1 * min (1 + 2 * α 2) (1 / 2 + μ / 2) +
        (1 - α 1) * min (1 + 2 * α 1 * α 2) (1 / 2 + μ) := by
  rw [integral_clptacBoxValueFn_one_eq (by decide) areDisjointNonemptyShipments_benchmarkShipment
    hα twoUnitContainerDim unitCubeBoxDim μ,
    benchmarkShipment_one,
    clptacBoxValueFn_benchmark_one_singleton,
    clptacBoxValueFn_benchmark_one_empty]

/-- Optimal policy regime 1 (early dispatch): when $\mu \le 1 + 4\alpha_2$ (low empty-space
penalty or high delay risk $1 - \alpha_2$), the greedy Bellman policy loads immediately (`0`) at
period $1$ whenever cube `0` has arrived. -/
theorem clptacBellmanPolicy_benchmark_load_of_le (α : ℕ → ℝ) {μ : ℝ} (hμ : μ ≤ 1 + 4 * α 2)
    {ω : ShipmentSampleSpace 2} (hω : arrivedBoxes 2 benchmarkShipment 1 ω = {0}) :
    clptacBellmanPolicy 2 (candidateBoxStates benchmarkShipment)
      (boxTransitionProb benchmarkShipment α) twoUnitContainerDim unitCubeBoxDim μ
      (arrivedBoxes 2 benchmarkShipment) 1 ω = 0 := by
  rw [clptacBellmanPolicy_def, generalBellmanPolicy_def, hω,
    benchmark_emptyVolumeFraction_singleton]
  have hcont :
      1 / (2 : ℝ) + ∑ Y ∈ candidateBoxStates benchmarkShipment (1 + 1),
        boxTransitionProb benchmarkShipment α 1 Y {0} *
          generalBellmanValue 2 (candidateBoxStates benchmarkShipment)
            (boxTransitionProb benchmarkShipment α)
            (fun s ↦ μ * emptyVolumeFraction twoUnitContainerDim unitCubeBoxDim s)
            (fun s ↦ cuboidVolume twoUnitContainerDim *
              (⌈unloadedVolume twoUnitContainerDim unitCubeBoxDim s /
                cuboidVolume twoUnitContainerDim⌉ : ℝ))
            (1 + 1) Y = 1 + 2 * α 2 :=
    benchmark_continuation_singleton α μ
  have hle :
      1 / (2 : ℝ) + μ * (1 / 2) ≤
        1 / (2 : ℝ) + ∑ Y ∈ candidateBoxStates benchmarkShipment (1 + 1),
          boxTransitionProb benchmarkShipment α 1 Y {0} *
            generalBellmanValue 2 (candidateBoxStates benchmarkShipment)
              (boxTransitionProb benchmarkShipment α)
              (fun s ↦ μ * emptyVolumeFraction twoUnitContainerDim unitCubeBoxDim s)
              (fun s ↦ cuboidVolume twoUnitContainerDim *
                (⌈unloadedVolume twoUnitContainerDim unitCubeBoxDim s /
                  cuboidVolume twoUnitContainerDim⌉ : ℝ))
              (1 + 1) Y := by
    linarith
  exact ite_eq_left hle

/-- Optimal policy regime 2 (waiting for consolidation): when $1 + 4\alpha_2 < \mu$ (high
empty-space penalty $\mu$ and reliable shipment `2`), the greedy Bellman policy waits (`1`) at
period $1$ when only cube `0` has arrived. -/
theorem clptacBellmanPolicy_benchmark_wait_of_gt (α : ℕ → ℝ) {μ : ℝ} (hμ : 1 + 4 * α 2 < μ)
    {ω : ShipmentSampleSpace 2} (hω : arrivedBoxes 2 benchmarkShipment 1 ω = {0}) :
    clptacBellmanPolicy 2 (candidateBoxStates benchmarkShipment)
      (boxTransitionProb benchmarkShipment α) twoUnitContainerDim unitCubeBoxDim μ
      (arrivedBoxes 2 benchmarkShipment) 1 ω = 1 := by
  rw [clptacBellmanPolicy_def, generalBellmanPolicy_def, hω,
    benchmark_emptyVolumeFraction_singleton]
  have hcont :
      1 / (2 : ℝ) + ∑ Y ∈ candidateBoxStates benchmarkShipment (1 + 1),
        boxTransitionProb benchmarkShipment α 1 Y {0} *
          generalBellmanValue 2 (candidateBoxStates benchmarkShipment)
            (boxTransitionProb benchmarkShipment α)
            (fun s ↦ μ * emptyVolumeFraction twoUnitContainerDim unitCubeBoxDim s)
            (fun s ↦ cuboidVolume twoUnitContainerDim *
              (⌈unloadedVolume twoUnitContainerDim unitCubeBoxDim s /
                cuboidVolume twoUnitContainerDim⌉ : ℝ))
            (1 + 1) Y = 1 + 2 * α 2 :=
    benchmark_continuation_singleton α μ
  have hnot :
      ¬ (1 / (2 : ℝ) + μ * (1 / 2) ≤
        1 / (2 : ℝ) + ∑ Y ∈ candidateBoxStates benchmarkShipment (1 + 1),
          boxTransitionProb benchmarkShipment α 1 Y {0} *
            generalBellmanValue 2 (candidateBoxStates benchmarkShipment)
              (boxTransitionProb benchmarkShipment α)
              (fun s ↦ μ * emptyVolumeFraction twoUnitContainerDim unitCubeBoxDim s)
              (fun s ↦ cuboidVolume twoUnitContainerDim *
                (⌈unloadedVolume twoUnitContainerDim unitCubeBoxDim s /
                  cuboidVolume twoUnitContainerDim⌉ : ℝ))
              (1 + 1) Y) := by
    linarith
  exact ite_eq_right hnot

end Benchmark

end Papers.arxiv_1907_06701
