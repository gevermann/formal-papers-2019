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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Stochastic Shipment Arrival Process and Transition Structure

This module formalizes the discrete planning horizon, the stochastic shipment arrival model,
its canonical finite product probability space, the natural filtration and Markov transition
structure of the arrived-shipment bit-array process, the three-period transition diagram, and
the deterministic arrival specialization for the output maximization container loading problem
with time availability constraints (`arXiv:1907.06701v1`).

## Main declarations

* `Papers.arxiv_1907_06701.timePeriods` and `Papers.arxiv_1907_06701.nonTerminalPeriods`:
  the discretized planning horizon $\mathcal{T} = \{1, \ldots, N\}$ and non-terminal decision
  periods $\mathcal{T}^* = \{1, \ldots, N - 1\}$.
* `Papers.arxiv_1907_06701.paperArrivalProb`: the single-shipment arrival probability formula
  $\rho_i(\mathcal{X}_t = \mathcal{B}_t) = \alpha_{it}(1 - \alpha_{it})^{i - t}$ for $i \ge t$
  (and $0$ for $i < t$), together with its shipment-homogeneous normalization
  `sum_paperArrivalProb_shipment_eq`, deterministic specialization `paperArrivalProb_deterministic`,
  time-varying normalization counterexample `paperArrivalProbCounterexampleProfile` /
  `sum_paperArrivalProb_counterexample` / `exists_sum_paperArrivalProb_gt_one`, and discrete-hazard
  repair `hazardArrivalProb` / `sum_hazardArrivalProb_eq`.
* `Papers.arxiv_1907_06701.ShipmentSampleSpace`, `Papers.arxiv_1907_06701.shipmentPMF`, and
  `Papers.arxiv_1907_06701.shipmentMeasure`: the finite product sample space
  $\Omega_N = \prod_{k=1}^N (\{1, \ldots, N\} \cup \{\infty\})$ and probability measure of
  independent shipment arrival times.
* `Papers.arxiv_1907_06701.arrivedShipments`, `Papers.arxiv_1907_06701.shipmentFiltration`,
  `Papers.arxiv_1907_06701.shipmentTransitionProb`, and
  `Papers.arxiv_1907_06701.shipmentMeasure_real_inter_arrivedShipments_succ`:
  the cumulative arrived-shipment process, its natural filtration, the one-step transition kernel
  $\rho_{t+1}(\overline{b} \mid \mathcal{X}_t)$, the initial distribution at $t = 1$, and the
  exact Markov transition identity with respect to the natural filtration.
* `Papers.arxiv_1907_06701.shipmentMeasure_real_arrivedShipments_pos_iff`,
  `Papers.arxiv_1907_06701.figureOneBlueTransitions`, and
  `Papers.arxiv_1907_06701.shipmentMeasure_real_deterministic_eq_one`:
  characterization of positive-probability states, the four positive-probability transitions out of
  state $010$ at $t = 2$ for $N = 3$, and the deterministic $\alpha = 1$ regime.

## Source correspondence

* Section  (`ms.tex`, lines 101--158):
  - Discretized horizon $\mathcal{T}$ and $\mathcal{T}^*$: `timePeriods`, `nonTerminalPeriods`.
  - Equation : `paperArrivalProb`, `sum_paperArrivalProb_shipment_eq`,
    `paperArrivalProb_deterministic`.
  - Independent shipment arrival space and cumulative state $\mathcal{X}_t$:
    `ShipmentSampleSpace`, `shipmentPMF`, `shipmentMeasure`, `arrivedShipments`,
    `shipmentFiltration`.
  - Conditional transition probabilities $\rho_{t+1}(\overline{b} \mid \mathcal{X}_t)$ in
    Equation : `shipmentTransitionProb`,
    `sum_shipmentTransitionProb_eq_one`, `shipmentMeasure_real_arrivedShipments_one`,
    `shipmentMeasure_real_inter_arrivedShipments_succ`.
  - Figure  ($N = 3$ bit-array state transitions) and deterministic
    $\alpha = 1$ specialization (`ms.tex`, lines 147--158):
    `shipmentMeasure_real_arrivedShipments_pos_iff`, `figureOneBlueTransitions`,
    `shipmentMeasure_real_deterministic_eq_one`, `shipmentTransitionProb_deterministic`.

## Formalization Notes

* In `arXiv:1907.06701v1`, Equation  writes the probability of
  shipment $\mathcal{B}_t$ arriving at period $i \ge t$ as $\alpha_{it}(1 - \alpha_{it})^{i - t}$
  for an arbitrary profile $\alpha_{it} \in (0, 1]$. When $\alpha_{it}$ varies with the arrival
  period $i$, the sum $\sum_{i \in \mathcal{T}} \alpha_{it}(1 - \alpha_{it})^{i - t}$ can exceed
  $1$ (`paperArrivalProbCounterexampleProfile`, `sum_paperArrivalProb_counterexample`,
  `exists_sum_paperArrivalProb_gt_one`). When $\alpha_{it} = \alpha_t$ depends only on the
  shipment index $t$ (including the constant profile $\alpha_{it} = \alpha$ used in the paper's
  experiments), the probabilities telescope to $1 - (1 - \alpha_t)^{N - t + 1} \in [0, 1]$ with
  post-horizon tail $(1 - \alpha_t)^{N - t + 1}$ (`sum_paperArrivalProb_shipment_eq`). For general
  time-inhomogeneous profiles $\alpha_{it} \in (0, 1]$, the discrete-hazard survival product
  $\alpha_{it} \prod_{j=t}^{i-1} (1 - \alpha_{jt})$ restores exact normalization
  $1 - \prod_{j=t}^N (1 - \alpha_{jt}) \in (0, 1]$ (`hazardArrivalProb`, `sum_hazardArrivalProb_eq`,
  `sum_hazardArrivalProb_mem_Ioc`) and agrees with `paperArrivalProb` whenever $\alpha_{it}$ is
  independent of $i$ (`hazardArrivalProb_eq_paperArrivalProb_of_indep`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_1907_06701

/-! ### Section 1: Discrete Horizon Periods and Arrival Probability Formula -/

/-- The discrete planning horizon $\mathcal{T} = \{1, \ldots, N\}$. -/
def timePeriods (N : ℕ) : Finset ℕ := Finset.Icc 1 N

theorem timePeriods_def (N : ℕ) : timePeriods N = Finset.Icc 1 N := rfl

/-- The set of non-terminal decision periods $\mathcal{T}^* = \{1, \ldots, N - 1\}$. -/
def nonTerminalPeriods (N : ℕ) : Finset ℕ := Finset.Ico 1 N

theorem nonTerminalPeriods_def (N : ℕ) : nonTerminalPeriods N = Finset.Ico 1 N := rfl

@[simp, grind =]
theorem mem_timePeriods_iff {N t : ℕ} : t ∈ timePeriods N ↔ 1 ≤ t ∧ t ≤ N := Finset.mem_Icc

@[simp, grind =]
theorem mem_nonTerminalPeriods_iff {N t : ℕ} : t ∈ nonTerminalPeriods N ↔ 1 ≤ t ∧ t < N :=
  Finset.mem_Ico

@[simp]
theorem card_timePeriods (N : ℕ) : (timePeriods N).card = N := by
  rw [timePeriods, Nat.card_Icc]; omega

/-- Every non-terminal period belongs to the planning horizon. -/
theorem nonTerminalPeriods_subset_timePeriods (N : ℕ) :
    nonTerminalPeriods N ⊆ timePeriods N := Finset.Ico_subset_Icc_self

/-- Single-shipment arrival probability formula $\alpha_{it}(1 - \alpha_{it})^{i - t}$ for $i \ge t$
and $0$ for $i < t$. -/
def paperArrivalProb (α : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ :=
  if t ≤ i then α i t * (1 - α i t) ^ (i - t) else 0

theorem paperArrivalProb_def (α : ℕ → ℕ → ℝ) (i t : ℕ) :
    paperArrivalProb α i t = if t ≤ i then α i t * (1 - α i t) ^ (i - t) else 0 := rfl

/-- When $t \le i$, `paperArrivalProb` evaluates to $\alpha_{it}(1 - \alpha_{it})^{i - t}$. -/
theorem paperArrivalProb_of_le (α : ℕ → ℕ → ℝ) {i t : ℕ} (h : t ≤ i) :
    paperArrivalProb α i t = α i t * (1 - α i t) ^ (i - t) := ite_eq_left h

/-- When $i < t$, `paperArrivalProb` evaluates to $0$. -/
theorem paperArrivalProb_of_lt (α : ℕ → ℕ → ℝ) {i t : ℕ} (h : i < t) :
    paperArrivalProb α i t = 0 := ite_eq_right (Nat.not_le.mpr h)

/-- When $\alpha_{it} \in [0, 1]$, the single-shipment arrival weight is nonnegative. -/
theorem paperArrivalProb_nonneg {α : ℕ → ℕ → ℝ} {i t : ℕ} (h0 : 0 ≤ α i t) (h1 : α i t ≤ 1) :
    0 ≤ paperArrivalProb α i t := by
  rw [paperArrivalProb]; split_ifs
  · exact mul_nonneg h0 (pow_nonneg (sub_nonneg.mpr h1) _)
  · exact le_rfl

/-- Explicit two-period reliability profile $\alpha_{it} \in (0, 1]$ with $\alpha_{11} = 9/10$ and
$\alpha_{21} = 1/2$, demonstrating that time-varying profiles in `paperArrivalProb` need not sum to
at most $1$. -/
noncomputable def paperArrivalProbCounterexampleProfile : ℕ → ℕ → ℝ :=
  fun i t ↦ if i = 1 ∧ t = 1 then 9 / 10 else if i = 2 ∧ t = 1 then 1 / 2 else 1

/-- Every entry of `paperArrivalProbCounterexampleProfile` lies in $(0, 1]$. -/
theorem paperArrivalProbCounterexampleProfile_mem_Ioc :
    ∀ i ∈ timePeriods 2, ∀ t ∈ timePeriods 2,
      paperArrivalProbCounterexampleProfile i t ∈ Set.Ioc 0 1 := by
  intro i _ t _
  simp only [paperArrivalProbCounterexampleProfile]
  split_ifs <;> constructor <;> norm_num

/-- Under `paperArrivalProbCounterexampleProfile`, the arrival masses of shipment $1$ across the
two-period horizon $\mathcal{T} = \{1, 2\}$ sum to $23 / 20 > 1$. -/
theorem sum_paperArrivalProb_counterexample :
    ∑ i ∈ timePeriods 2, paperArrivalProb paperArrivalProbCounterexampleProfile i 1 = 23 / 20 := by
  have hT : timePeriods 2 = {1, 2} := by decide
  rw [hT]; norm_num [paperArrivalProb, paperArrivalProbCounterexampleProfile]

/-- There exists a profile $\alpha_{it} \in (0, 1]$ on $\mathcal{T} = \{1, 2\}$ whose arrival
weights for $t = 1$ sum strictly above $1$. -/
theorem exists_sum_paperArrivalProb_gt_one :
    ∃ α : ℕ → ℕ → ℝ,
      (∀ i ∈ timePeriods 2, ∀ t ∈ timePeriods 2, α i t ∈ Set.Ioc 0 1) ∧
        1 < ∑ i ∈ timePeriods 2, paperArrivalProb α i 1 := by
  refine ⟨paperArrivalProbCounterexampleProfile, paperArrivalProbCounterexampleProfile_mem_Ioc, ?_⟩
  rw [sum_paperArrivalProb_counterexample]; norm_num

private lemma sum_geometric_Icc_eq (p : ℝ) {t N : ℕ} (htN : t ≤ N) :
    ∑ i ∈ Finset.Icc t N, p * (1 - p) ^ (i - t) = 1 - (1 - p) ^ (N - t + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htN
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc t (t + (m + 1)) = insert (t + m + 1) (Finset.Icc t (t + m)) := by
      rw [← Nat.add_assoc, Finset.insert_Icc_right_eq_Icc_add_one (by omega)]
    have hnotmem : t + m + 1 ∉ Finset.Icc t (t + m) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_add_right t m)]
    have hs1 : t + m + 1 - t = m + 1 := by omega
    have hs2 : t + m - t + 1 = m + 1 := by omega
    have hs3 : t + (m + 1) - t + 1 = m + 2 := by omega
    rw [hs1, hs2, hs3]; ring

/-- For a shipment-homogeneous profile $\alpha_{it} = \alpha_t$, the arrival probabilities of
shipment $t \in \mathcal{T}$ over the horizon $\mathcal{T} = \{1, \ldots, N\}$ sum to
$1 - (1 - \alpha_t)^{N - t + 1}$. -/
theorem sum_paperArrivalProb_shipment_eq (α : ℕ → ℝ) {N t : ℕ} (ht : t ∈ timePeriods N) :
    ∑ i ∈ timePeriods N, paperArrivalProb (fun _ s ↦ α s) i t = 1 - (1 - α t) ^ (N - t + 1) := by
  rcases mem_timePeriods_iff.mp ht with ⟨_, htN⟩
  have hsub : Finset.Icc t N ⊆ timePeriods N := fun i hi ↦ by
    simp only [Finset.mem_Icc, mem_timePeriods_iff] at hi ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (sum_geometric_Icc_eq (α t) htN)
    rw [paperArrivalProb_of_le _ (Finset.mem_Icc.mp hi).1]
  · intro i hi hi'
    rw [Finset.mem_Icc, not_and_or] at hi'
    rcases hi' with hlt | hgt
    · exact paperArrivalProb_of_lt _ (Nat.lt_of_not_ge hlt)
    · exfalso; simp only [mem_timePeriods_iff] at hi; omega

/-- When $\alpha_t \in [0, 1]$ and $t \in \mathcal{T}$, the total in-horizon arrival probability
lies in $[0, 1]$. -/
theorem sum_paperArrivalProb_shipment_mem_Icc {α : ℕ → ℝ} {N t : ℕ}
    (ht : t ∈ timePeriods N) (hα : α t ∈ Set.Icc 0 1) :
    (∑ i ∈ timePeriods N, paperArrivalProb (fun _ s ↦ α s) i t) ∈ Set.Icc 0 1 := by
  rw [sum_paperArrivalProb_shipment_eq α ht]
  have hpow0 : 0 ≤ (1 - α t) ^ (N - t + 1) := pow_nonneg (sub_nonneg.mpr hα.2) _
  have hpow1 : (1 - α t) ^ (N - t + 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hα.2) (by linarith [hα.1])
  exact ⟨by linarith, by linarith⟩

/-- When $\alpha_t \in (0, 1]$ and $t \in \mathcal{T}$, the total in-horizon arrival probability
lies strictly in $(0, 1]$. -/
theorem sum_paperArrivalProb_shipment_mem_Ioc {α : ℕ → ℝ} {N t : ℕ}
    (ht : t ∈ timePeriods N) (hα : α t ∈ Set.Ioc 0 1) :
    (∑ i ∈ timePeriods N, paperArrivalProb (fun _ s ↦ α s) i t) ∈ Set.Ioc 0 1 := by
  rw [sum_paperArrivalProb_shipment_eq α ht]
  have hpow0 : 0 ≤ (1 - α t) ^ (N - t + 1) := pow_nonneg (sub_nonneg.mpr hα.2) _
  have hpow_lt : (1 - α t) ^ (N - t + 1) < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hα.2) (by linarith [hα.1]) (Nat.succ_ne_zero _)
  exact ⟨by linarith, by linarith⟩

/-- In the deterministic regime $\alpha \equiv 1$, shipment $t \in \mathcal{T}$ arrives at period
$i \in \mathcal{T}$ with probability $1$ if $i = t$ and $0$ otherwise. -/
theorem paperArrivalProb_deterministic {N i t : ℕ}
    (hi : i ∈ timePeriods N) (ht : t ∈ timePeriods N) :
    paperArrivalProb (fun _ _ ↦ 1) i t = if i = t then 1 else 0 := by
  rcases mem_timePeriods_iff.mp hi with ⟨hi1, _⟩
  rcases mem_timePeriods_iff.mp ht with ⟨ht1, _⟩
  rcases lt_trichotomy i t with hlt | rfl | hgt
  · rw [paperArrivalProb_of_lt _ hlt, ite_eq_right (ne_of_lt hlt)]
  · simp [paperArrivalProb]
  · rw [paperArrivalProb_of_le _ hgt.le, ite_eq_right (ne_of_gt hgt)]
    have hne : i - t ≠ 0 := by omega
    simp [zero_pow hne]

/-- Time-inhomogeneous discrete-hazard arrival probability
$\alpha_{it} \prod_{j = t}^{i - 1} (1 - \alpha_{jt})$ for $i \ge t$, and $0$ for $i < t$. -/
def hazardArrivalProb (α : ℕ → ℕ → ℝ) (i t : ℕ) : ℝ :=
  if t ≤ i then α i t * ∏ j ∈ Finset.Ico t i, (1 - α j t) else 0

theorem hazardArrivalProb_def (α : ℕ → ℕ → ℝ) (i t : ℕ) :
    hazardArrivalProb α i t = if t ≤ i then α i t * ∏ j ∈ Finset.Ico t i, (1 - α j t) else 0 := rfl

/-- When $\alpha_{it} = \alpha_0(t)$ is independent of the arrival period $i$, the discrete-hazard
model coincides identically with `paperArrivalProb`. -/
theorem hazardArrivalProb_eq_paperArrivalProb_of_indep (α₀ : ℕ → ℝ) (i t : ℕ) :
    hazardArrivalProb (fun _ s ↦ α₀ s) i t = paperArrivalProb (fun _ s ↦ α₀ s) i t := by
  rw [hazardArrivalProb, paperArrivalProb]
  split_ifs
  · simp [Finset.prod_const, Nat.card_Ico]
  · rfl

private lemma sum_hazard_Icc_eq (α : ℕ → ℕ → ℝ) {t N : ℕ} (htN : t ≤ N) :
    ∑ i ∈ Finset.Icc t N, (α i t * ∏ j ∈ Finset.Ico t i, (1 - α j t)) =
      1 - ∏ j ∈ Finset.Icc t N, (1 - α j t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htN
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc t (t + (m + 1)) = insert (t + m + 1) (Finset.Icc t (t + m)) := by
      rw [← Nat.add_assoc, Finset.insert_Icc_right_eq_Icc_add_one (by omega)]
    have hnotmem : t + m + 1 ∉ Finset.Icc t (t + m) := by simp
    have hIco : Finset.Ico t (t + m + 1) = Finset.Icc t (t + m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem,
      ih (Nat.le_add_right t m), hIco]
    ring

/-- Over the planning horizon $\mathcal{T} = \{1, \ldots, N\}$, the discrete-hazard arrival
probabilities for shipment $t \in \mathcal{T}$ telescope to
$1 - \prod_{j = t}^N (1 - \alpha_{jt})$. -/
theorem sum_hazardArrivalProb_eq (α : ℕ → ℕ → ℝ) {N t : ℕ} (ht : t ∈ timePeriods N) :
    ∑ i ∈ timePeriods N, hazardArrivalProb α i t = 1 - ∏ j ∈ Finset.Icc t N, (1 - α j t) := by
  rcases mem_timePeriods_iff.mp ht with ⟨_, htN⟩
  have hsub : Finset.Icc t N ⊆ timePeriods N := fun i hi ↦ by
    simp only [Finset.mem_Icc, mem_timePeriods_iff] at hi ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (sum_hazard_Icc_eq α htN)
    rw [hazardArrivalProb, ite_eq_left (Finset.mem_Icc.mp hi).1]
  · intro i hi hi'
    rw [Finset.mem_Icc, not_and_or] at hi'
    rcases hi' with hlt | hgt
    · rw [hazardArrivalProb, ite_eq_right hlt]
    · exfalso; simp only [mem_timePeriods_iff] at hi; omega

/-- For every time-inhomogeneous profile with $\alpha_{it} \in (0, 1]$ on $\mathcal{T}$, the
in-horizon discrete-hazard arrival probability lies strictly in $(0, 1]$. -/
theorem sum_hazardArrivalProb_mem_Ioc {α : ℕ → ℕ → ℝ} {N t : ℕ}
    (ht : t ∈ timePeriods N)
    (hα : ∀ i ∈ timePeriods N, ∀ s ∈ timePeriods N, α i s ∈ Set.Ioc 0 1) :
    (∑ i ∈ timePeriods N, hazardArrivalProb α i t) ∈ Set.Ioc 0 1 := by
  rw [sum_hazardArrivalProb_eq α ht]
  rcases mem_timePeriods_iff.mp ht with ⟨_, htN⟩
  have hmem : ∀ j ∈ Finset.Icc t N, j ∈ timePeriods N := fun j hj ↦ by
    simp only [Finset.mem_Icc, mem_timePeriods_iff] at hj ⊢; omega
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc t N, (1 - α j t) :=
    Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hα j (hmem j hj) t ht).2
  have hprod_lt : ∏ j ∈ Finset.Icc t N, (1 - α j t) < 1 := by
    have ht_mem : t ∈ Finset.Icc t N := Finset.mem_Icc.mpr ⟨le_rfl, htN⟩
    have hlt_t : 1 - α t t < 1 := by linarith [(hα t ht t ht).1]
    have hrest_nonneg : ∀ j ∈ (Finset.Icc t N).erase t, 0 ≤ 1 - α j t :=
      fun j hj ↦ sub_nonneg.mpr (hα j (hmem j (Finset.mem_of_mem_erase hj)) t ht).2
    have hrest_le : ∀ j ∈ (Finset.Icc t N).erase t, 1 - α j t ≤ 1 :=
      fun j hj ↦ by linarith [(hα j (hmem j (Finset.mem_of_mem_erase hj)) t ht).1]
    have hle_rest : ∏ j ∈ (Finset.Icc t N).erase t, (1 - α j t) ≤ 1 :=
      Finset.prod_le_one₀ hrest_nonneg hrest_le
    rw [← Finset.mul_prod_erase _ _ ht_mem]
    rcases eq_or_lt_of_le (Finset.prod_nonneg hrest_nonneg) with hzero | hpos
    · rw [← hzero, mul_zero]; exact zero_lt_one
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt_t hpos) (by simpa using hle_rest)
  exact ⟨by linarith, by linarith⟩

/-! ### Section 2: Canonical Product Probability Space of Independent Shipment Arrivals -/

/-- Canonical finite sample space
$\Omega_N = \mathrm{Fin}\,N \to \mathrm{Option}\,(\mathrm{Fin}\,N)$ for a horizon of $N$ shipments:
coordinate $k$ records `some i` if shipment $k + 1$ arrives in period $i + 1$, and `none` if it
arrives strictly after period $N$. -/
abbrev ShipmentSampleSpace (N : ℕ) : Type := Fin N → Option (Fin N)

/-- Measurable singletons on `Option (Fin N)` with respect to its canonical measurable structure. -/
local instance instMeasurableSingletonClassOptionFin (N : ℕ) :
    MeasurableSingletonClass (Option (Fin N)) where
  measurableSet_singleton x := by
    cases x with
    | none => exact Option.measurableSet_none
    | some i =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton i)

private def coordArrivalWeight (N : ℕ) (α : ℕ → ℝ) (k : Fin N) : Option (Fin N) → ℝ
  | some i => paperArrivalProb (fun _ s ↦ α s) (i.1 + 1) (k.1 + 1)
  | none => (1 - α (k.1 + 1)) ^ (N - k.1)

private lemma mem_timePeriods_fin (N : ℕ) (k : Fin N) : k.1 + 1 ∈ timePeriods N := by
  rw [mem_timePeriods_iff]; omega

private lemma coordArrivalWeight_nonneg {N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) (k : Fin N) (o : Option (Fin N)) :
    0 ≤ coordArrivalWeight N α k o := by
  rcases hα (k.1 + 1) (mem_timePeriods_fin N k) with ⟨h0, h1⟩
  cases o with
  | some i => exact paperArrivalProb_nonneg (α := fun _ s ↦ α s) (i := i.1 + 1) (t := k.1 + 1) h0 h1
  | none => exact pow_nonneg (sub_nonneg.mpr h1) _

private lemma sum_fin_eq_sum_timePeriods {N : ℕ} (f : ℕ → ℝ) :
    ∑ i : Fin N, f (i.1 + 1) = ∑ m ∈ timePeriods N, f m := by
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1 + 1) (fun i _ ↦ mem_timePeriods_fin N i)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_ (fun _ _ ↦ rfl)
  intro m hm
  rcases mem_timePeriods_iff.mp hm with ⟨hm1, hmN⟩
  refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  change m - 1 + 1 = m; omega

private lemma sum_coordArrivalWeight_eq_one {N : ℕ} (α : ℕ → ℝ) (k : Fin N) :
    ∑ o : Option (Fin N), coordArrivalWeight N α k o = 1 := by
  have hopt : ∑ o : Option (Fin N), coordArrivalWeight N α k o =
      coordArrivalWeight N α k none + ∑ i : Fin N, coordArrivalWeight N α k (some i) :=
    Fintype.sum_option _
  rw [hopt]; simp only [coordArrivalWeight]
  rw [sum_fin_eq_sum_timePeriods (fun m ↦ paperArrivalProb (fun _ s ↦ α s) m (k.1 + 1)),
    sum_paperArrivalProb_shipment_eq α (mem_timePeriods_fin N k)]
  have hexp : N - (k.1 + 1) + 1 = N - k.1 := by omega
  rw [hexp]; ring

private def sampleWeight (N : ℕ) (α : ℕ → ℝ) (ω : ShipmentSampleSpace N) : ℝ :=
  ∏ k : Fin N, coordArrivalWeight N α k (ω k)

private lemma sampleWeight_eq_prod (N : ℕ) (α : ℕ → ℝ) (ω : ShipmentSampleSpace N) :
    (∏ k : Fin N, match ω k with
      | some i => paperArrivalProb (fun _ s ↦ α s) (i.1 + 1) (k.1 + 1)
      | none => (1 - α (k.1 + 1)) ^ (N - k.1)) = sampleWeight N α ω :=
  Finset.prod_congr rfl fun k _ ↦ by cases ω k <;> rfl

private lemma sampleWeight_nonneg {N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) (ω : ShipmentSampleSpace N) :
    0 ≤ sampleWeight N α ω :=
  Finset.prod_nonneg fun k _ ↦ coordArrivalWeight_nonneg hα k (ω k)

private lemma sum_sampleWeight_eq_one {N : ℕ} (α : ℕ → ℝ) :
    ∑ ω : ShipmentSampleSpace N, sampleWeight N α ω = 1 := by
  unfold sampleWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun k _ ↦ sum_coordArrivalWeight_eq_one α k

/-- Probability mass function on `ShipmentSampleSpace N` induced by independent shipment arrivals
under the shipment-homogeneous profile $\alpha : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def shipmentPMF (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) : PMF (ShipmentSampleSpace N) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal
      (∏ k : Fin N, match ω k with
        | some i => paperArrivalProb (fun _ s ↦ α s) (i.1 + 1) (k.1 + 1)
        | none => (1 - α (k.1 + 1)) ^ (N - k.1)))
    (by
      have hcongr :
          (∑ ω : ShipmentSampleSpace N,
            ENNReal.ofReal
              (∏ k : Fin N, match ω k with
                | some i => paperArrivalProb (fun _ s ↦ α s) (i.1 + 1) (k.1 + 1)
                | none => (1 - α (k.1 + 1)) ^ (N - k.1))) =
          ENNReal.ofReal (∑ ω : ShipmentSampleSpace N, sampleWeight N α ω) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ sampleWeight_nonneg hα ω]
        exact Finset.sum_congr rfl fun ω _ ↦ congrArg ENNReal.ofReal (sampleWeight_eq_prod N α ω)
      exact hcongr.trans <| by rw [sum_sampleWeight_eq_one, ENNReal.ofReal_one])

@[simp]
theorem shipmentPMF_apply (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) (ω : ShipmentSampleSpace N) :
    shipmentPMF N α hα ω = ENNReal.ofReal
      (∏ k : Fin N, match ω k with
        | some i => paperArrivalProb (fun _ s ↦ α s) (i.1 + 1) (k.1 + 1)
        | none => (1 - α (k.1 + 1)) ^ (N - k.1)) := rfl

/-- Canonical probability measure on `ShipmentSampleSpace N` associated with `shipmentPMF`. -/
noncomputable def shipmentMeasure (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) : Measure (ShipmentSampleSpace N) :=
  (shipmentPMF N α hα).toMeasure

/-- `shipmentMeasure N α hα` is a probability measure on `ShipmentSampleSpace N`. -/
instance instIsProbabilityMeasureShipmentMeasure (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (shipmentMeasure N α hα) := by
  unfold shipmentMeasure; infer_instance

/-- Real-valued probability of an event $S \subseteq \Omega_N$ as a finite sum over the sample
points in $S$. -/
theorem shipmentMeasure_real_eq_sum (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) (S : Set (ShipmentSampleSpace N))
    [DecidablePred (· ∈ S)] :
    (shipmentMeasure N α hα).real S =
      ∑ ω ∈ Finset.univ.filter (· ∈ S),
        ∏ k : Fin N, match ω k with
          | some i => paperArrivalProb (fun _ s ↦ α s) (i.1 + 1) (k.1 + 1)
          | none => (1 - α (k.1 + 1)) ^ (N - k.1) := by
  rw [Measure.real, shipmentMeasure, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum fun ω _ ↦ by by_cases hω : ω ∈ S <;> simp [hω]]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω, hω, ite_true, shipmentPMF_apply]
    exact (congrArg (ENNReal.toReal ∘ ENNReal.ofReal) (sampleWeight_eq_prod N α ω)).trans
      ((ENNReal.toReal_ofReal (sampleWeight_nonneg hα ω)).trans (sampleWeight_eq_prod N α ω).symm)
  · simp [hω]

private lemma shipmentMeasure_real_pi (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (C : ∀ _k : Fin N, Set (Option (Fin N))) [∀ k, DecidablePred (· ∈ C k)] :
    (shipmentMeasure N α hα).real (Set.pi Set.univ C) =
      ∏ k : Fin N, ∑ o ∈ Finset.univ.filter (· ∈ C k), coordArrivalWeight N α k o := by
  classical
  rw [shipmentMeasure_real_eq_sum]
  have hpi : (Finset.univ.filter fun ω : ShipmentSampleSpace N ↦ ω ∈ Set.pi Set.univ C) =
      Fintype.piFinset fun k ↦ Finset.univ.filter (· ∈ C k) := by
    ext ω; simp [Fintype.mem_piFinset]
  rw [hpi]
  refine (Finset.sum_congr rfl fun ω _ ↦ sampleWeight_eq_prod N α ω).trans ?_
  unfold sampleWeight
  rw [← Finset.prod_univ_sum]

/-! ### Section 3: Arrived-Shipment Process, Filtration, Transition Kernel, and Markov Theorem -/

/-- Set of shipment indices in $\{1, \ldots, N\}$ that have arrived on or before period $t$ along
sample path $\omega \in \Omega_N$. -/
def arrivedShipments (N t : ℕ) (ω : ShipmentSampleSpace N) : Finset ℕ :=
  (Finset.univ : Finset (Fin N)).biUnion fun k ↦
    match ω k with
    | none => ∅
    | some i => if k.1 ≤ i.1 ∧ i.1 + 1 ≤ min t N then {k.1 + 1} else ∅

@[simp, grind =]
theorem mem_arrivedShipments_iff {N t s : ℕ} {ω : ShipmentSampleSpace N} :
    s ∈ arrivedShipments N t ω ↔
      ∃ k : Fin N, ∃ i : Fin N, ω k = some i ∧ k.1 ≤ i.1 ∧ i.1 + 1 ≤ min t N ∧ s = k.1 + 1 := by
  unfold arrivedShipments
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, hk⟩
    cases hω : ω k with
    | none => simp [hω] at hk
    | some i =>
      simp only [hω] at hk
      split_ifs at hk with hcond
      · exact ⟨k, i, hω, hcond.1, hcond.2, Finset.mem_singleton.mp hk⟩
      · simp at hk
  · rintro ⟨k, i, hω, hki, hi, rfl⟩
    exact ⟨k, Finset.mem_univ k, by simp [hω, hki, hi]⟩

private lemma fin_mem_arrivedShipments_iff {N t : ℕ} {ω : ShipmentSampleSpace N} {k : Fin N} :
    k.1 + 1 ∈ arrivedShipments N t ω ↔
      ∃ i : Fin N, ω k = some i ∧ k.1 ≤ i.1 ∧ i.1 + 1 ≤ min t N := by
  rw [mem_arrivedShipments_iff]
  refine ⟨fun ⟨k', i, hω, hki, hi, heq⟩ ↦ ?_, fun ⟨i, hω, hki, hi⟩ ↦ ⟨k, i, hω, hki, hi, rfl⟩⟩
  have hk : k' = k := Fin.ext (by omega)
  exact hk ▸ ⟨i, hω, hki, hi⟩

/-- At any period $t$, all arrived shipments belong to $\{1, \ldots, \min(t, N)\}$. -/
theorem arrivedShipments_subset_Icc (N t : ℕ) (ω : ShipmentSampleSpace N) :
    arrivedShipments N t ω ⊆ Finset.Icc 1 (min t N) := by
  intro s hs
  rcases mem_arrivedShipments_iff.mp hs with ⟨k, i, _, hki, hi, rfl⟩
  rw [Finset.mem_Icc]; omega

/-- For $t \in \mathcal{T}$, all arrived shipments at period $t$ belong to $\{1, \ldots, t\}$. -/
theorem arrivedShipments_subset_Icc_of_mem_timePeriods {N t : ℕ} (ht : t ∈ timePeriods N)
    (ω : ShipmentSampleSpace N) :
    arrivedShipments N t ω ⊆ Finset.Icc 1 t := by
  have hmin : min t N = t := Nat.min_eq_left (mem_timePeriods_iff.mp ht).2
  simpa [hmin] using arrivedShipments_subset_Icc N t ω

/-- Once a shipment arrives, it remains available in all subsequent periods. -/
theorem arrivedShipments_mono {N t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ω : ShipmentSampleSpace N) :
    arrivedShipments N t₁ ω ⊆ arrivedShipments N t₂ ω := by
  intro s hs
  rcases mem_arrivedShipments_iff.mp hs with ⟨k, i, hω, hki, hi, rfl⟩
  exact mem_arrivedShipments_iff.mpr ⟨k, i, hω, hki, le_trans hi (min_le_min_right N h), rfl⟩

@[simp]
theorem arrivedShipments_zero (N : ℕ) (ω : ShipmentSampleSpace N) :
    arrivedShipments N 0 ω = ∅ := by ext s; simp

private lemma measurable_arrivedShipments_ambient (N t : ℕ) :
    Measurable (arrivedShipments N t) := by
  rw [measurable_finset_iff]
  intro s
  by_cases hs : 1 ≤ s ∧ s ≤ N
  · let k : Fin N := ⟨s - 1, by omega⟩
    have hsk : s = k.1 + 1 := by change s = (s - 1) + 1; omega
    rw [hsk]
    have hcongr : (fun ω : ShipmentSampleSpace N ↦ k.1 + 1 ∈ arrivedShipments N t ω) =
        (fun o : Option (Fin N) ↦
          ∃ i : Fin N, o = some i ∧ k.1 ≤ i.1 ∧ i.1 + 1 ≤ min t N) ∘ (fun ω ↦ ω k) :=
      funext fun _ ↦ propext fin_mem_arrivedShipments_iff
    rw [hcongr]
    exact (measurable_of_finite _).comp (measurable_pi_apply k)
  · have hconst : (fun ω : ShipmentSampleSpace N ↦ s ∈ arrivedShipments N t ω) = fun _ ↦ False := by
      ext ω; simp only [iff_false]; intro hmem
      have hsub := Finset.mem_Icc.mp (arrivedShipments_subset_Icc N t ω hmem)
      exact hs ⟨hsub.1, le_trans hsub.2 (Nat.min_le_right t N)⟩
    rw [hconst]; exact measurable_const

/-- Natural filtration on `ShipmentSampleSpace N` generated by the cumulative arrived-shipment
process up to time $t$, using the top discrete $\sigma$-algebra on `Finset ℕ`. -/
def shipmentFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ShipmentSampleSpace N)) where
  seq t := ⨆ s ≤ t, MeasurableSpace.comap (arrivedShipments N s) ⊤
  mono' := by intro _ _ h; exact biSup_mono fun _ ↦ ge_trans h
  le' := by
    intro _
    exact iSup₂_le fun s _ _ ⟨v, _, hv⟩ ↦
      hv ▸ measurable_arrivedShipments_ambient N s (Set.to_countable v).measurableSet

theorem shipmentFiltration_apply (N t : ℕ) :
    shipmentFiltration N t = ⨆ s ≤ t, MeasurableSpace.comap (arrivedShipments N s) ⊤ := rfl

/-- `arrivedShipments N t` is adapted to `shipmentFiltration N`. -/
theorem measurable_arrivedShipments (N t : ℕ) :
    Measurable[shipmentFiltration N t] (arrivedShipments N t) := fun u _ ↦
  (le_iSup₂_of_le t le_rfl le_rfl :
    MeasurableSpace.comap (arrivedShipments N t) ⊤ ≤ shipmentFiltration N t)
    (arrivedShipments N t ⁻¹' u) ⟨u, trivial, rfl⟩

/-- One-step transition probability $\rho_{t+1}(J' \mid J)$ from cumulative arrived set $J$ at
period $t$ to cumulative arrived set $J'$ at period $t + 1$. -/
def shipmentTransitionProb (α : ℕ → ℝ) (t : ℕ) (J' J : Finset ℕ) : ℝ :=
  if J ⊆ J' ∧ J' ⊆ Finset.Icc 1 (t + 1) then
    (∏ s ∈ J' \ J, α s) * (∏ s ∈ Finset.Icc 1 (t + 1) \ J', (1 - α s))
  else 0

theorem shipmentTransitionProb_def (α : ℕ → ℝ) (t : ℕ) (J' J : Finset ℕ) :
    shipmentTransitionProb α t J' J =
      if J ⊆ J' ∧ J' ⊆ Finset.Icc 1 (t + 1) then
        (∏ s ∈ J' \ J, α s) * (∏ s ∈ Finset.Icc 1 (t + 1) \ J', (1 - α s))
      else 0 := rfl

/-- Transition probabilities are nonnegative whenever $\alpha_s \in [0, 1]$ on
$\{1, \ldots, t + 1\}$. -/
theorem shipmentTransitionProb_nonneg {α : ℕ → ℝ} {t : ℕ} {J' J : Finset ℕ}
    (hα : ∀ s ∈ Finset.Icc 1 (t + 1), α s ∈ Set.Icc 0 1) :
    0 ≤ shipmentTransitionProb α t J' J := by
  rw [shipmentTransitionProb]; split_ifs with h
  · refine mul_nonneg (Finset.prod_nonneg fun s hs ↦ ?_) (Finset.prod_nonneg fun s hs ↦ ?_)
    · exact (hα s (h.2 (Finset.sdiff_subset hs))).1
    · exact sub_nonneg.mpr (hα s (Finset.sdiff_subset hs)).2
  · exact le_rfl

/-- For any $J \subseteq \{1, \ldots, t\}$ and profile $\alpha_s \in [0, 1]$ on
$\{1, \ldots, t + 1\}$, the one-step transition probabilities `shipmentTransitionProb α t J' J`
sum to $1$ over all subsets $J' \subseteq \{1, \ldots, t + 1\}$. -/
theorem sum_shipmentTransitionProb_eq_one {α : ℕ → ℝ} {t : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 t)
    (hα : ∀ s ∈ Finset.Icc 1 (t + 1), α s ∈ Set.Icc 0 1) :
    ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset, shipmentTransitionProb α t J' J = 1 := by
  classical
  have hsum_nonneg :
      0 ≤ ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset, shipmentTransitionProb α t J' J :=
    Finset.sum_nonneg fun _ _ ↦ shipmentTransitionProb_nonneg hα
  rw [← abs_of_nonneg hsum_nonneg]
  suffices hval :
      ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset, shipmentTransitionProb α t J' J = 1 by
    rw [hval, abs_one]
  set U := Finset.Icc 1 (t + 1)
  have hJU : J ⊆ U := hJ.trans (Finset.Icc_subset_Icc_right (Nat.le_succ t))
  set R := U \ J
  have hsum_powerset : ∑ K ∈ R.powerset, (∏ s ∈ K, α s) * (∏ s ∈ R \ K, (1 - α s)) = 1 := by
    have hprod := Finset.prod_add α (fun s ↦ 1 - α s) R
    have h1 : ∏ s ∈ R, (α s + (1 - α s)) = 1 := Finset.prod_eq_one fun s _ ↦ by ring
    simpa [h1] using hprod.symm
  have hsupp : ∑ J' ∈ U.powerset, shipmentTransitionProb α t J' J =
      ∑ J' ∈ U.powerset.filter (fun J' ↦ J ⊆ J'), shipmentTransitionProb α t J' J := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J' _ ↦ ?_
    by_cases hJJ' : J ⊆ J' <;> simp [shipmentTransitionProb, hJJ']
  rw [hsupp, ← hsum_powerset]; symm
  refine Finset.sum_bij (fun K _ ↦ J ∪ K) ?_ ?_ ?_ ?_
  · intro K hK
    rw [Finset.mem_powerset] at hK
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hJU (hK.trans Finset.sdiff_subset)),
        Finset.subset_union_left⟩
  · intro K₁ hK₁ K₂ hK₂ heq
    rw [Finset.mem_powerset] at hK₁ hK₂
    ext x; refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
    · exact (Finset.mem_union.mp (heq ▸ Finset.mem_union_right J hx1)).resolve_left
        (Finset.mem_sdiff.mp (hK₁ hx1)).2
    · exact (Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right J hx2)).resolve_left
        (Finset.mem_sdiff.mp (hK₂ hx2)).2
  · intro J' hJ'
    rcases Finset.mem_filter.mp hJ' with ⟨hJ'U, hJJ'⟩
    exact ⟨J' \ J, Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hJ'U) fun _ hx ↦ hx),
      Finset.union_sdiff_of_subset hJJ'⟩
  · intro K hK
    rw [Finset.mem_powerset] at hK
    have hsub2 : J ∪ K ⊆ U := Finset.union_subset hJU (hK.trans Finset.sdiff_subset)
    rw [shipmentTransitionProb, ite_eq_left ⟨Finset.subset_union_left, hsub2⟩]
    have hs1 : (J ∪ K) \ J = K :=
      Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right hK)
    have hs2 : U \ (J ∪ K) = R \ K := by
      ext x; simp only [R, Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [hs1, hs2]

/-! #### Coordinate Factorization Helpers for History Atoms -/

private def notArrivedBySet (N t : ℕ) (k : Fin N) : Set (Option (Fin N)) :=
  {o | ∀ i : Fin N, o = some i → ¬ (k.1 ≤ i.1 ∧ i.1 + 1 ≤ min t N)}

private lemma sum_notArrivedBySet_eq {N t : ℕ} (ht : t ≤ N) (α : ℕ → ℝ) (k : Fin N)
    [DecidablePred (· ∈ notArrivedBySet N t k)] :
    ∑ o ∈ Finset.univ.filter (· ∈ notArrivedBySet N t k), coordArrivalWeight N α k o =
      if k.1 + 1 ≤ t then (1 - α (k.1 + 1)) ^ (t - k.1) else 1 := by
  have hmin : min t N = t := Nat.min_eq_left ht
  have hsplit :
      (∑ o ∈ Finset.univ.filter (· ∈ notArrivedBySet N t k), coordArrivalWeight N α k o) +
      (∑ o ∈ Finset.univ.filter (· ∉ notArrivedBySet N t k), coordArrivalWeight N α k o) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_coordArrivalWeight_eq_one]
  have hnot_iff : ∀ o : Option (Fin N),
      o ∉ notArrivedBySet N t k ↔ ∃ i : Fin N, o = some i ∧ k.1 ≤ i.1 ∧ i.1 + 1 ≤ t := by
    intro o; simp [notArrivedBySet, hmin]
  split_ifs with hkt
  · suffices hcomp :
        ∑ o ∈ Finset.univ.filter (· ∉ notArrivedBySet N t k), coordArrivalWeight N α k o =
          1 - (1 - α (k.1 + 1)) ^ (t - k.1) by linarith
    have hbij :
        ∑ o ∈ Finset.univ.filter (· ∉ notArrivedBySet N t k), coordArrivalWeight N α k o =
          ∑ m ∈ Finset.Icc (k.1 + 1) t,
            α (k.1 + 1) * (1 - α (k.1 + 1)) ^ (m - (k.1 + 1)) := by
      refine Finset.sum_bij (fun o _ ↦ Option.elim o 0 fun i ↦ i.1 + 1) ?_ ?_ ?_ ?_
      · intro o ho
        rcases (hnot_iff o).mp (Finset.mem_filter.mp ho).2 with ⟨i, rfl, hki, hit⟩
        simp only [Option.elim_some]
        exact Finset.mem_Icc.mpr ⟨Nat.add_le_add_right hki 1, hit⟩
      · intro o₁ ho₁ o₂ ho₂ heq
        rcases (hnot_iff o₁).mp (Finset.mem_filter.mp ho₁).2 with ⟨i₁, rfl, _⟩
        rcases (hnot_iff o₂).mp (Finset.mem_filter.mp ho₂).2 with ⟨i₂, rfl, _⟩
        simp only [Option.elim_some] at heq
        exact congrArg some (Fin.ext (by omega))
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hmk, hmt⟩
        let idx : Fin N := ⟨m - 1, by omega⟩
        have hidx_val : idx.1 + 1 = m := by change (m - 1) + 1 = m; omega
        refine ⟨some idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hidx_val⟩
        exact (hnot_iff _).mpr ⟨idx, rfl, by change k.1 ≤ m - 1; omega, by omega⟩
      · intro o ho
        rcases (hnot_iff o).mp (Finset.mem_filter.mp ho).2 with ⟨i, rfl, hki, _⟩
        simp [coordArrivalWeight, paperArrivalProb_of_le _ (Nat.add_le_add_right hki 1)]
    rw [hbij, sum_geometric_Icc_eq (α (k.1 + 1)) hkt]
    have hexp : t - (k.1 + 1) + 1 = t - k.1 := by omega
    rw [hexp]
  · suffices hcomp :
        ∑ o ∈ Finset.univ.filter (· ∉ notArrivedBySet N t k), coordArrivalWeight N α k o = 0 by
      linarith
    refine Finset.sum_eq_zero fun o ho ↦ ?_
    rcases (hnot_iff o).mp (Finset.mem_filter.mp ho).2 with ⟨i, _, hki, hit⟩
    omega

private lemma sum_singleton_some_eq {N : ℕ} (α : ℕ → ℝ) (k i : Fin N) (hki : k.1 ≤ i.1)
    {S : Set (Option (Fin N))} (hS : S = {some i}) [DecidablePred (· ∈ S)] :
    ∑ o ∈ Finset.univ.filter (· ∈ S), coordArrivalWeight N α k o =
      α (k.1 + 1) * (1 - α (k.1 + 1)) ^ (i.1 - k.1) := by
  have hflt : Finset.univ.filter (· ∈ S) = {some i} := by ext o; simp [hS]
  rw [hflt, Finset.sum_singleton]
  simp only [coordArrivalWeight, paperArrivalProb_of_le _ (Nat.add_le_add_right hki 1)]
  have hsub : i.1 + 1 - (k.1 + 1) = i.1 - k.1 := by omega
  rw [hsub]

/-- Initial distribution of `arrivedShipments N 1` for $N \ge 1$: shipment $1$ is present with
probability $\alpha_1$, the empty set occurs with probability $1 - \alpha_1$, and every other
subset has probability $0$. -/
theorem shipmentMeasure_real_arrivedShipments_one {N : ℕ} (hN : 1 ≤ N) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) (J : Finset ℕ) :
    (shipmentMeasure N α hα).real {ω | arrivedShipments N 1 ω = J} =
      if J = {1} then α 1 else if J = ∅ then 1 - α 1 else 0 := by
  classical
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  let k0 : Fin N := ⟨0, by omega⟩
  by_cases hJ1 : J = {1}
  · subst hJ1; simp only [↓reduceIte]
    let C : Fin N → Set (Option (Fin N)) := fun k ↦ if k.1 = 0 then {some k0} else Set.univ
    have hev : {ω : ShipmentSampleSpace N | arrivedShipments N 1 ω = {1}} = Set.pi Set.univ C := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, C]
      constructor
      · intro hω k; split_ifs with hk0
        · have hmem : k.1 + 1 ∈ arrivedShipments N 1 ω := by simp [hω, hk0]
          rcases fin_mem_arrivedShipments_iff.mp hmem with ⟨i, hωk, _, hi1⟩
          have hi0 : i = k0 := Fin.ext (by change i.1 = 0; omega)
          simpa [hi0] using hωk
        · trivial
      · intro hω; ext s; simp only [Finset.mem_singleton]
        refine ⟨fun hs ↦ ?_, ?_⟩
        · have hsub := Finset.mem_Icc.mp (arrivedShipments_subset_Icc_of_mem_timePeriods h1 ω hs)
          omega
        · rintro rfl
          have hk0 : ω k0 = some k0 := by simpa [k0] using hω k0
          have hmin : min 1 N = 1 := Nat.min_eq_left hN
          exact mem_arrivedShipments_iff.mpr ⟨k0, k0, hk0, le_rfl, by simp [k0, hmin], rfl⟩
    rw [hev, shipmentMeasure_real_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
    have hk0_val : ∑ o ∈ Finset.univ.filter (· ∈ C k0), coordArrivalWeight N α k0 o = α 1 := by
      rw [sum_singleton_some_eq α k0 k0 le_rfl (by simp [C, k0])]; simp [k0]
    have hrest : ∏ k ∈ Finset.univ.erase k0,
        ∑ o ∈ Finset.univ.filter (· ∈ C k), coordArrivalWeight N α k o = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hne : k.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h0)
      have hCk : C k = Set.univ := by simp [C, hne]
      simpa [hCk] using sum_coordArrivalWeight_eq_one α k
    rw [hk0_val, hrest, mul_one]
  · rw [ite_eq_right hJ1]
    by_cases hJ0 : J = ∅
    · subst hJ0; simp only [↓reduceIte]
      let C : Fin N → Set (Option (Fin N)) := fun k ↦ notArrivedBySet N 1 k
      have hev : {ω : ShipmentSampleSpace N | arrivedShipments N 1 ω = ∅} = Set.pi Set.univ C := by
        ext ω
        simp only [Finset.ext_iff, Finset.notMem_empty, iff_false, Set.mem_ofPred_eq, Set.mem_pi,
          Set.mem_univ, forall_true_left, C, notArrivedBySet]
        exact ⟨fun hω k i hωk ⟨hki, hi1⟩ ↦
            hω (k.1 + 1) (mem_arrivedShipments_iff.mpr ⟨k, i, hωk, hki, hi1, rfl⟩),
          fun hω s hs ↦ by
            rcases mem_arrivedShipments_iff.mp hs with ⟨k, i, hωk, hki, hi1, rfl⟩
            exact hω k i hωk ⟨hki, hi1⟩⟩
      rw [hev, shipmentMeasure_real_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
      have hk0_val :
          ∑ o ∈ Finset.univ.filter (· ∈ C k0), coordArrivalWeight N α k0 o = 1 - α 1 := by
        simpa [C, k0] using sum_notArrivedBySet_eq hN α k0
      have hrest : ∏ k ∈ Finset.univ.erase k0,
          ∑ o ∈ Finset.univ.filter (· ∈ C k), coordArrivalWeight N α k o = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hne : k.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h0)
        have hgt : ¬ (k.1 + 1 ≤ 1) := by omega
        rw [sum_notArrivedBySet_eq hN α k, ite_eq_right hgt]
      rw [hk0_val, hrest, mul_one]
    · rw [ite_eq_right hJ0]
      have hemp : {ω : ShipmentSampleSpace N | arrivedShipments N 1 ω = J} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hω
        have hsub : J ⊆ Finset.Icc 1 1 := hω ▸ arrivedShipments_subset_Icc_of_mem_timePeriods h1 ω
        have h1eq : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
        rw [h1eq, Finset.subset_singleton_iff] at hsub
        rcases hsub with rfl | rfl <;> contradiction
      simp [hemp]

/-! #### History Map and Filtration Atom Factorization -/

private def histMap (N t : ℕ) (ω : ShipmentSampleSpace N) : Fin (t + 1) → Finset ℕ :=
  fun r ↦ arrivedShipments N r.1 ω

private lemma shipmentFiltration_eq_comap_histMap (N t : ℕ) :
    shipmentFiltration N t = MeasurableSpace.comap (histMap N t) ⊤ := by
  classical
  apply le_antisymm
  · change (⨆ s ≤ t, MeasurableSpace.comap (arrivedShipments N s) ⊤) ≤ _
    refine iSup₂_le fun s hs ↦ ?_
    let r : Fin (t + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
    have hcomp : arrivedShipments N s = (fun h : Fin (t + 1) → Finset ℕ ↦ h r) ∘ histMap N t := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · intro E ⟨S, _, hSE⟩
    subst hSE
    have hrange_fin : (Set.range (histMap N t)).Finite := Set.finite_range _
    have hinter_S : histMap N t ⁻¹' S =
        ⋃ h ∈ hrange_fin.toFinset.filter (· ∈ S), {ω | histMap N t ω = h} := by ext ω; simp
    rw [hinter_S]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun h _ ↦ ?_
    have hinter : {ω | histMap N t ω = h} =
        ⋂ r : Fin (t + 1), arrivedShipments N r.1 ⁻¹' {h r} := by ext ω; simp [funext_iff, histMap]
    rw [hinter]
    refine MeasurableSet.iInter fun r ↦ ?_
    have hr_le : MeasurableSpace.comap (arrivedShipments N r.1) ⊤ ≤ shipmentFiltration N t :=
      le_iSup₂_of_le r.1 (Nat.le_of_lt_succ r.2) le_rfl
    exact hr_le _ ⟨{h r}, trivial, rfl⟩

private def ValidHistory (t : ℕ) (h : Fin (t + 1) → Finset ℕ) : Prop :=
  h ⟨0, Nat.zero_lt_succ t⟩ = ∅ ∧
    (∀ r : Fin (t + 1), h r ⊆ Finset.Icc 1 r.1) ∧
    (∀ r₁ r₂ : Fin (t + 1), r₁ ≤ r₂ → h r₁ ⊆ h r₂)

private lemma validHistory_of_histMap {N t : ℕ} (ht : t ≤ N) (ω : ShipmentSampleSpace N) :
    ValidHistory t (histMap N t ω) := by
  refine ⟨arrivedShipments_zero N ω, fun r ↦ ?_, fun _ _ hr ↦ arrivedShipments_mono hr ω⟩
  have hmin : min r.1 N = r.1 := Nat.min_eq_left (le_trans (Nat.le_of_lt_succ r.2) ht)
  simpa [histMap, hmin] using arrivedShipments_subset_Icc N r.1 ω

private def firstArrivalVal (t : ℕ) (h : Fin (t + 1) → Finset ℕ) (s : ℕ) : ℕ :=
  if hs : s ∈ h ⟨t, Nat.lt_succ_self t⟩ then
    (((Finset.univ : Finset (Fin (t + 1))).filter fun r ↦ s ∈ h r).min'
      ⟨⟨t, Nat.lt_succ_self t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩).1
  else 0

private lemma firstArrivalVal_mem {t : ℕ} {h : Fin (t + 1) → Finset ℕ} {s : ℕ}
    (hs : s ∈ h ⟨t, Nat.lt_succ_self t⟩) :
    ∃ m : Fin (t + 1), m.1 = firstArrivalVal t h s ∧ s ∈ h m ∧
      ∀ r : Fin (t + 1), s ∈ h r → m ≤ r := by
  set S := (Finset.univ : Finset (Fin (t + 1))).filter fun r ↦ s ∈ h r
  have hSne : S.Nonempty := ⟨⟨t, Nat.lt_succ_self t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  exact ⟨S.min' hSne, by simp [firstArrivalVal, hs, S],
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2,
    fun r hr ↦ Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩

private lemma firstArrivalVal_bounds {t : ℕ} {h : Fin (t + 1) → Finset ℕ}
    (hvalid : ValidHistory t h) {s : ℕ} (hs : s ∈ h ⟨t, Nat.lt_succ_self t⟩) :
    1 ≤ firstArrivalVal t h s ∧ s ≤ firstArrivalVal t h s ∧ firstArrivalVal t h s ≤ t := by
  rcases hvalid with ⟨h0, hsub, _⟩
  rcases firstArrivalVal_mem hs with ⟨m, hm_eq, hm_mem, _⟩
  have hm_pos : 1 ≤ m.1 := by
    by_contra hm0
    have hm_zero : m = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext (by change m.1 = 0; omega)
    rw [hm_zero, h0] at hm_mem; exact Finset.notMem_empty _ hm_mem
  have hsm : s ≤ m.1 := (Finset.mem_Icc.mp (hsub m hm_mem)).2
  have hmt : m.1 ≤ t := Nat.le_of_lt_succ m.2
  omega

private def coordHistSet (N t : ℕ) (h : Fin (t + 1) → Finset ℕ) (k : Fin N) :
    Set (Option (Fin N)) :=
  if k.1 + 1 ∈ h ⟨t, Nat.lt_succ_self t⟩ then
    if hm : 1 ≤ firstArrivalVal t h (k.1 + 1) ∧ firstArrivalVal t h (k.1 + 1) ≤ N then
      {some ⟨firstArrivalVal t h (k.1 + 1) - 1, by omega⟩}
    else ∅
  else notArrivedBySet N t k

private lemma coordHistSet_of_mem {N t : ℕ} (ht : t ≤ N) {h : Fin (t + 1) → Finset ℕ}
    (hvalid : ValidHistory t h) {k : Fin N} (hkt : k.1 + 1 ∈ h ⟨t, Nat.lt_succ_self t⟩) :
    ∃ idx : Fin N, idx.1 + 1 = firstArrivalVal t h (k.1 + 1) ∧ k.1 ≤ idx.1 ∧ idx.1 + 1 ≤ t ∧
      coordHistSet N t h k = {some idx} := by
  rcases firstArrivalVal_bounds hvalid hkt with ⟨h1, hsm, hmt⟩
  have hmN : 1 ≤ firstArrivalVal t h (k.1 + 1) ∧ firstArrivalVal t h (k.1 + 1) ≤ N :=
    ⟨h1, le_trans hmt ht⟩
  refine ⟨⟨firstArrivalVal t h (k.1 + 1) - 1, by omega⟩, ?_, ?_, ?_, ?_⟩
  · change (firstArrivalVal t h (k.1 + 1) - 1) + 1 = firstArrivalVal t h (k.1 + 1); omega
  · change k.1 ≤ firstArrivalVal t h (k.1 + 1) - 1; omega
  · change (firstArrivalVal t h (k.1 + 1) - 1) + 1 ≤ t; omega
  · unfold coordHistSet; rw [ite_eq_left hkt, dite_eq_left hmN]

private lemma histMap_atom_eq_pi {N t : ℕ} (ht : t ≤ N) {h : Fin (t + 1) → Finset ℕ}
    (hvalid : ValidHistory t h) :
    {ω : ShipmentSampleSpace N | histMap N t ω = h} = Set.pi Set.univ (coordHistSet N t h) := by
  have hsub := hvalid.2.1; have hmono := hvalid.2.2
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hω k
    by_cases hkt : k.1 + 1 ∈ h ⟨t, Nat.lt_succ_self t⟩
    · rcases coordHistSet_of_mem ht hvalid hkt with ⟨idx, hidx_eq, _, _, hset⟩
      rw [hset, Set.mem_singleton_iff]
      rcases firstArrivalVal_mem hkt with ⟨m, hm_eq, hm_mem, hm_min⟩
      have harr_m : k.1 + 1 ∈ arrivedShipments N m.1 ω := by
        have hEq : arrivedShipments N m.1 ω = h m := congrFun hω m
        rwa [hEq]
      rcases fin_mem_arrivedShipments_iff.mp harr_m with ⟨i, hωk, hki, him⟩
      have him_le : i.1 + 1 ≤ m.1 := by
        have hmin : min m.1 N = m.1 := Nat.min_eq_left (le_trans (Nat.le_of_lt_succ m.2) ht)
        omega
      let ri : Fin (t + 1) := ⟨i.1 + 1, by omega⟩
      have harr_i : k.1 + 1 ∈ arrivedShipments N ri.1 ω := by
        refine fin_mem_arrivedShipments_iff.mpr ⟨i, hωk, hki, ?_⟩
        have hmin : min (i.1 + 1) N = i.1 + 1 := Nat.min_eq_left (by omega)
        change i.1 + 1 ≤ min (i.1 + 1) N; omega
      have hri_mem : k.1 + 1 ∈ h ri := by
        have hEq : arrivedShipments N ri.1 ω = h ri := congrFun hω ri
        rwa [← hEq]
      have hm_le_i : m.1 ≤ i.1 + 1 := hm_min ri hri_mem
      have hi_idx : i = idx := Fin.ext (by omega)
      exact hi_idx ▸ hωk
    · unfold coordHistSet; rw [ite_eq_right hkt]
      intro i hωk ⟨hki, hit⟩
      have hEq : arrivedShipments N t ω = h ⟨t, Nat.lt_succ_self t⟩ :=
        congrFun hω ⟨t, Nat.lt_succ_self t⟩
      exact hkt (hEq ▸ fin_mem_arrivedShipments_iff.mpr ⟨i, hωk, hki, hit⟩)
  · intro hω; ext r s; simp only [histMap]
    by_cases hsN : 1 ≤ s ∧ s ≤ N
    · let k : Fin N := ⟨s - 1, by omega⟩
      have hsk : s = k.1 + 1 := by change s = (s - 1) + 1; omega
      rw [hsk]; have hωk := hω k
      by_cases hkt : k.1 + 1 ∈ h ⟨t, Nat.lt_succ_self t⟩
      · rcases coordHistSet_of_mem ht hvalid hkt with ⟨idx, hidx_eq, hki, _, hset⟩
        rw [hset, Set.mem_singleton_iff] at hωk
        rcases firstArrivalVal_mem hkt with ⟨m, hm_eq, hm_mem, hm_min⟩
        have hmin_r : min r.1 N = r.1 := Nat.min_eq_left (le_trans (Nat.le_of_lt_succ r.2) ht)
        refine ⟨fun harr ↦ ?_, fun hhr ↦ ?_⟩
        · rcases fin_mem_arrivedShipments_iff.mp harr with ⟨i, hωki, _, hir⟩
          rw [hωk, Option.some.injEq] at hωki; subst hωki
          have hmr : m ≤ r := by change m.1 ≤ r.1; omega
          exact hmono m r hmr hm_mem
        · have hmr : m.1 ≤ r.1 := hm_min r hhr
          exact fin_mem_arrivedShipments_iff.mpr ⟨idx, hωk, hki, by omega⟩
      · unfold coordHistSet at hωk; rw [ite_eq_right hkt] at hωk
        refine ⟨fun harr ↦ ?_, fun hhr ↦
          False.elim (hkt (hmono r ⟨t, Nat.lt_succ_self t⟩ (Nat.le_of_lt_succ r.2) hhr))⟩
        rcases fin_mem_arrivedShipments_iff.mp harr with ⟨i, hωki, hki, hir⟩
        exact False.elim
          (hωk i hωki ⟨hki, le_trans hir (min_le_min_right N (Nat.le_of_lt_succ r.2))⟩)
    · refine ⟨fun harr ↦ ?_, fun hhr ↦ ?_⟩
      · have hb := Finset.mem_Icc.mp (arrivedShipments_subset_Icc N r.1 ω harr)
        exact False.elim (hsN ⟨hb.1, le_trans hb.2 (Nat.min_le_right _ _)⟩)
      · have hb := Finset.mem_Icc.mp (hsub r hhr)
        exact False.elim (hsN ⟨hb.1, le_trans hb.2 (le_trans (Nat.le_of_lt_succ r.2) ht)⟩)

private def coordNextSet (N t : ℕ) (ht : t < N) (h : Fin (t + 1) → Finset ℕ) (J' : Finset ℕ)
    (k : Fin N) : Set (Option (Fin N)) :=
  if k.1 + 1 ∈ h ⟨t, Nat.lt_succ_self t⟩ then coordHistSet N t h k
  else if k.1 + 1 ∈ J' then {some ⟨t, ht⟩}
  else notArrivedBySet N (t + 1) k

private lemma histMap_atom_inter_succ_eq_pi {N t : ℕ} (ht : t < N)
    {h : Fin (t + 1) → Finset ℕ} (hvalid : ValidHistory t h)
    {J' : Finset ℕ} (hJJ' : h ⟨t, Nat.lt_succ_self t⟩ ⊆ J')
    (hJ'sub : J' ⊆ Finset.Icc 1 (t + 1)) :
    ({ω : ShipmentSampleSpace N | histMap N t ω = h} ∩
      {ω | arrivedShipments N (t + 1) ω = J'}) =
      Set.pi Set.univ (coordNextSet N t ht h J') := by
  have ht_le : t ≤ N := ht.le; have ht1_le : t + 1 ≤ N := ht
  have hmin_t : min t N = t := Nat.min_eq_left ht_le
  have hmin_t1 : min (t + 1) N = t + 1 := Nat.min_eq_left ht1_le
  rw [histMap_atom_eq_pi ht_le hvalid]
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hωhist, hωJ'⟩ k
    unfold coordNextSet; split_ifs with hkt hkJ'
    · exact hωhist k
    · have hk_not_t : ∀ i : Fin N, ω k = some i → ¬ (k.1 ≤ i.1 ∧ i.1 + 1 ≤ min t N) := by
        have := hωhist k; simpa [coordHistSet, hkt, notArrivedBySet] using this
      rcases fin_mem_arrivedShipments_iff.mp (hωJ' ▸ hkJ') with ⟨i, hωk, hki, hit1⟩
      have hnot : ¬ (i.1 + 1 ≤ t) := fun hle ↦ hk_not_t i hωk ⟨hki, by omega⟩
      have hi_eq : i = ⟨t, ht⟩ := Fin.ext (by change i.1 = t; omega)
      simpa [hi_eq] using hωk
    · exact fun i hωk ⟨hki, hit1⟩ ↦
        hkJ' (hωJ' ▸ fin_mem_arrivedShipments_iff.mpr ⟨i, hωk, hki, hit1⟩)
  · intro hω
    have hωhist : ∀ k : Fin N, ω k ∈ coordHistSet N t h k := by
      intro k; have hk := hω k; unfold coordNextSet at hk
      split_ifs at hk with hkt hkJ'
      · exact hk
      · rw [Set.mem_singleton_iff] at hk; unfold coordHistSet; rw [ite_eq_right hkt]
        intro i hωk ⟨_, hit⟩
        rw [hk, Option.some.injEq] at hωk; subst hωk
        have hit' : t + 1 ≤ min t N := hit
        omega
      · unfold coordHistSet; rw [ite_eq_right hkt]
        exact fun i hωk ⟨hki, hit⟩ ↦
          hk i hωk ⟨hki, le_trans hit (min_le_min_right N (Nat.le_succ t))⟩
    refine ⟨hωhist, ?_⟩
    have hhist_eq : histMap N t ω = h := by
      have hmem : ω ∈ Set.pi Set.univ (coordHistSet N t h) := fun k _ ↦ hωhist k
      rwa [← histMap_atom_eq_pi ht_le hvalid] at hmem
    have hJt : arrivedShipments N t ω = h ⟨t, Nat.lt_succ_self t⟩ :=
      congrFun hhist_eq ⟨t, Nat.lt_succ_self t⟩
    ext s
    by_cases hsN : 1 ≤ s ∧ s ≤ N
    · let k : Fin N := ⟨s - 1, by omega⟩
      have hsk : s = k.1 + 1 := by change s = (s - 1) + 1; omega
      rw [hsk]; have hk := hω k; unfold coordNextSet at hk
      split_ifs at hk with hkt hkJ'
      · exact ⟨fun _ ↦ hJJ' hkt, fun _ ↦ arrivedShipments_mono (Nat.le_succ t) ω (hJt.symm ▸ hkt)⟩
      · rw [Set.mem_singleton_iff] at hk
        refine ⟨fun _ ↦ hkJ', fun _ ↦ ?_⟩
        have hk_le_t : k.1 ≤ t := by
          have hb := Finset.mem_Icc.mp (hJ'sub hkJ'); change s - 1 ≤ t; omega
        exact fin_mem_arrivedShipments_iff.mpr ⟨⟨t, ht⟩, hk, hk_le_t,
          by change t + 1 ≤ min (t + 1) N; omega⟩
      · exact ⟨fun harr ↦ by
            rcases fin_mem_arrivedShipments_iff.mp harr with ⟨i, hωk, hki, hit1⟩
            exact False.elim (hk i hωk ⟨hki, hit1⟩),
          fun hmem ↦ False.elim (hkJ' hmem)⟩
    · refine ⟨fun harr ↦ ?_, fun hmem ↦ ?_⟩
      · have hb := Finset.mem_Icc.mp (arrivedShipments_subset_Icc N (t + 1) ω harr)
        exact False.elim (hsN ⟨hb.1, le_trans hb.2 (Nat.min_le_right _ _)⟩)
      · have hb := Finset.mem_Icc.mp (hJ'sub hmem)
        exact False.elim (hsN ⟨hb.1, le_trans hb.2 ht1_le⟩)

private lemma prod_fin_ite_eq_prod_subset {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (g : ℕ → ℝ) :
    (∏ k : Fin N, if k.1 + 1 ∈ S then g (k.1 + 1) else 1) = ∏ s ∈ S, g s := by
  classical
  rw [← Finset.prod_filter]; symm
  refine Finset.prod_bij (fun s hs ↦ (⟨s - 1, ?_⟩ : Fin N)) ?_ ?_ ?_ ?_
  · have hb := Finset.mem_Icc.mp (hS hs); omega
  · intro s hs
    have hb := Finset.mem_Icc.mp (hS hs)
    have hsk : (⟨s - 1, by omega⟩ : Fin N).1 + 1 = s := by change (s - 1) + 1 = s; omega
    simp [Finset.mem_filter, hsk, hs]
  · intro s₁ hs₁ s₂ hs₂ heq
    have hb₁ := Finset.mem_Icc.mp (hS hs₁); have hb₂ := Finset.mem_Icc.mp (hS hs₂)
    have hval : s₁ - 1 = s₂ - 1 := congrArg Fin.val heq
    omega
  · intro k hk; rw [Finset.mem_filter] at hk; exact ⟨k.1 + 1, hk.2, Fin.ext (by simp)⟩
  · intro s hs
    have hb := Finset.mem_Icc.mp (hS hs)
    have hsk : (⟨s - 1, by omega⟩ : Fin N).1 + 1 = s := by change (s - 1) + 1 = s; omega
    rw [hsk]

private lemma atom_markov_factorization {N t : ℕ} (ht : t < N) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (h : Fin (t + 1) → Finset ℕ) {J' : Finset ℕ} (hJ'sub : J' ⊆ Finset.Icc 1 (t + 1)) :
    (shipmentMeasure N α hα).real
        ({ω | histMap N t ω = h} ∩ {ω | arrivedShipments N (t + 1) ω = J'}) =
      shipmentTransitionProb α t J' (h ⟨t, Nat.lt_succ_self t⟩) *
        (shipmentMeasure N α hα).real {ω | histMap N t ω = h} := by
  classical
  set J := h ⟨t, Nat.lt_succ_self t⟩
  by_cases hvalid : ValidHistory t h
  · by_cases hJJ' : J ⊆ J'
    · rw [histMap_atom_inter_succ_eq_pi ht hvalid hJJ' hJ'sub,
        histMap_atom_eq_pi ht.le hvalid,
        shipmentMeasure_real_pi, shipmentMeasure_real_pi,
        shipmentTransitionProb, ite_eq_left ⟨hJJ', hJ'sub⟩]
      have hfactor_k : ∀ k : Fin N,
          ∑ o ∈ Finset.univ.filter (· ∈ coordNextSet N t ht h J' k), coordArrivalWeight N α k o =
            (if k.1 + 1 ∈ J' \ J then α (k.1 + 1)
             else if k.1 + 1 ∈ Finset.Icc 1 (t + 1) \ J' then 1 - α (k.1 + 1)
             else 1) *
            ∑ o ∈ Finset.univ.filter (· ∈ coordHistSet N t h k), coordArrivalWeight N α k o := by
        intro k
        by_cases hkt : k.1 + 1 ∈ J
        · have h1 : k.1 + 1 ∉ J' \ J := by simp [hkt]
          have h2 : k.1 + 1 ∉ Finset.Icc 1 (t + 1) \ J' := by simp [hJJ' hkt]
          have hset : coordNextSet N t ht h J' k = coordHistSet N t h k := by
            simp [coordNextSet, J, hkt]
          rw [hset, ite_eq_right h1, ite_eq_right h2, one_mul]
        · have hhist_set : coordHistSet N t h k = notArrivedBySet N t k := by
            simp [coordHistSet, J, hkt]
          rw [hhist_set, sum_notArrivedBySet_eq ht.le α k]
          by_cases hkJ' : k.1 + 1 ∈ J'
          · have hmem_diff : k.1 + 1 ∈ J' \ J := Finset.mem_sdiff.mpr ⟨hkJ', hkt⟩
            have hnext_set : coordNextSet N t ht h J' k = {some ⟨t, ht⟩} := by
              simp [coordNextSet, J, hkt, hkJ']
            have hk_le_t : k.1 ≤ t := by
              have hb := Finset.mem_Icc.mp (hJ'sub hkJ'); omega
            rw [ite_eq_left hmem_diff,
              sum_singleton_some_eq α k ⟨t, ht⟩ hk_le_t hnext_set]
            change α (k.1 + 1) * (1 - α (k.1 + 1)) ^ (t - k.1) = _
            by_cases hk_le_t1 : k.1 + 1 ≤ t
            · rw [ite_eq_left hk_le_t1]
            · rw [ite_eq_right hk_le_t1]
              have hexp : t - k.1 = 0 := by omega
              rw [hexp, pow_zero, mul_one]
          · have hnot_diff : k.1 + 1 ∉ J' \ J := by simp [hkJ']
            have hnext_set : coordNextSet N t ht h J' k = notArrivedBySet N (t + 1) k := by
              simp [coordNextSet, J, hkt, hkJ']
            rw [hnext_set, sum_notArrivedBySet_eq (Nat.succ_le_of_lt ht) α k,
              ite_eq_right hnot_diff]
            by_cases hk_le_t1 : k.1 + 1 ≤ t + 1
            · have hmem_c : k.1 + 1 ∈ Finset.Icc 1 (t + 1) \ J' :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk_le_t1⟩, hkJ'⟩
              rw [ite_eq_left hmem_c, ite_eq_left hk_le_t1]
              by_cases hk_le_t : k.1 + 1 ≤ t
              · rw [ite_eq_left hk_le_t]
                have hexp : t + 1 - k.1 = (t - k.1) + 1 := by omega
                rw [hexp, pow_succ']
              · rw [ite_eq_right hk_le_t]
                have hexp : t + 1 - k.1 = 1 := by omega
                rw [hexp, pow_one, mul_one]
            · have hnot_c : k.1 + 1 ∉ Finset.Icc 1 (t + 1) \ J' := by
                simp [Finset.mem_Icc, hk_le_t1]
              have hk_not_t : ¬ (k.1 + 1 ≤ t) := by omega
              rw [ite_eq_right hnot_c, ite_eq_right hk_le_t1, ite_eq_right hk_not_t, mul_one]
      simp_rw [hfactor_k, Finset.prod_mul_distrib]
      congr 1
      have hprod_split :
          (∏ k : Fin N,
            if k.1 + 1 ∈ J' \ J then α (k.1 + 1)
            else if k.1 + 1 ∈ Finset.Icc 1 (t + 1) \ J' then 1 - α (k.1 + 1)
            else 1) =
          (∏ k : Fin N, if k.1 + 1 ∈ J' \ J then α (k.1 + 1) else 1) *
          (∏ k : Fin N, if k.1 + 1 ∈ Finset.Icc 1 (t + 1) \ J' then 1 - α (k.1 + 1) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases h1 : k.1 + 1 ∈ J' \ J
        · have h2 : k.1 + 1 ∉ Finset.Icc 1 (t + 1) \ J' := fun hc ↦
            (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp h1).1
          simp [h1, h2]
        · simp [h1]
      rw [hprod_split]
      have hsub1 : J' \ J ⊆ Finset.Icc 1 N :=
        (Finset.sdiff_subset.trans hJ'sub).trans (Finset.Icc_subset_Icc_right ht)
      have hsub2 : Finset.Icc 1 (t + 1) \ J' ⊆ Finset.Icc 1 N :=
        Finset.sdiff_subset.trans (Finset.Icc_subset_Icc_right ht)
      rw [prod_fin_ite_eq_prod_subset (J' \ J) hsub1 α,
        prod_fin_ite_eq_prod_subset (Finset.Icc 1 (t + 1) \ J') hsub2 (fun s ↦ 1 - α s)]
    · have htrans : ¬ (J ⊆ J' ∧ J' ⊆ Finset.Icc 1 (t + 1)) := fun hc ↦ hJJ' hc.1
      rw [shipmentTransitionProb, ite_eq_right htrans, zero_mul]
      have hemp : ({ω : ShipmentSampleSpace N | histMap N t ω = h} ∩
          {ω | arrivedShipments N (t + 1) ω = J'}) = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hωhist, hωJ'⟩; apply hJJ'
        have hJt : arrivedShipments N t ω = J := congrFun hωhist ⟨t, Nat.lt_succ_self t⟩
        exact hJt ▸ hωJ' ▸ arrivedShipments_mono (Nat.le_succ t) ω
      simp [hemp]
  · have hemp : {ω : ShipmentSampleSpace N | histMap N t ω = h} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hω ↦ hvalid (hω ▸ validHistory_of_histMap ht.le ω)
    simp [hemp]

/-- Markov property of `arrivedShipments` with respect to `shipmentFiltration`: for every
non-terminal period $t \in \mathcal{T}^*$, states $J \subseteq \{1, \ldots, t\}$ and
$J' \subseteq \{1, \ldots, t + 1\}$, and $\mathcal{F}_t$-measurable event $E$,
$\mathbb{P}(E \cap \{\mathcal{X}_t = J, \mathcal{X}_{t+1} = J'\}) =
\rho_{t+1}(J' \mid J) \, \mathbb{P}(E \cap \{\mathcal{X}_t = J\})$. -/
theorem shipmentMeasure_real_inter_arrivedShipments_succ {N t : ℕ}
    (ht : t ∈ nonTerminalPeriods N) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    {J J' : Finset ℕ} (hJ : J ∈ (Finset.Icc 1 t).powerset)
    (hJ' : J' ∈ (Finset.Icc 1 (t + 1)).powerset)
    {E : Set (ShipmentSampleSpace N)}
    (hE : MeasurableSet[shipmentFiltration N t] E) :
    (shipmentMeasure N α hα).real
        (E ∩ {ω | arrivedShipments N t ω = J ∧ arrivedShipments N (t + 1) ω = J'}) =
      shipmentTransitionProb α t J' J *
        (shipmentMeasure N α hα).real (E ∩ {ω | arrivedShipments N t ω = J}) := by
  classical
  have hJ'sub : J' ⊆ Finset.Icc 1 (t + 1) := Finset.mem_powerset.mp hJ'
  rcases mem_nonTerminalPeriods_iff.mp ht with ⟨_, htN⟩
  rw [shipmentFiltration_eq_comap_histMap] at hE
  rcases hE with ⟨S, _, rfl⟩
  let HUniv : Finset (Fin (t + 1) → Finset ℕ) :=
    Fintype.piFinset fun r ↦ (Finset.Icc 1 r.1).powerset
  set H := HUniv.filter fun h ↦ h ∈ S ∧ h ⟨t, Nat.lt_succ_self t⟩ = J
  have hmem_HUniv : ∀ ω : ShipmentSampleSpace N, histMap N t ω ∈ HUniv := fun ω ↦ by
    rw [Fintype.mem_piFinset]
    intro r
    exact Finset.mem_powerset.mpr ((validHistory_of_histMap htN.le ω).2.1 r)
  have hRHS_eq : histMap N t ⁻¹' S ∩ {ω | arrivedShipments N t ω = J} =
      ⋃ h ∈ H, {ω | histMap N t ω = h} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, H,
      Finset.mem_filter]
    refine ⟨fun ⟨hS, hJt⟩ ↦ ⟨histMap N t ω, ⟨?_, hS, hJt⟩, rfl⟩,
      fun ⟨_, ⟨_, hS, hJt⟩, rfl⟩ ↦ ⟨hS, hJt⟩⟩
    rw [Fintype.mem_piFinset]
    intro r
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ r.2) with hrt | hrt
    · have hr_eq : r = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hrt
      simpa [hr_eq, histMap, hJt] using hJ
    · exact Finset.mem_powerset.mpr ((validHistory_of_histMap htN.le ω).2.1 r)
  have hLHS_eq : histMap N t ⁻¹' S ∩
      {ω | arrivedShipments N t ω = J ∧ arrivedShipments N (t + 1) ω = J'} =
      ⋃ h ∈ H, ({ω | histMap N t ω = h} ∩ {ω | arrivedShipments N (t + 1) ω = J'}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, H,
      Finset.mem_filter]
    exact ⟨fun ⟨hS, hJt, hJ't⟩ ↦ ⟨histMap N t ω, ⟨hmem_HUniv ω, hS, hJt⟩, rfl, hJ't⟩,
      fun ⟨_, ⟨_, hS, hJt⟩, rfl, hJ't⟩ ↦ ⟨hS, hJt, hJ't⟩⟩
  have hdisj_R : Set.PairwiseDisjoint (H : Set (Fin (t + 1) → Finset ℕ))
      (fun h ↦ {ω : ShipmentSampleSpace N | histMap N t ω = h}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisj_L : Set.PairwiseDisjoint (H : Set (Fin (t + 1) → Finset ℕ))
      (fun h ↦ {ω : ShipmentSampleSpace N | histMap N t ω = h} ∩
        {ω | arrivedShipments N (t + 1) ω = J'}) :=
    fun _ hh₁ _ hh₂ hne ↦ (hdisj_R hh₁ hh₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_R : ∀ h ∈ H, MeasurableSet {ω : ShipmentSampleSpace N | histMap N t ω = h} :=
    fun _ _ ↦ (Set.to_countable _).measurableSet
  have hmeas_L : ∀ h ∈ H, MeasurableSet
      ({ω : ShipmentSampleSpace N | histMap N t ω = h} ∩
        {ω | arrivedShipments N (t + 1) ω = J'}) :=
    fun _ _ ↦ (Set.to_countable _).measurableSet
  rw [hLHS_eq, hRHS_eq, measureReal_biUnion_finset hdisj_L hmeas_L,
    measureReal_biUnion_finset hdisj_R hmeas_R, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h hh ↦ by
    rw [atom_markov_factorization htN hα h hJ'sub, (Finset.mem_filter.mp hh).2.2]

/-! ### Section 4: Figure 1 Transitions ($N = 3$) and Deterministic Specialization ($\alpha = 1$) -/

/-- Under a strictly interior constant reliability parameter $\alpha_0 \in (0, 1)$, a state $J$ at
period $t \in \mathcal{T}$ has strictly positive probability if and only if
$J \subseteq \{1, \ldots, t\}$. -/
theorem shipmentMeasure_real_arrivedShipments_pos_iff {N t : ℕ} (ht : t ∈ timePeriods N)
    {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1)
    (hα : ∀ s ∈ timePeriods N, (fun _ ↦ α₀) s ∈ Set.Icc 0 1) (J : Finset ℕ) :
    0 < (shipmentMeasure N (fun _ ↦ α₀) hα).real {ω | arrivedShipments N t ω = J} ↔
      J ⊆ Finset.Icc 1 t := by
  classical
  rcases mem_timePeriods_iff.mp ht with ⟨_, htN⟩
  rcases hα₀ with ⟨hα0_pos, hα0_lt1⟩
  refine ⟨fun hpos ↦ ?_, fun hJ ↦ ?_⟩
  · rcases nonempty_of_measureReal_ne_zero hpos.ne' with ⟨ω, hω⟩
    exact hω ▸ arrivedShipments_subset_Icc_of_mem_timePeriods ht ω
  · let C : Fin N → Set (Option (Fin N)) := fun k ↦
      if k.1 + 1 ∈ J then {some k} else notArrivedBySet N t k
    have hpi_sub :
        Set.pi Set.univ C ⊆ {ω : ShipmentSampleSpace N | arrivedShipments N t ω = J} := by
      intro ω hω; ext s
      by_cases hsN : 1 ≤ s ∧ s ≤ N
      · let k : Fin N := ⟨s - 1, by omega⟩
        have hsk : s = k.1 + 1 := by change s = (s - 1) + 1; omega
        rw [hsk]; have hk := hω k (Set.mem_univ k); simp only [C] at hk
        split_ifs at hk with hkJ
        · rw [Set.mem_singleton_iff] at hk
          refine ⟨fun _ ↦ hkJ, fun _ ↦ ?_⟩
          have hkt : k.1 + 1 ≤ t := (Finset.mem_Icc.mp (hJ hkJ)).2
          have hmin : min t N = t := Nat.min_eq_left htN
          exact fin_mem_arrivedShipments_iff.mpr ⟨k, hk, le_rfl, by omega⟩
        · exact ⟨fun harr ↦ by
              rcases fin_mem_arrivedShipments_iff.mp harr with ⟨i, hωk, hki, hit⟩
              exact False.elim (hk i hωk ⟨hki, hit⟩),
            fun hmem ↦ False.elim (hkJ hmem)⟩
      · refine ⟨fun harr ↦ ?_, fun hmem ↦ ?_⟩
        · have hb := Finset.mem_Icc.mp (arrivedShipments_subset_Icc_of_mem_timePeriods ht ω harr)
          exact False.elim (hsN ⟨hb.1, le_trans hb.2 htN⟩)
        · have hb := Finset.mem_Icc.mp (hJ hmem)
          exact False.elim (hsN ⟨hb.1, le_trans hb.2 htN⟩)
    have hpi_pos : 0 < (shipmentMeasure N (fun _ ↦ α₀) hα).real (Set.pi Set.univ C) := by
      rw [shipmentMeasure_real_pi]
      refine Finset.prod_pos fun k _ ↦ ?_
      by_cases hkJ : k.1 + 1 ∈ J
      · rw [sum_singleton_some_eq (fun _ ↦ α₀) k k le_rfl (by simp [C, hkJ])]
        simpa using hα0_pos
      · have hCk : C k = notArrivedBySet N t k := by simp [C, hkJ]
        rw [hCk, sum_notArrivedBySet_eq htN (fun _ ↦ α₀) k]
        split_ifs
        · exact pow_pos (sub_pos.mpr hα0_lt1) _
        · exact zero_lt_one
    exact lt_of_lt_of_le hpi_pos (measureReal_mono hpi_sub)

/-- In the three-period scenario $\mathcal{T} = \{1, 2, 3\}$ with $\alpha_0 \in (0, 1)$, the states
$J' \subseteq \{1, 2, 3\}$ with positive transition probability from state $\{2\}$ (bit array
$010$) at period $t = 2$ are precisely $\{2\}$, $\{1, 2\}$, $\{2, 3\}$, and $\{1, 2, 3\}$ (bit
arrays $010$, $011$, $110$, and $111$). -/
theorem figureOneBlueTransitions {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1) :
    ((Finset.Icc 1 3).powerset.filter fun J' ↦
        0 < shipmentTransitionProb (fun _ ↦ α₀) 2 J' {2}) =
      ({({2} : Finset ℕ), {1, 2}, {2, 3}, {1, 2, 3}} : Finset (Finset ℕ)) := by
  rcases hα₀ with ⟨h0, h1⟩
  have h1m : 0 < 1 - α₀ := sub_pos.mpr h1
  have hpow : (Finset.Icc 1 3).powerset =
      ({∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} : Finset (Finset ℕ)) := by decide
  rw [hpow]; ext J'
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, shipmentTransitionProb]
  constructor
  · rintro ⟨hmem, hpos⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rw [ite_eq_right (by decide)] at hpos; exact lt_irrefl 0 hpos
    · exfalso; rw [ite_eq_right (by decide)] at hpos; exact lt_irrefl 0 hpos
    · left; rfl
    · exfalso; rw [ite_eq_right (by decide)] at hpos; exact lt_irrefl 0 hpos
    · right; left; rfl
    · exfalso; rw [ite_eq_right (by decide)] at hpos; exact lt_irrefl 0 hpos
    · right; right; left; rfl
    · right; right; right; rfl
  · intro hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by
        rw [ite_eq_left ⟨by decide, by decide⟩]
        exact mul_pos (Finset.prod_pos fun _ _ ↦ h0) (Finset.prod_pos fun _ _ ↦ h1m)⟩

/-- In the deterministic regime $\alpha_s = 1$ for all $s \in \mathcal{T}$, the transition kernel
at any non-terminal period $t \in \mathcal{T}^*$ from $\{1, \ldots, t\}$ concentrates on
$\{1, \ldots, t + 1\}$. -/
theorem shipmentTransitionProb_deterministic {N t : ℕ} (ht : t ∈ nonTerminalPeriods N)
    {α : ℕ → ℝ} (hα1 : ∀ s ∈ timePeriods N, α s = 1) (J' : Finset ℕ) :
    shipmentTransitionProb α t J' (Finset.Icc 1 t) =
      if J' = Finset.Icc 1 (t + 1) then 1 else 0 := by
  rcases mem_nonTerminalPeriods_iff.mp ht with ⟨_, htN⟩
  by_cases hJ' : J' = Finset.Icc 1 (t + 1)
  · subst hJ'; simp only [↓reduceIte]
    rw [shipmentTransitionProb,
      ite_eq_left ⟨Finset.Icc_subset_Icc_right (Nat.le_succ t), fun _ hx ↦ hx⟩]
    have hsdiff_self : Finset.Icc 1 (t + 1) \ Finset.Icc 1 (t + 1) = ∅ := sdiff_self
    rw [hsdiff_self, Finset.prod_empty, mul_one]
    refine Finset.prod_eq_one fun s hs ↦ ?_
    have hb := Finset.mem_Icc.mp (Finset.sdiff_subset hs)
    exact hα1 s (mem_timePeriods_iff.mpr ⟨hb.1, le_trans hb.2 htN⟩)
  · rw [ite_eq_right hJ', shipmentTransitionProb]
    split_ifs with hcond
    · have hne_sdiff : (Finset.Icc 1 (t + 1) \ J').Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦ hJ' (Finset.Subset.antisymm hcond.2 hsub)
      rcases hne_sdiff with ⟨s₀, hs₀⟩
      have hb := Finset.mem_Icc.mp (Finset.sdiff_subset hs₀)
      have hs₀_mem : s₀ ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨hb.1, le_trans hb.2 htN⟩
      have hzero : ∏ s ∈ Finset.Icc 1 (t + 1) \ J', (1 - α s) = 0 :=
        Finset.prod_eq_zero hs₀ (by simp [hα1 s₀ hs₀_mem])
      rw [hzero, mul_zero]
    · rfl

/-- In the deterministic regime $\alpha_s = 1$ for all $s \in \mathcal{T}$, at every period
$t \in \mathcal{T}$ the cumulative arrived-shipment set equals $\{1, \ldots, t\}$ with probability
$1$. -/
theorem shipmentMeasure_real_deterministic_eq_one {N t : ℕ} (ht : t ∈ timePeriods N)
    {α : ℕ → ℝ} (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (hα1 : ∀ s ∈ timePeriods N, α s = 1) :
    (shipmentMeasure N α hα).real {ω | arrivedShipments N t ω = Finset.Icc 1 t} = 1 := by
  classical
  rcases mem_timePeriods_iff.mp ht with ⟨_, htN⟩
  let ω₀ : ShipmentSampleSpace N := fun k ↦ some k
  have hω₀_arr : arrivedShipments N t ω₀ = Finset.Icc 1 t := by
    ext s; rw [Finset.mem_Icc]
    refine ⟨fun hs ↦ Finset.mem_Icc.mp (arrivedShipments_subset_Icc_of_mem_timePeriods ht ω₀ hs),
      fun ⟨hs1, hst⟩ ↦ ?_⟩
    let k : Fin N := ⟨s - 1, by omega⟩
    have hsk : s = k.1 + 1 := by change s = (s - 1) + 1; omega
    have hk_le : k.1 + 1 ≤ min t N := by
      have hmin : min t N = t := Nat.min_eq_left htN
      rw [← hsk, hmin]; exact hst
    exact mem_arrivedShipments_iff.mpr ⟨k, k, rfl, le_rfl, hk_le, hsk⟩
  have hω₀_wt : sampleWeight N α ω₀ = 1 :=
    Finset.prod_eq_one fun k _ ↦ by
      simp only [ω₀, coordArrivalWeight, paperArrivalProb_of_le _ le_rfl, Nat.sub_self, pow_zero,
        mul_one]
      exact hα1 (k.1 + 1) (mem_timePeriods_fin N k)
  have hge : 1 ≤ (shipmentMeasure N α hα).real {ω | arrivedShipments N t ω = Finset.Icc 1 t} := by
    have hsub : ({ω₀} : Set (ShipmentSampleSpace N)) ⊆
        {ω | arrivedShipments N t ω = Finset.Icc 1 t} := fun ω hω ↦ by
      rw [Set.mem_singleton_iff.mp hω]; exact hω₀_arr
    calc
      (1 : ℝ) = (shipmentMeasure N α hα).real {ω₀} := by
        rw [shipmentMeasure_real_eq_sum]
        have hflt : Finset.univ.filter (· ∈ ({ω₀} : Set (ShipmentSampleSpace N))) = {ω₀} := by
          ext ω; simp
        rw [hflt, Finset.sum_singleton]
        exact hω₀_wt.symm.trans (sampleWeight_eq_prod N α ω₀).symm
      _ ≤ (shipmentMeasure N α hα).real {ω | arrivedShipments N t ω = Finset.Icc 1 t} :=
        measureReal_mono hsub
  have hle : (shipmentMeasure N α hα).real {ω | arrivedShipments N t ω = Finset.Icc 1 t} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  exact le_antisymm hle hge

end Papers.arxiv_1907_06701
