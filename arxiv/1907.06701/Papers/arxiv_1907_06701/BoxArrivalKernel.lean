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

public import Papers.arxiv_1907_06701.ArrivalProcess

/-!
# Box-Level State Space, Pushed-Forward Arrival Kernel, and Markov Factorization

This module formalizes the mapping from arrived-shipment index sets $J \subseteq \{1, \ldots, t\}$
to cumulative available physical box sets $\mathcal{X}_t = \bigcup_{s \in J} \mathcal{B}_s$, the
state bijection under pairwise disjoint nonempty shipments $\mathcal{B}_1, \ldots, \mathcal{B}_N$,
the pushed-forward box transition kernel $\rho_{t+1}(\overline{b} \mid \mathcal{X}_t)$, the
invariance of transition expectations between realizable box states and the full powerset of
$\overline{\mathcal{B}}_{t+1}$, the box-level natural-filtration Markov factorization theorem on
`(ShipmentSampleSpace N, shipmentMeasure)`, and the deterministic $\alpha = 1$ box-arrival law for
`arXiv:1907.06701v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_06701.boxesOfShipments`,
  `Papers.arxiv_1907_06701.cumulativeScheduledBoxes`,
  `Papers.arxiv_1907_06701.candidateBoxStates`, and
  `Papers.arxiv_1907_06701.arrivedBoxes`: cumulative physical box sets, the scheduled universe
  $\overline{\mathcal{B}}_t = \bigcup_{s=1}^t \mathcal{B}_s$, the realizable box-state space, and
  the adapted box-availability process $\mathcal{X}_t(\omega)$ on `ShipmentSampleSpace N`.
* `Papers.arxiv_1907_06701.AreDisjointNonemptyShipments`,
  `Papers.arxiv_1907_06701.boxesOfShipments_eq_iff`,
  `Papers.arxiv_1907_06701.boxesOfShipments_injOn`, and
  `Papers.arxiv_1907_06701.boxesOfShipments_eq_empty_iff`: pairwise disjointness and nonemptiness
  of scheduled shipments $\mathcal{B}_1, \ldots, \mathcal{B}_N$, yielding a bijection between
  arrived-shipment bit arrays and realizable physical box sets.
* `Papers.arxiv_1907_06701.boxTransitionProb`,
  `Papers.arxiv_1907_06701.sum_boxTransitionProb_eq_one`,
  `Papers.arxiv_1907_06701.sum_boxTransitionProb_mul_eq_powerset`,
  `Papers.arxiv_1907_06701.boxTransitionProb_boxesOfShipments`, and
  `Papers.arxiv_1907_06701.sum_boxTransitionProb_mul_boxesOfShipments`: the pushed-forward box
  transition kernel $\rho_{t+1}(Y \mid X)$, its normalization, equivalence of transition sums over
  `candidateBoxStates` and `(cumulativeScheduledBoxes).powerset`, and exact agreement with
  `shipmentTransitionProb` under disjoint nonempty shipments.
* `Papers.arxiv_1907_06701.shipmentMeasure_real_arrivedBoxes_one`,
  `Papers.arxiv_1907_06701.shipmentMeasure_real_inter_arrivedBoxes_succ`,
  `Papers.arxiv_1907_06701.shipmentMeasure_real_inter_arrivedBoxes_succ_all`,
  `Papers.arxiv_1907_06701.shipmentMeasure_real_arrivedBoxes_pos_iff`,
  `Papers.arxiv_1907_06701.shipmentMeasure_real_arrivedBoxes_deterministic_eq_one`, and
  `Papers.arxiv_1907_06701.boxTransitionProb_deterministic`: the initial box distribution at
  $t = 1$, the box-level Markov factorization theorem with respect to `shipmentFiltration`, the
  support characterization, and the deterministic $\alpha = 1$ box-arrival specialization.

## Source correspondence

* Section  (`ms.tex`, lines 101--172):
  - Cumulative scheduled boxes $\overline{\mathcal{B}}_t = \bigcup_{s=1}^t \mathcal{B}_s$ and
    available box state $\mathcal{X}_t$: `boxesOfShipments`, `cumulativeScheduledBoxes`,
    `candidateBoxStates`, `arrivedBoxes`.
  - Bit-array identification of realizable box states (`ms.tex`, lines 149--158):
    `AreDisjointNonemptyShipments`, `boxesOfShipments_injOn`, `boxesOfShipments_eq_iff`,
    `card_candidateBoxStates`.
  - Pushed-forward transition kernel $\rho_{t+1}(\overline{b} \mid \mathcal{X}_t)$ in Equation
     (`ms.tex`, lines 128--136): `boxTransitionProb`,
    `sum_boxTransitionProb_eq_one`, `sum_boxTransitionProb_mul_eq_powerset`,
    `boxTransitionProb_boxesOfShipments`, `shipmentMeasure_real_arrivedBoxes_one`,
    `shipmentMeasure_real_inter_arrivedBoxes_succ`.
  - Deterministic specialization $\alpha = 1$ (`ms.tex`, lines 147--148, 172):
    `shipmentMeasure_real_arrivedBoxes_deterministic_eq_one`, `boxTransitionProb_deterministic`.

## Formalization Notes

None in this module (the time-varying normalization discrepancy in Equation
 is formalized in `ArrivalProcess`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_1907_06701

/-! ### Section 1: Cumulative Scheduled Shipments and Arrived Box Sets -/

/-- The cumulative finite set of physical boxes belonging to the shipments indexed by $J$. -/
noncomputable def boxesOfShipments {ι : Type*} (shipment : ℕ → Finset ι) (J : Finset ℕ) :
    Finset ι :=
  let _ := Classical.decEq ι
  J.biUnion shipment

theorem boxesOfShipments_def {ι : Type*} (shipment : ℕ → Finset ι) (J : Finset ℕ) :
    boxesOfShipments shipment J = (let _ := Classical.decEq ι; J.biUnion shipment) := rfl

@[simp, grind =]
theorem mem_boxesOfShipments_iff {ι : Type*} {shipment : ℕ → Finset ι} {J : Finset ℕ} {b : ι} :
    b ∈ boxesOfShipments shipment J ↔ ∃ s ∈ J, b ∈ shipment s := by
  let _ := Classical.decEq ι
  exact Finset.mem_biUnion

@[simp]
theorem boxesOfShipments_empty {ι : Type*} (shipment : ℕ → Finset ι) :
    boxesOfShipments shipment ∅ = ∅ := by
  ext b; simp

@[simp]
theorem boxesOfShipments_singleton {ι : Type*} (shipment : ℕ → Finset ι) (s : ℕ) :
    boxesOfShipments shipment {s} = shipment s := by
  ext b; simp

/-- The mapping `boxesOfShipments shipment` is monotone with respect to subset inclusion. -/
theorem boxesOfShipments_mono {ι : Type*} (shipment : ℕ → Finset ι) {J₁ J₂ : Finset ℕ}
    (h : J₁ ⊆ J₂) :
    boxesOfShipments shipment J₁ ⊆ boxesOfShipments shipment J₂ := by
  intro b hb
  rcases mem_boxesOfShipments_iff.mp hb with ⟨s, hs, hbs⟩
  exact mem_boxesOfShipments_iff.mpr ⟨s, h hs, hbs⟩

/-- Taking boxes over a union of shipment index sets equals the union of the corresponding box
sets. -/
theorem boxesOfShipments_union {ι : Type*} [DecidableEq ι] (shipment : ℕ → Finset ι)
    (J₁ J₂ : Finset ℕ) :
    boxesOfShipments shipment (J₁ ∪ J₂) =
      boxesOfShipments shipment J₁ ∪ boxesOfShipments shipment J₂ := by
  ext b
  simp only [mem_boxesOfShipments_iff, Finset.mem_union]
  exact ⟨fun ⟨s, hs, hbs⟩ ↦ hs.elim (fun h1 ↦ Or.inl ⟨s, h1, hbs⟩) (fun h2 ↦ Or.inr ⟨s, h2, hbs⟩),
    fun h ↦ h.elim (fun ⟨s, h1, hbs⟩ ↦ ⟨s, Or.inl h1, hbs⟩)
      (fun ⟨s, h2, hbs⟩ ↦ ⟨s, Or.inr h2, hbs⟩)⟩

/-- The cumulative set $\overline{\mathcal{B}}_t = \bigcup_{s=1}^t \mathcal{B}_s$ of all physical
boxes scheduled on or before period $t$. -/
noncomputable def cumulativeScheduledBoxes {ι : Type*} (shipment : ℕ → Finset ι) (t : ℕ) :
    Finset ι :=
  boxesOfShipments shipment (Finset.Icc 1 t)

theorem cumulativeScheduledBoxes_def {ι : Type*} (shipment : ℕ → Finset ι) (t : ℕ) :
    cumulativeScheduledBoxes shipment t = boxesOfShipments shipment (Finset.Icc 1 t) := rfl

@[simp, grind =]
theorem mem_cumulativeScheduledBoxes_iff {ι : Type*} {shipment : ℕ → Finset ι} {t : ℕ} {b : ι} :
    b ∈ cumulativeScheduledBoxes shipment t ↔ ∃ s ∈ Finset.Icc 1 t, b ∈ shipment s :=
  mem_boxesOfShipments_iff

@[simp]
theorem cumulativeScheduledBoxes_zero {ι : Type*} (shipment : ℕ → Finset ι) :
    cumulativeScheduledBoxes shipment 0 = ∅ := by
  ext b; simp

/-- The cumulative scheduled box set is monotone in the period index $t$. -/
theorem cumulativeScheduledBoxes_mono {ι : Type*} (shipment : ℕ → Finset ι) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    cumulativeScheduledBoxes shipment t₁ ⊆ cumulativeScheduledBoxes shipment t₂ :=
  boxesOfShipments_mono shipment (Finset.Icc_subset_Icc_right h)

/-- The finite collection of all box configurations $\bigcup_{s \in J} \mathcal{B}_s$ realizable
by subsets $J \subseteq \{1, \ldots, t\}$ of shipments scheduled up to period $t$. -/
noncomputable def candidateBoxStates {ι : Type*} (shipment : ℕ → Finset ι) (t : ℕ) :
    Finset (Finset ι) :=
  let _ := Classical.decEq (Finset ι)
  (Finset.Icc 1 t).powerset.image (boxesOfShipments shipment)

theorem candidateBoxStates_def {ι : Type*} (shipment : ℕ → Finset ι) (t : ℕ) :
    candidateBoxStates shipment t =
      (let _ := Classical.decEq (Finset ι)
       (Finset.Icc 1 t).powerset.image (boxesOfShipments shipment)) := rfl

@[simp, grind =]
theorem mem_candidateBoxStates_iff {ι : Type*} {shipment : ℕ → Finset ι} {t : ℕ} {X : Finset ι} :
    X ∈ candidateBoxStates shipment t ↔ ∃ J ⊆ Finset.Icc 1 t, boxesOfShipments shipment J = X := by
  classical
  unfold candidateBoxStates
  simp only [Finset.mem_image, Finset.mem_powerset]

/-- Every subset $J \subseteq \{1, \ldots, t\}$ maps into `candidateBoxStates shipment t`. -/
theorem boxesOfShipments_mem_candidateBoxStates {ι : Type*} (shipment : ℕ → Finset ι) {t : ℕ}
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 t) :
    boxesOfShipments shipment J ∈ candidateBoxStates shipment t :=
  mem_candidateBoxStates_iff.mpr ⟨J, hJ, rfl⟩

/-- The empty box set is always a realizable candidate state. -/
theorem empty_mem_candidateBoxStates {ι : Type*} (shipment : ℕ → Finset ι) (t : ℕ) :
    ∅ ∈ candidateBoxStates shipment t :=
  mem_candidateBoxStates_iff.mpr ⟨∅, Finset.empty_subset _, boxesOfShipments_empty shipment⟩

/-- The full scheduled box set $\overline{\mathcal{B}}_t$ is a realizable candidate state at
period $t$. -/
theorem cumulativeScheduledBoxes_mem_candidateBoxStates {ι : Type*} (shipment : ℕ → Finset ι)
    (t : ℕ) :
    cumulativeScheduledBoxes shipment t ∈ candidateBoxStates shipment t :=
  mem_candidateBoxStates_iff.mpr ⟨Finset.Icc 1 t, Finset.Subset.refl _, rfl⟩

/-- The set of realizable box states grows monotonically with the period $t$. -/
theorem candidateBoxStates_mono {ι : Type*} (shipment : ℕ → Finset ι) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    candidateBoxStates shipment t₁ ⊆ candidateBoxStates shipment t₂ := by
  intro X hX
  rcases mem_candidateBoxStates_iff.mp hX with ⟨J, hJ, rfl⟩
  exact mem_candidateBoxStates_iff.mpr ⟨J, hJ.trans (Finset.Icc_subset_Icc_right h), rfl⟩

/-- Every realizable candidate box state at period $t$ is a subset of
$\overline{\mathcal{B}}_t$. -/
theorem candidateBoxStates_subset_powerset {ι : Type*} (shipment : ℕ → Finset ι) (t : ℕ) :
    candidateBoxStates shipment t ⊆
      (let _ := Classical.decEq ι; (cumulativeScheduledBoxes shipment t).powerset) := by
  intro X hX
  rcases mem_candidateBoxStates_iff.mp hX with ⟨J, hJ, rfl⟩
  exact Finset.mem_powerset.mpr (boxesOfShipments_mono shipment hJ)

/-- The cumulative set $\mathcal{X}_t(\omega) = \bigcup_{s \in J_t(\omega)} \mathcal{B}_s$ of
physical boxes available at period $t$ along sample path $\omega \in \Omega_N$. -/
noncomputable def arrivedBoxes {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι) (t : ℕ)
    (ω : ShipmentSampleSpace N) : Finset ι :=
  boxesOfShipments shipment (arrivedShipments N t ω)

theorem arrivedBoxes_def {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι) (t : ℕ)
    (ω : ShipmentSampleSpace N) :
    arrivedBoxes N shipment t ω = boxesOfShipments shipment (arrivedShipments N t ω) := rfl

@[simp, grind =]
theorem mem_arrivedBoxes_iff {ι : Type*} {N t : ℕ} {shipment : ℕ → Finset ι}
    {ω : ShipmentSampleSpace N} {b : ι} :
    b ∈ arrivedBoxes N shipment t ω ↔ ∃ s ∈ arrivedShipments N t ω, b ∈ shipment s :=
  mem_boxesOfShipments_iff

@[simp]
theorem arrivedBoxes_zero {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι)
    (ω : ShipmentSampleSpace N) :
    arrivedBoxes N shipment 0 ω = ∅ := by
  rw [arrivedBoxes_def, arrivedShipments_zero, boxesOfShipments_empty]

/-- For every period $t \in \mathcal{T}$ and sample path $\omega$, the arrived box set belongs to
`candidateBoxStates shipment t`. -/
theorem arrivedBoxes_mem_candidateBoxStates {ι : Type*} {N t : ℕ} (ht : t ∈ timePeriods N)
    (shipment : ℕ → Finset ι) (ω : ShipmentSampleSpace N) :
    arrivedBoxes N shipment t ω ∈ candidateBoxStates shipment t :=
  boxesOfShipments_mem_candidateBoxStates shipment
    (arrivedShipments_subset_Icc_of_mem_timePeriods ht ω)

/-- For every period $t \in \mathcal{T}$ and sample path $\omega$, every arrived box belongs to
$\overline{\mathcal{B}}_t$. -/
theorem arrivedBoxes_subset_cumulativeScheduledBoxes {ι : Type*} {N t : ℕ} (ht : t ∈ timePeriods N)
    (shipment : ℕ → Finset ι) (ω : ShipmentSampleSpace N) :
    arrivedBoxes N shipment t ω ⊆ cumulativeScheduledBoxes shipment t :=
  boxesOfShipments_mono shipment (arrivedShipments_subset_Icc_of_mem_timePeriods ht ω)

/-- Once physical boxes become available, they remain available in all subsequent periods. -/
theorem arrivedBoxes_mono {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (ω : ShipmentSampleSpace N) :
    arrivedBoxes N shipment t₁ ω ⊆ arrivedBoxes N shipment t₂ ω :=
  boxesOfShipments_mono shipment (arrivedShipments_mono h ω)

/-- For every period $t$ and target box set $X$, the event $\{\mathcal{X}_t = X\}$ is measurable
with respect to the natural shipment filtration `shipmentFiltration N t`. -/
theorem measurableSet_arrivedBoxes_eq {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι) (t : ℕ)
    (X : Finset ι) :
    MeasurableSet[shipmentFiltration N t] {ω | arrivedBoxes N shipment t ω = X} := by
  have hpre : {ω : ShipmentSampleSpace N | arrivedBoxes N shipment t ω = X} =
      arrivedShipments N t ⁻¹' {J : Finset ℕ | boxesOfShipments shipment J = X} := rfl
  rw [hpre]
  exact measurable_arrivedShipments N t (Set.to_countable _).measurableSet

/-! ### Section 2: Pairwise Disjoint Nonempty Shipments and State Bijection -/

/-- Structural hypothesis that the scheduled shipments $\mathcal{B}_1, \ldots, \mathcal{B}_N$
across the planning horizon $\mathcal{T} = \{1, \ldots, N\}$ are pairwise disjoint and each
contains at least one physical box. -/
def AreDisjointNonemptyShipments {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι) : Prop :=
  (timePeriods N : Set ℕ).PairwiseDisjoint shipment ∧
    ∀ s ∈ timePeriods N, (shipment s).Nonempty

theorem areDisjointNonemptyShipments_def {ι : Type*} (N : ℕ) (shipment : ℕ → Finset ι) :
    AreDisjointNonemptyShipments N shipment ↔
      (timePeriods N : Set ℕ).PairwiseDisjoint shipment ∧
        ∀ s ∈ timePeriods N, (shipment s).Nonempty := Iff.rfl

@[simp, grind =]
theorem areDisjointNonemptyShipments_iff {ι : Type*} {N : ℕ} {shipment : ℕ → Finset ι} :
    AreDisjointNonemptyShipments N shipment ↔
      (timePeriods N : Set ℕ).PairwiseDisjoint shipment ∧
        ∀ s ∈ timePeriods N, (shipment s).Nonempty := Iff.rfl

/-- Under pairwise disjoint nonempty shipments across $\mathcal{T}$, inclusion of cumulative box
sets is equivalent to inclusion of the underlying shipment index sets. -/
theorem boxesOfShipments_subset_iff {ι : Type*} {N : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) {J₁ J₂ : Finset ℕ}
    (hJ₁ : J₁ ⊆ timePeriods N) (hJ₂ : J₂ ⊆ timePeriods N) :
    boxesOfShipments shipment J₁ ⊆ boxesOfShipments shipment J₂ ↔ J₁ ⊆ J₂ := by
  refine ⟨fun hsub s hs₁ ↦ ?_, boxesOfShipments_mono shipment⟩
  have hs₁T : s ∈ timePeriods N := hJ₁ hs₁
  rcases hship.2 s hs₁T with ⟨b, hbs⟩
  have hb₂ : b ∈ boxesOfShipments shipment J₂ :=
    hsub (mem_boxesOfShipments_iff.mpr ⟨s, hs₁, hbs⟩)
  rcases mem_boxesOfShipments_iff.mp hb₂ with ⟨s', hs₂, hbs'⟩
  by_cases heq : s = s'
  · exact heq ▸ hs₂
  · exfalso
    have hdisj : Disjoint (shipment s) (shipment s') :=
      hship.1 (Finset.mem_coe.mpr hs₁T) (Finset.mem_coe.mpr (hJ₂ hs₂)) heq
    exact Finset.disjoint_left.mp hdisj hbs hbs'

/-- Under pairwise disjoint nonempty shipments across $\mathcal{T}$, two subsets of $\mathcal{T}$
yield the same cumulative box set if and only if they are equal. -/
theorem boxesOfShipments_eq_iff {ι : Type*} {N : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) {J₁ J₂ : Finset ℕ}
    (hJ₁ : J₁ ⊆ timePeriods N) (hJ₂ : J₂ ⊆ timePeriods N) :
    boxesOfShipments shipment J₁ = boxesOfShipments shipment J₂ ↔ J₁ = J₂ := by
  rw [Finset.Subset.antisymm_iff, Finset.Subset.antisymm_iff,
    boxesOfShipments_subset_iff hship hJ₁ hJ₂, boxesOfShipments_subset_iff hship hJ₂ hJ₁]

/-- For every $t \le N$, the map $J \mapsto \bigcup_{s \in J} \mathcal{B}_s$ is injective on the
powerset of $\{1, \ldots, t\}$ whenever the scheduled shipments are pairwise disjoint and
nonempty. -/
theorem boxesOfShipments_injOn {ι : Type*} {N t : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) (ht : t ≤ N) :
    Set.InjOn (boxesOfShipments shipment) ((Finset.Icc 1 t).powerset : Set (Finset ℕ)) := by
  intro J₁ hJ₁ J₂ hJ₂ heq
  have hsubT : Finset.Icc 1 t ⊆ timePeriods N := by
    rw [timePeriods_def]; exact Finset.Icc_subset_Icc_right ht
  have h₁ : J₁ ⊆ timePeriods N := (Finset.mem_powerset.mp (Finset.mem_coe.mp hJ₁)).trans hsubT
  have h₂ : J₂ ⊆ timePeriods N := (Finset.mem_powerset.mp (Finset.mem_coe.mp hJ₂)).trans hsubT
  exact (boxesOfShipments_eq_iff hship h₁ h₂).mp heq

/-- Under pairwise disjoint nonempty shipments, a subset $J \subseteq \mathcal{T}$ yields an empty
box set if and only if $J = \emptyset$. -/
theorem boxesOfShipments_eq_empty_iff {ι : Type*} {N : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) {J : Finset ℕ}
    (hJ : J ⊆ timePeriods N) :
    boxesOfShipments shipment J = ∅ ↔ J = ∅ := by
  rw [← boxesOfShipments_empty shipment]
  exact boxesOfShipments_eq_iff hship hJ (Finset.empty_subset _)

/-- Under pairwise disjoint nonempty shipments, there are exactly $2^t$ realizable box states at
every period $t \le N$, matching the $2^t$ bit arrays of length $t$. -/
theorem card_candidateBoxStates {ι : Type*} {N t : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) (ht : t ≤ N) :
    (candidateBoxStates shipment t).card = 2 ^ t := by
  let _ := Classical.decEq (Finset ι)
  rw [candidateBoxStates_def]
  change ((Finset.Icc 1 t).powerset.image (boxesOfShipments shipment)).card = 2 ^ t
  rw [Finset.card_image_of_injOn (boxesOfShipments_injOn hship ht),
    Finset.card_powerset, Nat.card_Icc]
  have hsub : t + 1 - 1 = t := by omega
  rw [hsub]

/-! ### Section 3: Pushed-Forward Box Transition Kernel and Sum Invariance -/

/-- Pushed-forward one-step transition probability $\rho_{t+1}(Y \mid X)$ from cumulative box state
$X$ at period $t$ to cumulative box state $Y$ at period $t + 1$, obtained by summing
`shipmentTransitionProb` over all next shipment subsets $J' \subseteq \{1, \ldots, t + 1\}$
realizing $Y$. -/
noncomputable def boxTransitionProb {ι : Type*} (shipment : ℕ → Finset ι) (α : ℕ → ℝ) (t : ℕ)
    (Y X : Finset ι) : ℝ :=
  let _ := Classical.propDecidable
  if hX : ∃ J ∈ (Finset.Icc 1 t).powerset, boxesOfShipments shipment J = X then
    ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset.filter (fun J' ↦ boxesOfShipments shipment J' = Y),
      shipmentTransitionProb α t J' hX.choose
  else 0

theorem boxTransitionProb_def {ι : Type*} (shipment : ℕ → Finset ι) (α : ℕ → ℝ) (t : ℕ)
    (Y X : Finset ι) :
    boxTransitionProb shipment α t Y X =
      (let _ := Classical.propDecidable
       if hX : ∃ J ∈ (Finset.Icc 1 t).powerset, boxesOfShipments shipment J = X then
         ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset.filter
             (fun J' ↦ boxesOfShipments shipment J' = Y),
           shipmentTransitionProb α t J' hX.choose
       else 0) := rfl

/-- Transitions originating from a non-realizable box state $X \notin \mathrm{candidateBoxStates}$
carry probability $0$. -/
theorem boxTransitionProb_eq_zero_of_not_mem_candidateBoxStates_source {ι : Type*}
    (shipment : ℕ → Finset ι) (α : ℕ → ℝ) (t : ℕ) {Y X : Finset ι}
    (hX : X ∉ candidateBoxStates shipment t) :
    boxTransitionProb shipment α t Y X = 0 := by
  let _ := Classical.propDecidable
  have hno : ¬ ∃ J ∈ (Finset.Icc 1 t).powerset, boxesOfShipments shipment J = X := by
    rintro ⟨J, hJ, rfl⟩
    exact hX (boxesOfShipments_mem_candidateBoxStates shipment (Finset.mem_powerset.mp hJ))
  rw [boxTransitionProb_def]
  exact dite_eq_right hno

/-- Transitions into a box set $Y$ outside `candidateBoxStates shipment (t + 1)` carry
probability $0$. -/
theorem boxTransitionProb_eq_zero_of_not_mem_candidateBoxStates {ι : Type*}
    (shipment : ℕ → Finset ι) (α : ℕ → ℝ) (t : ℕ) {Y X : Finset ι}
    (hY : Y ∉ candidateBoxStates shipment (t + 1)) :
    boxTransitionProb shipment α t Y X = 0 := by
  let _ := Classical.propDecidable
  rw [boxTransitionProb_def]
  dsimp only
  split_ifs with hX
  · have hemp : (Finset.Icc 1 (t + 1)).powerset.filter
        (fun J' ↦ boxesOfShipments shipment J' = Y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro J' hJ' heq
      exact hY (heq ▸ boxesOfShipments_mem_candidateBoxStates shipment (Finset.mem_powerset.mp hJ'))
    rw [hemp, Finset.sum_empty]
  · rfl

/-- The pushed-forward box transition probabilities are nonnegative whenever
$\alpha_s \in [0, 1]$ on $\{1, \ldots, t + 1\}$. -/
theorem boxTransitionProb_nonneg {ι : Type*} (shipment : ℕ → Finset ι) {α : ℕ → ℝ} {t : ℕ}
    (hα : ∀ s ∈ Finset.Icc 1 (t + 1), α s ∈ Set.Icc 0 1) (Y X : Finset ι) :
    0 ≤ boxTransitionProb shipment α t Y X := by
  let _ := Classical.propDecidable
  rw [boxTransitionProb_def]
  dsimp only
  split_ifs with hX
  · exact Finset.sum_nonneg fun _ _ ↦ shipmentTransitionProb_nonneg hα
  · exact le_rfl

/-- From any realizable box state $X \in \mathrm{candidateBoxStates}(t)$, the pushed-forward box
transition probabilities sum to $1$ over `candidateBoxStates shipment (t + 1)`. -/
theorem sum_boxTransitionProb_eq_one {ι : Type*} (shipment : ℕ → Finset ι) {α : ℕ → ℝ} {t : ℕ}
    {X : Finset ι} (hX : X ∈ candidateBoxStates shipment t)
    (hα : ∀ s ∈ Finset.Icc 1 (t + 1), α s ∈ Set.Icc 0 1) :
    ∑ Y ∈ candidateBoxStates shipment (t + 1), boxTransitionProb shipment α t Y X = 1 := by
  let _ := Classical.propDecidable
  rcases mem_candidateBoxStates_iff.mp hX with ⟨J₀, hJ₀, hJ₀_eq⟩
  have hex : ∃ J ∈ (Finset.Icc 1 t).powerset, boxesOfShipments shipment J = X :=
    ⟨J₀, Finset.mem_powerset.mpr hJ₀, hJ₀_eq⟩
  have hterm : ∀ Y ∈ candidateBoxStates shipment (t + 1),
      boxTransitionProb shipment α t Y X =
        ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset.filter
            (fun J' ↦ boxesOfShipments shipment J' = Y),
          shipmentTransitionProb α t J' hex.choose := by
    intro Y _
    rw [boxTransitionProb_def]
    dsimp only
    exact dite_eq_left hex
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ J' ∈ (Finset.Icc 1 (t + 1)).powerset,
      boxesOfShipments shipment J' ∈ candidateBoxStates shipment (t + 1) :=
    fun J' hJ' ↦ boxesOfShipments_mem_candidateBoxStates shipment (Finset.mem_powerset.mp hJ')
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  exact sum_shipmentTransitionProb_eq_one (Finset.mem_powerset.mp hex.choose_spec.1) hα

/-- Summing any weighted next-state payoff against `boxTransitionProb` over realizable box states
agrees identically with summing over the full powerset of $\overline{\mathcal{B}}_{t+1}$. -/
theorem sum_boxTransitionProb_mul_eq_powerset {ι : Type*} (shipment : ℕ → Finset ι) (α : ℕ → ℝ)
    (t : ℕ) (X : Finset ι) (f : Finset ι → ℝ) :
    ∑ Y ∈ candidateBoxStates shipment (t + 1), boxTransitionProb shipment α t Y X * f Y =
      ∑ Y ∈ (let _ := Classical.decEq ι; (cumulativeScheduledBoxes shipment (t + 1)).powerset),
        boxTransitionProb shipment α t Y X * f Y := by
  refine Finset.sum_subset (candidateBoxStates_subset_powerset shipment (t + 1)) ?_
  intro Y _ hY
  rw [boxTransitionProb_eq_zero_of_not_mem_candidateBoxStates shipment α t hY, zero_mul]

/-- Under pairwise disjoint nonempty shipments, the pushed-forward box transition probability
between $\bigcup_{s \in J} \mathcal{B}_s$ and $\bigcup_{s \in J'} \mathcal{B}_s$ equals the
underlying shipment-level transition probability `shipmentTransitionProb α t J' J`. -/
theorem boxTransitionProb_boxesOfShipments {ι : Type*} {N t : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) (ht : t ∈ nonTerminalPeriods N)
    (α : ℕ → ℝ) {J J' : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 t) (hJ' : J' ⊆ Finset.Icc 1 (t + 1)) :
    boxTransitionProb shipment α t (boxesOfShipments shipment J') (boxesOfShipments shipment J) =
      shipmentTransitionProb α t J' J := by
  let _ := Classical.propDecidable
  rcases mem_nonTerminalPeriods_iff.mp ht with ⟨_, htN⟩
  have hex : ∃ K ∈ (Finset.Icc 1 t).powerset,
      boxesOfShipments shipment K = boxesOfShipments shipment J :=
    ⟨J, Finset.mem_powerset.mpr hJ, rfl⟩
  have hchoose : hex.choose = J :=
    boxesOfShipments_injOn hship htN.le hex.choose_spec.1 (Finset.mem_powerset.mpr hJ)
      hex.choose_spec.2
  have hflt : (Finset.Icc 1 (t + 1)).powerset.filter
      (fun K' ↦ boxesOfShipments shipment K' = boxesOfShipments shipment J') = {J'} := by
    ext K'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hK'mem, hK'eq⟩ ↦
        boxesOfShipments_injOn hship htN hK'mem (Finset.mem_powerset.mpr hJ') hK'eq, ?_⟩
    rintro rfl
    exact ⟨Finset.mem_powerset.mpr hJ', rfl⟩
  rw [boxTransitionProb_def]
  dsimp only
  rw [dite_eq_left hex, hchoose, hflt, Finset.sum_singleton]

/-- Under pairwise disjoint nonempty shipments, the expected value of a function of the next box
state under `boxTransitionProb` equals the corresponding expectation over shipment index subsets
under `shipmentTransitionProb`. -/
theorem sum_boxTransitionProb_mul_boxesOfShipments {ι : Type*} {N t : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) (ht : t ∈ nonTerminalPeriods N)
    (α : ℕ → ℝ) {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 t) (f : Finset ι → ℝ) :
    ∑ Y ∈ candidateBoxStates shipment (t + 1),
        boxTransitionProb shipment α t Y (boxesOfShipments shipment J) * f Y =
      ∑ J' ∈ (Finset.Icc 1 (t + 1)).powerset,
        shipmentTransitionProb α t J' J * f (boxesOfShipments shipment J') := by
  let _ := Classical.decEq (Finset ι)
  rcases mem_nonTerminalPeriods_iff.mp ht with ⟨_, htN⟩
  rw [candidateBoxStates_def]
  change ∑ Y ∈ (Finset.Icc 1 (t + 1)).powerset.image (boxesOfShipments shipment),
      boxTransitionProb shipment α t Y (boxesOfShipments shipment J) * f Y = _
  rw [Finset.sum_image (boxesOfShipments_injOn hship htN)]
  refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
  rw [boxTransitionProb_boxesOfShipments hship ht α hJ (Finset.mem_powerset.mp hJ')]

/-! ### Section 4: Initial Box Law, Box-Level Markov Factorization, and Deterministic Limit -/

/-- Initial distribution of `arrivedBoxes N shipment 1` for $N \ge 1$ under pairwise disjoint
nonempty shipments: the state equals $\mathcal{B}_1$ with probability $\alpha_1$, $\emptyset$ with
probability $1 - \alpha_1$, and every other box set with probability $0$. -/
theorem shipmentMeasure_real_arrivedBoxes_one {ι : Type*} {N : ℕ} (hN : 1 ≤ N)
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1) (X : Finset ι) :
    (shipmentMeasure N α hα).real {ω | arrivedBoxes N shipment 1 ω = X} =
      (let _ := Classical.propDecidable
       if X = shipment 1 then α 1 else if X = ∅ then 1 - α 1 else 0) := by
  let _ := Classical.propDecidable
  have h1 : 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨le_rfl, hN⟩
  have hIcc1 : Finset.Icc 1 1 ⊆ timePeriods N := by
    rw [timePeriods_def]; exact Finset.Icc_subset_Icc_right hN
  have hsing_sub : ({1} : Finset ℕ) ⊆ timePeriods N := Finset.singleton_subset_iff.mpr h1
  dsimp only
  by_cases hX1 : X = shipment 1
  · subst hX1
    rw [ite_eq_left rfl]
    have hev : {ω : ShipmentSampleSpace N | arrivedBoxes N shipment 1 ω = shipment 1} =
        {ω | arrivedShipments N 1 ω = {1}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, arrivedBoxes_def]
      rw [← boxesOfShipments_singleton shipment 1]
      exact boxesOfShipments_eq_iff hship
        ((arrivedShipments_subset_Icc_of_mem_timePeriods h1 ω).trans hIcc1) hsing_sub
    rw [hev, shipmentMeasure_real_arrivedShipments_one hN hα {1}, ite_eq_left rfl]
  · rw [ite_eq_right hX1]
    by_cases hX0 : X = ∅
    · subst hX0
      rw [ite_eq_left rfl]
      have hev : {ω : ShipmentSampleSpace N | arrivedBoxes N shipment 1 ω = ∅} =
          {ω | arrivedShipments N 1 ω = ∅} := by
        ext ω
        simp only [Set.mem_ofPred_eq, arrivedBoxes_def]
        exact boxesOfShipments_eq_empty_iff hship
          ((arrivedShipments_subset_Icc_of_mem_timePeriods h1 ω).trans hIcc1)
      have hne : (∅ : Finset ℕ) ≠ {1} := (Finset.singleton_ne_empty 1).symm
      rw [hev, shipmentMeasure_real_arrivedShipments_one hN hα ∅, ite_eq_right hne, ite_eq_left rfl]
    · rw [ite_eq_right hX0]
      have hemp : {ω : ShipmentSampleSpace N | arrivedBoxes N shipment 1 ω = X} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hω
        have hsub : arrivedShipments N 1 ω ⊆ {1} := by
          have h1eq : Finset.Icc 1 1 = ({1} : Finset ℕ) := Finset.Icc_self 1
          exact h1eq ▸ arrivedShipments_subset_Icc_of_mem_timePeriods h1 ω
        rcases Finset.subset_singleton_iff.mp hsub with h0 | h1'
        · exact hX0 (hω.symm.trans (by rw [arrivedBoxes_def, h0, boxesOfShipments_empty]))
        · exact hX1 (hω.symm.trans (by rw [arrivedBoxes_def, h1', boxesOfShipments_singleton]))
      simp [hemp]

/-- Box-level Markov factorization theorem with respect to the natural filtration
`shipmentFiltration`: under pairwise disjoint nonempty shipments, for every non-terminal period
$t \in \mathcal{T}^*$, realizable box states $X$ at period $t$ and $Y$ at period $t + 1$, and
$\mathcal{F}_t$-measurable event $E$,
$\mathbb{P}(E \cap \{\mathcal{X}_t = X, \mathcal{X}_{t+1} = Y\}) =
\rho_{t+1}(Y \mid X) \, \mathbb{P}(E \cap \{\mathcal{X}_t = X\})$. -/
theorem shipmentMeasure_real_inter_arrivedBoxes_succ {ι : Type*} {N t : ℕ}
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    (ht : t ∈ nonTerminalPeriods N) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    {X Y : Finset ι} (hX : X ∈ candidateBoxStates shipment t)
    (hY : Y ∈ candidateBoxStates shipment (t + 1))
    {E : Set (ShipmentSampleSpace N)} (hE : MeasurableSet[shipmentFiltration N t] E) :
    (shipmentMeasure N α hα).real
        (E ∩ {ω | arrivedBoxes N shipment t ω = X ∧ arrivedBoxes N shipment (t + 1) ω = Y}) =
      boxTransitionProb shipment α t Y X *
        (shipmentMeasure N α hα).real (E ∩ {ω | arrivedBoxes N shipment t ω = X}) := by
  rcases mem_nonTerminalPeriods_iff.mp ht with ⟨ht1, htN⟩
  have htT : t ∈ timePeriods N := nonTerminalPeriods_subset_timePeriods N ht
  have ht1T : t + 1 ∈ timePeriods N := mem_timePeriods_iff.mpr ⟨by omega, htN⟩
  have hsubT_t : Finset.Icc 1 t ⊆ timePeriods N := by
    rw [timePeriods_def]; exact Finset.Icc_subset_Icc_right htN.le
  have hsubT_t1 : Finset.Icc 1 (t + 1) ⊆ timePeriods N := by
    rw [timePeriods_def]; exact Finset.Icc_subset_Icc_right htN
  rcases mem_candidateBoxStates_iff.mp hX with ⟨J, hJ, rfl⟩
  rcases mem_candidateBoxStates_iff.mp hY with ⟨J', hJ', rfl⟩
  have hev_t : ∀ ω : ShipmentSampleSpace N,
      arrivedBoxes N shipment t ω = boxesOfShipments shipment J ↔
        arrivedShipments N t ω = J := fun ω ↦
    boxesOfShipments_eq_iff hship
      ((arrivedShipments_subset_Icc_of_mem_timePeriods htT ω).trans hsubT_t) (hJ.trans hsubT_t)
  have hev_t1 : ∀ ω : ShipmentSampleSpace N,
      arrivedBoxes N shipment (t + 1) ω = boxesOfShipments shipment J' ↔
        arrivedShipments N (t + 1) ω = J' := fun ω ↦
    boxesOfShipments_eq_iff hship
      ((arrivedShipments_subset_Icc_of_mem_timePeriods ht1T ω).trans hsubT_t1) (hJ'.trans hsubT_t1)
  have hset1 :
      {ω : ShipmentSampleSpace N |
        arrivedBoxes N shipment t ω = boxesOfShipments shipment J ∧
        arrivedBoxes N shipment (t + 1) ω = boxesOfShipments shipment J'} =
      {ω | arrivedShipments N t ω = J ∧ arrivedShipments N (t + 1) ω = J'} := by
    ext ω; simp only [Set.mem_ofPred_eq, hev_t ω, hev_t1 ω]
  have hset2 :
      {ω : ShipmentSampleSpace N | arrivedBoxes N shipment t ω = boxesOfShipments shipment J} =
        {ω | arrivedShipments N t ω = J} := by
    ext ω; simp only [Set.mem_ofPred_eq, hev_t ω]
  rw [hset1, hset2, boxTransitionProb_boxesOfShipments hship ht α hJ hJ']
  exact shipmentMeasure_real_inter_arrivedShipments_succ ht hα
    (Finset.mem_powerset.mpr hJ) (Finset.mem_powerset.mpr hJ') hE

/-- Unconditional box-level Markov factorization valid for arbitrary box sets
$X, Y : \mathrm{Finset}\,\iota$ (vanishing on both sides whenever $X$ or $Y$ is not realizable,
and in particular valid for all subsets of $\overline{\mathcal{B}}_t$ and
$\overline{\mathcal{B}}_{t+1}$). -/
theorem shipmentMeasure_real_inter_arrivedBoxes_succ_all {ι : Type*} {N t : ℕ}
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    (ht : t ∈ nonTerminalPeriods N) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (X Y : Finset ι) {E : Set (ShipmentSampleSpace N)}
    (hE : MeasurableSet[shipmentFiltration N t] E) :
    (shipmentMeasure N α hα).real
        (E ∩ {ω | arrivedBoxes N shipment t ω = X ∧ arrivedBoxes N shipment (t + 1) ω = Y}) =
      boxTransitionProb shipment α t Y X *
        (shipmentMeasure N α hα).real (E ∩ {ω | arrivedBoxes N shipment t ω = X}) := by
  have htT : t ∈ timePeriods N := nonTerminalPeriods_subset_timePeriods N ht
  have ht1T : t + 1 ∈ timePeriods N := by
    rcases mem_nonTerminalPeriods_iff.mp ht with ⟨_, htN⟩
    exact mem_timePeriods_iff.mpr ⟨by omega, htN⟩
  by_cases hX : X ∈ candidateBoxStates shipment t
  · by_cases hY : Y ∈ candidateBoxStates shipment (t + 1)
    · exact shipmentMeasure_real_inter_arrivedBoxes_succ hship ht hα hX hY hE
    · have hemp : E ∩ {ω | arrivedBoxes N shipment t ω = X ∧
          arrivedBoxes N shipment (t + 1) ω = Y} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hωY⟩
        exact hY (hωY ▸ arrivedBoxes_mem_candidateBoxStates ht1T shipment ω)
      rw [hemp, boxTransitionProb_eq_zero_of_not_mem_candidateBoxStates shipment α t hY]
      simp
  · have hemp1 : E ∩ {ω | arrivedBoxes N shipment t ω = X ∧
        arrivedBoxes N shipment (t + 1) ω = Y} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hωX, _⟩
      exact hX (hωX ▸ arrivedBoxes_mem_candidateBoxStates htT shipment ω)
    have hemp2 : E ∩ {ω | arrivedBoxes N shipment t ω = X} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hωX⟩
      exact hX (hωX ▸ arrivedBoxes_mem_candidateBoxStates htT shipment ω)
    rw [hemp1, hemp2]
    simp

/-- Under a strictly interior constant reliability parameter $\alpha_0 \in (0, 1)$ and pairwise
disjoint nonempty shipments, a box state $X$ at period $t \in \mathcal{T}$ has strictly positive
probability if and only if $X \in \mathrm{candidateBoxStates}(t)$. -/
theorem shipmentMeasure_real_arrivedBoxes_pos_iff {ι : Type*} {N t : ℕ}
    {shipment : ℕ → Finset ι} (hship : AreDisjointNonemptyShipments N shipment)
    (ht : t ∈ timePeriods N) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 1)
    (hα : ∀ s ∈ timePeriods N, (fun _ ↦ α₀) s ∈ Set.Icc 0 1) (X : Finset ι) :
    0 < (shipmentMeasure N (fun _ ↦ α₀) hα).real {ω | arrivedBoxes N shipment t ω = X} ↔
      X ∈ candidateBoxStates shipment t := by
  have htN : t ≤ N := (mem_timePeriods_iff.mp ht).2
  have hsubT : Finset.Icc 1 t ⊆ timePeriods N := by
    rw [timePeriods_def]; exact Finset.Icc_subset_Icc_right htN
  refine ⟨fun hpos ↦ ?_, fun hX ↦ ?_⟩
  · rcases nonempty_of_measureReal_ne_zero hpos.ne' with ⟨ω, hω⟩
    exact hω ▸ arrivedBoxes_mem_candidateBoxStates ht shipment ω
  · rcases mem_candidateBoxStates_iff.mp hX with ⟨J, hJ, rfl⟩
    have hev : {ω : ShipmentSampleSpace N |
        arrivedBoxes N shipment t ω = boxesOfShipments shipment J} =
        {ω | arrivedShipments N t ω = J} := by
      ext ω
      simp only [Set.mem_ofPred_eq, arrivedBoxes_def]
      exact boxesOfShipments_eq_iff hship
        ((arrivedShipments_subset_Icc_of_mem_timePeriods ht ω).trans hsubT) (hJ.trans hsubT)
    rw [hev]
    exact (shipmentMeasure_real_arrivedShipments_pos_iff ht hα₀ hα J).mpr hJ

/-- In the deterministic regime $\alpha_s = 1$ for all $s \in \mathcal{T}$, at every period
$t \in \mathcal{T}$ the available box set equals $\overline{\mathcal{B}}_t$ with probability $1$
(without requiring disjointness of shipments). -/
theorem shipmentMeasure_real_arrivedBoxes_deterministic_eq_one {ι : Type*} {N t : ℕ}
    (ht : t ∈ timePeriods N) (shipment : ℕ → Finset ι) {α : ℕ → ℝ}
    (hα : ∀ s ∈ timePeriods N, α s ∈ Set.Icc 0 1)
    (hα1 : ∀ s ∈ timePeriods N, α s = 1) :
    (shipmentMeasure N α hα).real
        {ω | arrivedBoxes N shipment t ω = cumulativeScheduledBoxes shipment t} = 1 := by
  have hsub : {ω : ShipmentSampleSpace N | arrivedShipments N t ω = Finset.Icc 1 t} ⊆
      {ω | arrivedBoxes N shipment t ω = cumulativeScheduledBoxes shipment t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, arrivedBoxes_def, cumulativeScheduledBoxes_def] at hω ⊢
    rw [hω]
  have hge : 1 ≤ (shipmentMeasure N α hα).real
      {ω | arrivedBoxes N shipment t ω = cumulativeScheduledBoxes shipment t} := by
    rw [← shipmentMeasure_real_deterministic_eq_one ht hα hα1]
    exact measureReal_mono hsub
  have hle : (shipmentMeasure N α hα).real
      {ω | arrivedBoxes N shipment t ω = cumulativeScheduledBoxes shipment t} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  exact le_antisymm hle hge

/-- In the deterministic regime $\alpha_s = 1$ for all $s \in \mathcal{T}$, under pairwise disjoint
nonempty shipments the pushed-forward box transition kernel at every non-terminal period
$t \in \mathcal{T}^*$ from $\overline{\mathcal{B}}_t$ concentrates on
$\overline{\mathcal{B}}_{t+1}$. -/
theorem boxTransitionProb_deterministic {ι : Type*} {N t : ℕ} {shipment : ℕ → Finset ι}
    (hship : AreDisjointNonemptyShipments N shipment) (ht : t ∈ nonTerminalPeriods N)
    {α : ℕ → ℝ} (hα1 : ∀ s ∈ timePeriods N, α s = 1) (Y : Finset ι) :
    boxTransitionProb shipment α t Y (cumulativeScheduledBoxes shipment t) =
      (let _ := Classical.propDecidable
       if Y = cumulativeScheduledBoxes shipment (t + 1) then 1 else 0) := by
  let _ := Classical.propDecidable
  rcases mem_nonTerminalPeriods_iff.mp ht with ⟨_, htN⟩
  have hsubT : Finset.Icc 1 (t + 1) ⊆ timePeriods N := by
    rw [timePeriods_def]; exact Finset.Icc_subset_Icc_right htN
  dsimp only
  by_cases hY : Y ∈ candidateBoxStates shipment (t + 1)
  · rcases mem_candidateBoxStates_iff.mp hY with ⟨J', hJ', rfl⟩
    rw [cumulativeScheduledBoxes_def, cumulativeScheduledBoxes_def,
      boxTransitionProb_boxesOfShipments hship ht α (Finset.Subset.refl _) hJ',
      shipmentTransitionProb_deterministic ht hα1 J']
    have hiff : boxesOfShipments shipment J' = boxesOfShipments shipment (Finset.Icc 1 (t + 1)) ↔
        J' = Finset.Icc 1 (t + 1) :=
      boxesOfShipments_eq_iff hship (hJ'.trans hsubT) hsubT
    by_cases hEq : J' = Finset.Icc 1 (t + 1)
    · rw [ite_eq_left hEq, ite_eq_left (hiff.mpr hEq)]
    · rw [ite_eq_right hEq, ite_eq_right (mt hiff.mp hEq)]
  · have hne : Y ≠ cumulativeScheduledBoxes shipment (t + 1) := fun hEq ↦
      hY (hEq ▸ cumulativeScheduledBoxes_mem_candidateBoxStates shipment (t + 1))
    rw [boxTransitionProb_eq_zero_of_not_mem_candidateBoxStates shipment α t hY, ite_eq_right hne]

end Papers.arxiv_1907_06701
