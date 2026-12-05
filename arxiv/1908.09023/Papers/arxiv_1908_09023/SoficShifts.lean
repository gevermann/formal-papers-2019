module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Grabner, "Purity results for some
   arithmetically defined measures", arXiv:1908.09023 (v3), https://arxiv.org/abs/1908.09023.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_1908_09023.AutomataShifts

/-!
# Sofic Shift Spaces, König Compactness, Cylinder Sets, and Shift Transformations

This module formalizes the one-sided and two-sided infinite edge and digit shift spaces associated
with a finite edge-labelled automaton over an integer alphabet, their Tychonoff compactness and
König finite-prefix / finite-block characterizations, the one-sided shift map and two-sided shift
homeomorphism, the positive-coordinate projection and canonical initial-shift inclusion, the finite
shift-union covering identity for strongly connected automata, and the clopen topological and Borel
basis of word cylinder sets in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1908_09023.edgeInitialShift`,
  `Papers.arxiv_1908_09023.edgeOneSidedShift`,
  `Papers.arxiv_1908_09023.edgeTwoSidedShift`,
  `Papers.arxiv_1908_09023.edgeLabelNat`,
  `Papers.arxiv_1908_09023.edgeLabelInt`: infinite valid edge-walk spaces and continuous,
  measurable label-coding maps.
* `Papers.arxiv_1908_09023.initialShift`,
  `Papers.arxiv_1908_09023.oneSidedShift`,
  `Papers.arxiv_1908_09023.twoSidedShift`: the initial infinite-word shift space
  $\mathcal{K}_I^+$, one-sided sofic shift $\mathcal{K}^+$, and two-sided sofic shift
  $\mathcal{K}$, together with closedness, compactness, subtype `CompactSpace` instances, and König
  finite-walk characterizations.
* `Papers.arxiv_1908_09023.shiftPlus`,
  `Papers.arxiv_1908_09023.shiftTwoSided`,
  `Papers.arxiv_1908_09023.exists_not_injective_shiftPlus`,
  `Papers.arxiv_1908_09023.projPlus`,
  `Papers.arxiv_1908_09023.inclInitial`: the one-sided shift $\sigma^+$, two-sided shift
  homeomorphism $\sigma$, primitive non-injectivity witness for $\sigma^+$, positive-coordinate
  projection $\mathcal{K} \to \mathcal{K}^+$, and closed embedding $\mathcal{K}_I^+ \hookrightarrow
  \mathcal{K}^+$.
* `Papers.arxiv_1908_09023.exists_iUnion_shift_initialShift_eq_oneSidedShift`,
  `Papers.arxiv_1908_09023.exists_iUnion_shiftPlus_image_initialShift`: the finite covering
  identity $\mathcal{K}^+ = \bigcup_{n=0}^N (\sigma^+)^n \mathcal{K}_I^+$ for irreducible and
  primitive automata with a nonempty initial state set.
* `Papers.arxiv_1908_09023.initialCylinder`,
  `Papers.arxiv_1908_09023.oneSidedCylinder`,
  `Papers.arxiv_1908_09023.twoSidedCylinder`: clopen word cylinder sets, shift and projection
  preimage formulas, $\pi$-system structure, topological basis theorems, and Borel $\sigma$-algebra
  generation.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 2 (`Sofic.tex`, lines 220–249, Equation (4)) and Section 3 (`Sofic.tex`,
  lines 250–260 and 370–376).
-/

public section

open Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_09023

/-! ### 1. Infinite edge shifts and label-coding projections -/

section EdgeShifts

variable {V : Type*} (A : LabeledAutomaton V)

/-- One-sided infinite edge walks in `A` starting at an initial vertex in `A.initial`. -/
def edgeInitialShift : Set (ℕ → A.edges) :=
  {e | (e 0).1.1 ∈ A.initial ∧ ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1}

/-- Definitional expansion of `edgeInitialShift`. -/
theorem edgeInitialShift_def :
    edgeInitialShift A =
      {e | (e 0).1.1 ∈ A.initial ∧ ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1} := by rfl

@[simp, grind =] theorem mem_edgeInitialShift_iff {e : ℕ → A.edges} :
    e ∈ edgeInitialShift A ↔
      (e 0).1.1 ∈ A.initial ∧ ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1 := by rfl

/-- One-sided infinite edge walks in `A`. -/
def edgeOneSidedShift : Set (ℕ → A.edges) := {e | ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1}

/-- Definitional expansion of `edgeOneSidedShift`. -/
theorem edgeOneSidedShift_def :
    edgeOneSidedShift A = {e | ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1} := by rfl

@[simp, grind =] theorem mem_edgeOneSidedShift_iff {e : ℕ → A.edges} :
    e ∈ edgeOneSidedShift A ↔ ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1 := by rfl

/-- Every infinite edge walk starting in `A.initial` belongs to `edgeOneSidedShift A`. -/
theorem edgeInitialShift_subset_edgeOneSidedShift :
    edgeInitialShift A ⊆ edgeOneSidedShift A := fun _ he ↦ he.2

/-- Two-sided infinite edge walks in `A`. -/
def edgeTwoSidedShift : Set (ℤ → A.edges) := {e | ∀ k : ℤ, (e k).1.2 = (e (k + 1)).1.1}

/-- Definitional expansion of `edgeTwoSidedShift`. -/
theorem edgeTwoSidedShift_def :
    edgeTwoSidedShift A = {e | ∀ k : ℤ, (e k).1.2 = (e (k + 1)).1.1} := by rfl

@[simp, grind =] theorem mem_edgeTwoSidedShift_iff {e : ℤ → A.edges} :
    e ∈ edgeTwoSidedShift A ↔ ∀ k : ℤ, (e k).1.2 = (e (k + 1)).1.1 := by rfl

/-- Coordinatewise integer label-coding map `(ℕ → A.edges) → (ℕ → ℤ)`. -/
def edgeLabelNat (e : ℕ → A.edges) (k : ℕ) : ℤ := (A.label (e k) : ℤ)

/-- Definitional expansion of `edgeLabelNat`. -/
theorem edgeLabelNat_def : edgeLabelNat A = fun e k ↦ (A.label (e k) : ℤ) := by rfl

@[simp, grind =] theorem edgeLabelNat_apply (e : ℕ → A.edges) (k : ℕ) :
    edgeLabelNat A e k = (A.label (e k) : ℤ) := by rfl

/-- Coordinatewise integer label-coding map `(ℤ → A.edges) → (ℤ → ℤ)`. -/
def edgeLabelInt (e : ℤ → A.edges) (k : ℤ) : ℤ := (A.label (e k) : ℤ)

/-- Definitional expansion of `edgeLabelInt`. -/
theorem edgeLabelInt_def : edgeLabelInt A = fun e k ↦ (A.label (e k) : ℤ) := by rfl

@[simp, grind =] theorem edgeLabelInt_apply (e : ℤ → A.edges) (k : ℤ) :
    edgeLabelInt A e k = (A.label (e k) : ℤ) := by rfl

end EdgeShifts

section EdgeShiftTopology

variable {V : Type*} [TopologicalSpace V] [T1Space V] (A : LabeledAutomaton V)

/-- `edgeOneSidedShift A` is closed in the product topology on `ℕ → A.edges`. -/
theorem isClosed_edgeOneSidedShift : IsClosed (edgeOneSidedShift A) := by
  have heq : edgeOneSidedShift A =
      ⋂ k : ℕ, (fun e : ℕ → A.edges ↦ (e k, e (k + 1))) ⁻¹'
        {p : A.edges × A.edges | p.1.1.2 = p.2.1.1} := by ext e; simp
  rw [heq]
  exact isClosed_iInter fun k ↦
    (isClosed_discrete _).preimage ((continuous_apply k).prodMk (continuous_apply (k + 1)))

/-- `edgeOneSidedShift A` is compact in `ℕ → A.edges` by Tychonoff's theorem. -/
theorem isCompact_edgeOneSidedShift : IsCompact (edgeOneSidedShift A) :=
  (isClosed_edgeOneSidedShift A).isCompact

/-- `edgeInitialShift A` is closed in the product topology on `ℕ → A.edges`. -/
theorem isClosed_edgeInitialShift : IsClosed (edgeInitialShift A) := by
  have heq : edgeInitialShift A =
      ((fun e : ℕ → A.edges ↦ e 0) ⁻¹' {a : A.edges | a.1.1 ∈ A.initial}) ∩
        edgeOneSidedShift A := by ext e; simp
  rw [heq]
  exact ((isClosed_discrete _).preimage (continuous_apply 0)).inter (isClosed_edgeOneSidedShift A)

/-- `edgeInitialShift A` is compact in `ℕ → A.edges` by Tychonoff's theorem. -/
theorem isCompact_edgeInitialShift : IsCompact (edgeInitialShift A) :=
  (isClosed_edgeInitialShift A).isCompact

/-- `edgeTwoSidedShift A` is closed in the product topology on `ℤ → A.edges`. -/
theorem isClosed_edgeTwoSidedShift : IsClosed (edgeTwoSidedShift A) := by
  have heq : edgeTwoSidedShift A =
      ⋂ k : ℤ, (fun e : ℤ → A.edges ↦ (e k, e (k + 1))) ⁻¹'
        {p : A.edges × A.edges | p.1.1.2 = p.2.1.1} := by ext e; simp
  rw [heq]
  exact isClosed_iInter fun k ↦
    (isClosed_discrete _).preimage ((continuous_apply k).prodMk (continuous_apply (k + 1)))

/-- `edgeTwoSidedShift A` is compact in `ℤ → A.edges` by Tychonoff's theorem. -/
theorem isCompact_edgeTwoSidedShift : IsCompact (edgeTwoSidedShift A) :=
  (isClosed_edgeTwoSidedShift A).isCompact

/-- Coordinatewise label coding `edgeLabelNat A` is continuous for the product topologies. -/
theorem continuous_edgeLabelNat : Continuous (edgeLabelNat A) :=
  continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun e : A.edges ↦ (A.label e : ℤ))).comp
      (continuous_apply k)

/-- Coordinatewise label coding `edgeLabelInt A` is continuous for the product topologies. -/
theorem continuous_edgeLabelInt : Continuous (edgeLabelInt A) :=
  continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun e : A.edges ↦ (A.label e : ℤ))).comp
      (continuous_apply k)

end EdgeShiftTopology

section EdgeShiftMeasurable

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] (A : LabeledAutomaton V)

/-- Coordinatewise label coding `edgeLabelNat A` is measurable for the product σ-algebras. -/
theorem measurable_edgeLabelNat : Measurable (edgeLabelNat A) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_of_finite (fun e : A.edges ↦ (A.label e : ℤ))).comp (measurable_pi_apply k)

/-- Coordinatewise label coding `edgeLabelInt A` is measurable for the product σ-algebras. -/
theorem measurable_edgeLabelInt : Measurable (edgeLabelInt A) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_of_finite (fun e : A.edges ↦ (A.label e : ℤ))).comp (measurable_pi_apply k)

end EdgeShiftMeasurable

/-! ### 2. Sofic shift spaces and Tychonoff compactness -/

section SoficShiftSpaces

variable {V : Type*} (A : LabeledAutomaton V)

/-- Every finite prefix `e_0, …, e_{n-1}` (`n ≥ 1`) of `e : ℕ → A.edges` forms a valid edge walk
if and only if consecutive edges are adjacent at every index `k : ℕ`. -/
theorem forall_isEdgeChain_ofFn_iff {e : ℕ → A.edges} :
    (∀ n ≥ 1, IsEdgeChain A (List.ofFn fun i : Fin n ↦ e i)) ↔
      ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1 := by
  refine ⟨fun h k ↦ ?_, fun h n _ ↦ ?_⟩
  · have h0 := (isEdgeChain_iff_getElem A).mp (h (k + 2) (by omega)) k
      (by rw [List.length_ofFn]; omega)
    rwa [List.getElem_ofFn, List.getElem_ofFn] at h0
  · rw [isEdgeChain_iff_getElem]; intro i hi; rw [List.length_ofFn] at hi; simpa using h i

/-- Every finite block `e_m, e_{m+1}, …, e_n` (`m < n`) of `e : ℤ → A.edges` forms a valid edge
walk if and only if consecutive edges are adjacent at every integer index `k : ℤ`. -/
theorem forall_isEdgeChain_int_ofFn_iff {e : ℤ → A.edges} :
    (∀ (m n : ℤ), m < n →
      IsEdgeChain A (List.ofFn fun i : Fin (n - m + 1).toNat ↦ e (m + i))) ↔
      ∀ k : ℤ, (e k).1.2 = (e (k + 1)).1.1 := by
  refine ⟨fun h k ↦ ?_, fun h m n _ ↦ ?_⟩
  · have h0 := (isEdgeChain_iff_getElem A).mp (h k (k + 1) (by omega)) 0
      (by rw [List.length_ofFn]; omega)
    simpa using h0
  · rw [isEdgeChain_iff_getElem]; intro i hi; rw [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    have hidx : m + ((i + 1 : ℕ) : ℤ) = (m + (i : ℤ)) + 1 := by omega
    rw [hidx]; exact h (m + i)

/-- The initial one-sided infinite-word shift space `𝒦_I⁺` associated with `A`: sequences in
`ℕ → ℤ` traced by infinite valid edge paths starting at an initial vertex in `A.initial`. -/
def initialShift : Set (ℕ → ℤ) :=
  {x | ∃ e : ℕ → A.edges,
    (∀ n ≥ 1, IsEdgeChain A (List.ofFn fun i : Fin n ↦ e i)) ∧
      (e 0).1.1 ∈ A.initial ∧ ∀ k : ℕ, x k = (A.label (e k) : ℤ)}

/-- Definitional expansion of `initialShift`. -/
theorem initialShift_def :
    initialShift A =
      {x | ∃ e : ℕ → A.edges,
        (∀ n ≥ 1, IsEdgeChain A (List.ofFn fun i : Fin n ↦ e i)) ∧
          (e 0).1.1 ∈ A.initial ∧ ∀ k : ℕ, x k = (A.label (e k) : ℤ)} := by rfl

/-- `initialShift A` is the image of `edgeInitialShift A` under `edgeLabelNat A`. -/
theorem initialShift_eq_image_edgeInitialShift :
    initialShift A = edgeLabelNat A '' edgeInitialShift A := by
  ext x
  simp only [initialShift, mem_ofPred_eq, forall_isEdgeChain_ofFn_iff, mem_image,
    mem_edgeInitialShift_iff, funext_iff, edgeLabelNat_apply]
  exact ⟨fun ⟨e, hch, hi, hx⟩ ↦ ⟨e, ⟨hi, hch⟩, fun k ↦ (hx k).symm⟩,
    fun ⟨e, ⟨hi, hch⟩, hx⟩ ↦ ⟨e, hch, hi, fun k ↦ (hx k).symm⟩⟩

@[simp, grind =] theorem mem_initialShift_iff {x : ℕ → ℤ} :
    x ∈ initialShift A ↔
      ∃ e : ℕ → A.edges,
        (e 0).1.1 ∈ A.initial ∧ (∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1) ∧
          ∀ k : ℕ, x k = (A.label (e k) : ℤ) := by
  rw [initialShift_eq_image_edgeInitialShift]; simp [funext_iff, eq_comm, and_assoc]

/-- The one-sided sofic shift space `𝒦⁺` associated with `A`: sequences in `ℕ → ℤ` traced by
infinite valid edge paths in `A`. -/
def oneSidedShift : Set (ℕ → ℤ) :=
  {x | ∃ e : ℕ → A.edges,
    (∀ n ≥ 1, IsEdgeChain A (List.ofFn fun i : Fin n ↦ e i)) ∧
      ∀ k : ℕ, x k = (A.label (e k) : ℤ)}

/-- Definitional expansion of `oneSidedShift`. -/
theorem oneSidedShift_def :
    oneSidedShift A =
      {x | ∃ e : ℕ → A.edges,
        (∀ n ≥ 1, IsEdgeChain A (List.ofFn fun i : Fin n ↦ e i)) ∧
          ∀ k : ℕ, x k = (A.label (e k) : ℤ)} := by rfl

/-- `oneSidedShift A` is the image of `edgeOneSidedShift A` under `edgeLabelNat A`. -/
theorem oneSidedShift_eq_image_edgeOneSidedShift :
    oneSidedShift A = edgeLabelNat A '' edgeOneSidedShift A := by
  ext x
  simp only [oneSidedShift, mem_ofPred_eq, forall_isEdgeChain_ofFn_iff, mem_image,
    mem_edgeOneSidedShift_iff, funext_iff, edgeLabelNat_apply, eq_comm]

@[simp, grind =] theorem mem_oneSidedShift_iff {x : ℕ → ℤ} :
    x ∈ oneSidedShift A ↔
      ∃ e : ℕ → A.edges,
        (∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1) ∧ ∀ k : ℕ, x k = (A.label (e k) : ℤ) := by
  rw [oneSidedShift_eq_image_edgeOneSidedShift]; simp [funext_iff, eq_comm]

/-- Every sequence in `initialShift A` belongs to `oneSidedShift A`. -/
theorem initialShift_subset_oneSidedShift : initialShift A ⊆ oneSidedShift A := by
  rw [initialShift_eq_image_edgeInitialShift, oneSidedShift_eq_image_edgeOneSidedShift]
  exact image_mono (edgeInitialShift_subset_edgeOneSidedShift A)

/-- The two-sided sofic shift space `𝒦` associated with `A`: bi-infinite integer sequences traced
by bi-infinite valid edge paths in `A`. -/
def twoSidedShift : Set (ℤ → ℤ) :=
  {x | ∃ e : ℤ → A.edges,
    (∀ (m n : ℤ), m < n →
      IsEdgeChain A (List.ofFn fun i : Fin (n - m + 1).toNat ↦ e (m + i))) ∧
      ∀ k : ℤ, x k = (A.label (e k) : ℤ)}

/-- Definitional expansion of `twoSidedShift`. -/
theorem twoSidedShift_def :
    twoSidedShift A =
      {x | ∃ e : ℤ → A.edges,
        (∀ (m n : ℤ), m < n →
          IsEdgeChain A (List.ofFn fun i : Fin (n - m + 1).toNat ↦ e (m + i))) ∧
          ∀ k : ℤ, x k = (A.label (e k) : ℤ)} := by rfl

/-- `twoSidedShift A` is the image of `edgeTwoSidedShift A` under `edgeLabelInt A`. -/
theorem twoSidedShift_eq_image_edgeTwoSidedShift :
    twoSidedShift A = edgeLabelInt A '' edgeTwoSidedShift A := by
  ext x
  simp only [twoSidedShift, mem_ofPred_eq, forall_isEdgeChain_int_ofFn_iff, mem_image,
    mem_edgeTwoSidedShift_iff, funext_iff, edgeLabelInt_apply, eq_comm]

@[simp, grind =] theorem mem_twoSidedShift_iff {x : ℤ → ℤ} :
    x ∈ twoSidedShift A ↔
      ∃ e : ℤ → A.edges,
        (∀ k : ℤ, (e k).1.2 = (e (k + 1)).1.1) ∧ ∀ k : ℤ, x k = (A.label (e k) : ℤ) := by
  rw [twoSidedShift_eq_image_edgeTwoSidedShift]; simp [funext_iff, eq_comm]

/-- `initialShift A` is compact in `ℕ → ℤ`. -/
theorem isCompact_initialShift : IsCompact (initialShift A) := by
  let _ : TopologicalSpace V := ⊥; have : DiscreteTopology V := ⟨rfl⟩
  rw [initialShift_eq_image_edgeInitialShift]
  exact (isCompact_edgeInitialShift A).image (continuous_edgeLabelNat A)

/-- `initialShift A` is closed in `ℕ → ℤ`. -/
theorem isClosed_initialShift : IsClosed (initialShift A) := (isCompact_initialShift A).isClosed

/-- `initialShift A` is a Borel measurable subset of `ℕ → ℤ`. -/
theorem measurableSet_initialShift : MeasurableSet (initialShift A) :=
  (isClosed_initialShift A).measurableSet

/-- `oneSidedShift A` is compact in `ℕ → ℤ`. -/
theorem isCompact_oneSidedShift : IsCompact (oneSidedShift A) := by
  let _ : TopologicalSpace V := ⊥; have : DiscreteTopology V := ⟨rfl⟩
  rw [oneSidedShift_eq_image_edgeOneSidedShift]
  exact (isCompact_edgeOneSidedShift A).image (continuous_edgeLabelNat A)

/-- `oneSidedShift A` is closed in `ℕ → ℤ`. -/
theorem isClosed_oneSidedShift : IsClosed (oneSidedShift A) := (isCompact_oneSidedShift A).isClosed

/-- `oneSidedShift A` is a Borel measurable subset of `ℕ → ℤ`. -/
theorem measurableSet_oneSidedShift : MeasurableSet (oneSidedShift A) :=
  (isClosed_oneSidedShift A).measurableSet

/-- `twoSidedShift A` is compact in `ℤ → ℤ`. -/
theorem isCompact_twoSidedShift : IsCompact (twoSidedShift A) := by
  let _ : TopologicalSpace V := ⊥; have : DiscreteTopology V := ⟨rfl⟩
  rw [twoSidedShift_eq_image_edgeTwoSidedShift]
  exact (isCompact_edgeTwoSidedShift A).image (continuous_edgeLabelInt A)

/-- `twoSidedShift A` is closed in `ℤ → ℤ`. -/
theorem isClosed_twoSidedShift : IsClosed (twoSidedShift A) := (isCompact_twoSidedShift A).isClosed

/-- `twoSidedShift A` is a Borel measurable subset of `ℤ → ℤ`. -/
theorem measurableSet_twoSidedShift : MeasurableSet (twoSidedShift A) :=
  (isClosed_twoSidedShift A).measurableSet

/-- Subtype compactness instance on `↥(initialShift A)`. -/
instance instCompactSpaceInitialShift : CompactSpace (initialShift A) :=
  isCompact_iff_compactSpace.mp (isCompact_initialShift A)

/-- Subtype compactness instance on `↥(oneSidedShift A)`. -/
instance instCompactSpaceOneSidedShift : CompactSpace (oneSidedShift A) :=
  isCompact_iff_compactSpace.mp (isCompact_oneSidedShift A)

/-- Subtype compactness instance on `↥(twoSidedShift A)`. -/
instance instCompactSpaceTwoSidedShift : CompactSpace (twoSidedShift A) :=
  isCompact_iff_compactSpace.mp (isCompact_twoSidedShift A)

/-- Every coordinate of a sequence in `oneSidedShift A` belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mem_oneSidedShift {x : ℕ → ℤ} (hx : x ∈ oneSidedShift A) (k : ℕ) :
    x k ∈ A.alphabet := by
  obtain ⟨e, _, hlbl⟩ := (mem_oneSidedShift_iff A).mp hx; rw [hlbl k]; exact (A.label (e k)).2

/-- Every coordinate of a sequence in `initialShift A` belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mem_initialShift {x : ℕ → ℤ} (hx : x ∈ initialShift A) (k : ℕ) :
    x k ∈ A.alphabet :=
  mem_alphabet_of_mem_oneSidedShift A (initialShift_subset_oneSidedShift A hx) k

/-- Every coordinate of a sequence in `twoSidedShift A` belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mem_twoSidedShift {x : ℤ → ℤ} (hx : x ∈ twoSidedShift A) (k : ℤ) :
    x k ∈ A.alphabet := by
  obtain ⟨e, _, hlbl⟩ := (mem_twoSidedShift_iff A).mp hx; rw [hlbl k]; exact (A.label (e k)).2

/-! ### 3. König compactness, walk extension, and finite-block characterizations -/

private noncomputable def nextOutEdge (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges)
    (d : A.edges) : A.edges :=
  ⟨(d.1.2, (hout d.1.2).choose), (hout d.1.2).choose_spec⟩

private theorem fst_nextOutEdge (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges) (d : A.edges) :
    (nextOutEdge A hout d).1.1 = d.1.2 := rfl

private noncomputable def prevInEdge (hin : ∀ v : V, ∃ u : V, (u, v) ∈ A.edges)
    (d : A.edges) : A.edges :=
  ⟨((hin d.1.1).choose, d.1.1), (hin d.1.1).choose_spec⟩

private theorem snd_prevInEdge (hin : ∀ v : V, ∃ u : V, (u, v) ∈ A.edges) (d : A.edges) :
    (prevInEdge A hin d).1.2 = d.1.1 := rfl

/-- If every vertex of `A` has an outgoing edge, every non-empty finite valid walk `p` extends to an
infinite edge walk in `edgeOneSidedShift A` with prefix `p`. -/
theorem exists_edgeOneSidedShift_extending_walk (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges)
    {p : List A.edges} (hp : p ≠ []) (hch : IsEdgeChain A p) :
    ∃ e ∈ edgeOneSidedShift A, List.ofFn (fun i : Fin p.length ↦ e i) = p := by
  have hlen_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
  let lastE : A.edges := p.getLast hp
  let e : ℕ → A.edges := fun k ↦
    if hk : k < p.length then p[k]
    else (nextOutEdge A hout)^[k - (p.length - 1)] lastE
  refine ⟨e, ?_, ?_⟩
  · rw [mem_edgeOneSidedShift_iff]
    intro k
    by_cases hk1 : k + 1 < p.length
    · have hk : k < p.length := by omega
      simp only [e, hk, hk1, ↓reduceDIte]
      exact (isEdgeChain_iff_getElem A).mp hch k hk1
    · by_cases hk : k < p.length
      · have hsub : k + 1 - (p.length - 1) = 1 := by omega
        simp only [e, hk, hk1, ↓reduceDIte, hsub, Function.iterate_one, fst_nextOutEdge]
        have hlast : lastE = p[k] := by
          dsimp only [lastE]; rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast]
      · have hsub : k + 1 - (p.length - 1) = (k - (p.length - 1)) + 1 := by omega
        simp only [e, hk, hk1, ↓reduceDIte, hsub, Function.iterate_succ_apply', fst_nextOutEdge]
  · apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.length_ofFn] at hi
    simp [e]

/-- If every vertex of `A` has an outgoing edge, every non-empty finite valid walk `p` starting in
`A.initial` extends to an infinite edge walk in `edgeInitialShift A` with prefix `p`. -/
theorem exists_edgeInitialShift_extending_walk (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges)
    {p : List A.edges} (hp : p ≠ []) (hch : IsEdgeChain A p) (hi : (p.head hp).1.1 ∈ A.initial) :
    ∃ e ∈ edgeInitialShift A, List.ofFn (fun i : Fin p.length ↦ e i) = p := by
  obtain ⟨e, he_one, hpre⟩ := exists_edgeOneSidedShift_extending_walk A hout hp hch
  refine ⟨e, ⟨?_, he_one⟩, hpre⟩
  have hlen_pos : 0 < p.length := List.length_pos_iff.mpr hp
  have he0 : e 0 = p.head hp := by
    have hget := congrArg (fun l : List A.edges ↦ l[0]?) hpre
    rw [List.getElem?_ofFn] at hget
    simp only [hlen_pos, ↓reduceDIte, List.head_eq_getElem] at hget ⊢
    exact Option.some.inj (hget.trans (List.getElem?_eq_getElem hlen_pos))
  rwa [he0]

/-- If every vertex of `A` has an incoming edge, every one-sided infinite edge walk `e` extends
backwards from any integer anchor `m : ℤ` to a bi-infinite edge walk `e' ∈ edgeTwoSidedShift A`
satisfying `e' (m + k) = e k` for all `k : ℕ`. -/
theorem exists_edgeTwoSidedShift_extending_oneSided (hin : ∀ v : V, ∃ u : V, (u, v) ∈ A.edges)
    (m : ℤ) {e : ℕ → A.edges} (he : e ∈ edgeOneSidedShift A) :
    ∃ e' ∈ edgeTwoSidedShift A, ∀ k : ℕ, e' (m + k) = e k := by
  let e' : ℤ → A.edges := fun k ↦
    if m ≤ k then e (k - m).toNat
    else (prevInEdge A hin)^[(m - k).toNat] (e 0)
  refine ⟨e', ?_, fun k ↦ ?_⟩
  · rw [mem_edgeTwoSidedShift_iff]
    intro k
    by_cases hmk : m ≤ k
    · have hmk1 : m ≤ k + 1 := by omega
      have hsub : (k + 1 - m).toNat = (k - m).toNat + 1 := by omega
      simp only [e', hmk, hmk1, ↓reduceIte, hsub]
      exact he (k - m).toNat
    · by_cases hmk1 : m ≤ k + 1
      · have hkeq : m - k = 1 := by omega
        have hk1eq : k + 1 - m = 0 := by omega
        simp only [e', hmk, hmk1, ↓reduceIte, hkeq, hk1eq]
        exact snd_prevInEdge A hin (e 0)
      · have hsub : (m - k).toNat = (m - (k + 1)).toNat + 1 := by omega
        simp only [e', hmk, hmk1, ↓reduceIte, hsub, Function.iterate_succ_apply', snd_prevInEdge]
  · have hmk : m ≤ m + (k : ℤ) := by omega
    have hsub : (m + (k : ℤ) - m).toNat = k := by omega
    simp only [e', hmk, ↓reduceIte, hsub]

/-- If every vertex of `A` has both incoming and outgoing edges, every non-empty finite valid walk
`p` extends from any integer anchor `m : ℤ` to a bi-infinite edge walk in `edgeTwoSidedShift A`. -/
theorem exists_edgeTwoSidedShift_extending_walk (hin : ∀ v : V, ∃ u : V, (u, v) ∈ A.edges)
    (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges) (m : ℤ) {p : List A.edges} (hp : p ≠ [])
    (hch : IsEdgeChain A p) :
    ∃ e ∈ edgeTwoSidedShift A, List.ofFn (fun i : Fin p.length ↦ e (m + i)) = p := by
  obtain ⟨e₀, he₀, hpre₀⟩ := exists_edgeOneSidedShift_extending_walk A hout hp hch
  obtain ⟨e, he, hext⟩ := exists_edgeTwoSidedShift_extending_oneSided A hin m he₀
  exact ⟨e, he, by simpa [hext] using hpre₀⟩

private theorem koenig_nat_edge_exists [TopologicalSpace V] [T1Space V] {S : Set (ℕ → A.edges)}
    (hS_closed : IsClosed S) (hS_compact : IsCompact S) {x : ℕ → ℤ}
    (hpre : ∀ n ≥ 1, ∃ e ∈ S, ∀ i < n, (A.label (e i) : ℤ) = x i) :
    ∃ e ∈ S, ∀ k : ℕ, x k = (A.label (e k) : ℤ) := by
  let F : ℕ → Set (ℕ → A.edges) := fun n ↦ S ∩ {e | ∀ i < n, (A.label (e i) : ℤ) = x i}
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ by
    have heq : {e : ℕ → A.edges | ∀ i < n, (A.label (e i) : ℤ) = x i} =
        ⋂ (i : ℕ) (_ : i < n),
          (fun e : ℕ → A.edges ↦ e i) ⁻¹' {a : A.edges | (A.label a : ℤ) = x i} := by
      ext e; simp
    rw [show F n = S ∩ _ from rfl, heq]
    exact hS_closed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      (isClosed_discrete _).preimage (continuous_apply i))
  have hF_nonempty : ∀ n, (F n).Nonempty := fun n ↦ by
    obtain ⟨e, heS, hel⟩ := hpre (max n 1) (le_max_right n 1)
    exact ⟨e, heS, fun i hi ↦ hel i (by omega)⟩
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun _ _ ⟨heS, hel⟩ ↦
    ⟨heS, fun i hi ↦ hel i (by omega)⟩
  have hF0_compact : IsCompact (F 0) :=
    hS_compact.of_isClosed_subset (hF_closed 0) inter_subset_left
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hF_anti hF_nonempty hF0_compact hF_closed
  rw [mem_iInter] at he
  exact ⟨e, (he 0).1, fun k ↦ ((he (k + 1)).2 k (by omega)).symm⟩

private theorem label_eq_of_ofFn_prefix {n : ℕ} {p : List A.edges} {e : ℕ → A.edges} {x : ℕ → ℤ}
    (hp_len : p.length = n) (he_pre : List.ofFn (fun i : Fin p.length ↦ e i) = p)
    (hword : walkWord A p = List.ofFn (fun i : Fin n ↦ x i)) {i : ℕ} (hi : i < n) :
    (A.label (e i) : ℤ) = x i := by
  have hi_lt : i < p.length := by omega
  have hei : e i = p[i] := by
    have hget := congrArg (fun l : List A.edges ↦ l[i]?) he_pre
    rw [List.getElem?_ofFn] at hget
    simp only [hi_lt, ↓reduceDIte] at hget
    exact Option.some.inj (hget.trans (List.getElem?_eq_getElem hi_lt))
  have hwi := congrArg (fun l : List ℤ ↦ l[i]?) hword
  rw [List.getElem?_eq_getElem (by simp [hp_len, hi]), List.getElem?_ofFn] at hwi
  simp only [hi, ↓reduceDIte, getElem_walkWord, Option.some.injEq] at hwi
  rwa [hei]

/-- König finite-prefix characterization of `initialShift A` when every vertex has an outgoing edge:
`x ∈ initialShift A` if and only if every positive-length prefix of `x` is traced by a valid walk
starting in `A.initial`. -/
theorem mem_initialShift_iff_forall_prefix (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges)
    {x : ℕ → ℤ} :
    x ∈ initialShift A ↔
      ∀ n ≥ 1, ∃ p : List A.edges, ∃ hp : p ≠ [],
        p.length = n ∧ IsEdgeChain A p ∧ (p.head hp).1.1 ∈ A.initial ∧
          walkWord A p = List.ofFn (fun i : Fin n ↦ x i) := by
  constructor
  · intro hx n hn
    obtain ⟨e, hi, hch, hlbl⟩ := (mem_initialShift_iff A).mp hx
    let p : List A.edges := List.ofFn fun i : Fin n ↦ e i
    have hp_len : p.length = n := List.length_ofFn
    have hp : p ≠ [] := by intro h; rw [h, List.length_nil] at hp_len; omega
    refine ⟨p, hp, hp_len, (forall_isEdgeChain_ofFn_iff A).mpr hch n hn, ?_, ?_⟩
    · rw [List.head_eq_getElem]; simpa [p] using hi
    · apply List.ext_getElem (by simp [hp_len]); intro i _ _; simp [p, hlbl]
  · intro hpre
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    obtain ⟨e, ⟨hi, hch⟩, hlbl⟩ := koenig_nat_edge_exists A (isClosed_edgeInitialShift A)
      (isCompact_edgeInitialShift A) fun n hn ↦ by
        obtain ⟨p, hp, hp_len, hch, hi, hword⟩ := hpre n hn
        obtain ⟨e, he_init, he_pre⟩ := exists_edgeInitialShift_extending_walk A hout hp hch hi
        exact ⟨e, he_init, fun i hin_lt ↦ label_eq_of_ofFn_prefix A hp_len he_pre hword hin_lt⟩
    exact (mem_initialShift_iff A).mpr ⟨e, hi, hch, hlbl⟩

/-- König finite-prefix characterization of `oneSidedShift A` when every vertex has an outgoing
edge: `x ∈ oneSidedShift A` if and only if every positive-length prefix of `x` is traced by a valid
walk in `A`. -/
theorem mem_oneSidedShift_iff_forall_prefix (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges)
    {x : ℕ → ℤ} :
    x ∈ oneSidedShift A ↔
      ∀ n ≥ 1, ∃ p : List A.edges,
        p.length = n ∧ IsEdgeChain A p ∧ walkWord A p = List.ofFn (fun i : Fin n ↦ x i) := by
  constructor
  · intro hx n hn
    obtain ⟨e, hch, hlbl⟩ := (mem_oneSidedShift_iff A).mp hx
    let p : List A.edges := List.ofFn fun i : Fin n ↦ e i
    refine ⟨p, List.length_ofFn, (forall_isEdgeChain_ofFn_iff A).mpr hch n hn, ?_⟩
    apply List.ext_getElem (by simp [p]); intro i _ _; simp [p, hlbl]
  · intro hpre
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    obtain ⟨e, hch, hlbl⟩ := koenig_nat_edge_exists A (isClosed_edgeOneSidedShift A)
      (isCompact_edgeOneSidedShift A) fun n hn ↦ by
        obtain ⟨p, hp_len, hch, hword⟩ := hpre n hn
        have hp : p ≠ [] := by intro h; rw [h, List.length_nil] at hp_len; omega
        obtain ⟨e, he_one, he_pre⟩ := exists_edgeOneSidedShift_extending_walk A hout hp hch
        exact ⟨e, he_one, fun i hin_lt ↦ label_eq_of_ofFn_prefix A hp_len he_pre hword hin_lt⟩
    exact (mem_oneSidedShift_iff A).mpr ⟨e, hch, hlbl⟩

/-- König finite-block characterization of `twoSidedShift A` when every vertex has both incoming and
outgoing edges: `x ∈ twoSidedShift A` if and only if every finite block `x_m, …, x_n` (`m ≤ n`) is
traced by a valid walk in `A`. -/
theorem mem_twoSidedShift_iff_forall_Icc (hin : ∀ v : V, ∃ u : V, (u, v) ∈ A.edges)
    (hout : ∀ v : V, ∃ w : V, (v, w) ∈ A.edges) {x : ℤ → ℤ} :
    x ∈ twoSidedShift A ↔
      ∀ (m n : ℤ), m ≤ n →
        ∃ p : List A.edges, p.length = (n - m + 1).toNat ∧ IsEdgeChain A p ∧
          walkWord A p = List.ofFn (fun i : Fin (n - m + 1).toNat ↦ x (m + i)) := by
  constructor
  · intro hx m n _
    obtain ⟨e, hch, hlbl⟩ := (mem_twoSidedShift_iff A).mp hx
    let p : List A.edges := List.ofFn fun i : Fin (n - m + 1).toNat ↦ e (m + i)
    refine ⟨p, List.length_ofFn, ?_, ?_⟩
    · rw [isEdgeChain_iff_getElem]
      intro i hi
      rw [List.length_ofFn] at hi
      simp only [p, List.getElem_ofFn]
      have hidx : m + ((i + 1 : ℕ) : ℤ) = (m + (i : ℤ)) + 1 := by omega
      rw [hidx]; exact hch (m + i)
    · apply List.ext_getElem (by simp [p]); intro i _ _; simp [p, hlbl]
  · intro hblk
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    let G : ℕ → Set (ℤ → A.edges) := fun r ↦
      edgeTwoSidedShift A ∩
        {e | ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → (A.label (e k) : ℤ) = x k}
    have hG_closed : ∀ r, IsClosed (G r) := fun r ↦ by
      have heq : {e : ℤ → A.edges |
          ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) → (A.label (e k) : ℤ) = x k} =
          ⋂ (k : ℤ) (_ : -(r : ℤ) ≤ k) (_ : k ≤ (r : ℤ)),
            (fun e : ℤ → A.edges ↦ e k) ⁻¹' {a : A.edges | (A.label a : ℤ) = x k} := by
        ext e; simp
      rw [show G r = edgeTwoSidedShift A ∩ _ from rfl, heq]
      exact (isClosed_edgeTwoSidedShift A).inter
        (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          (isClosed_discrete _).preimage (continuous_apply k))
    have hG_nonempty : ∀ r, (G r).Nonempty := fun r ↦ by
      obtain ⟨p, hp_len, hch, hword⟩ := hblk (-(r : ℤ)) (r : ℤ) (by omega)
      have hp : p ≠ [] := by intro h; rw [h, List.length_nil] at hp_len; omega
      obtain ⟨e, he_two, he_pre⟩ :=
        exists_edgeTwoSidedShift_extending_walk A hin hout (-(r : ℤ)) hp hch
      refine ⟨e, he_two, fun k hk_lo hk_hi ↦ ?_⟩
      let idx : ℕ := (k - -(r : ℤ)).toNat
      have hidx_lt : idx < p.length := by omega
      have hk_eq : -(r : ℤ) + (idx : ℤ) = k := by omega
      have hei : e k = p[idx] := by
        rw [← hk_eq]
        have hget := congrArg (fun l : List A.edges ↦ l[idx]?) he_pre
        rw [List.getElem?_ofFn] at hget
        simp only [hidx_lt, ↓reduceDIte] at hget
        exact Option.some.inj (hget.trans (List.getElem?_eq_getElem hidx_lt))
      have hwi := congrArg (fun l : List ℤ ↦ l[idx]?) hword
      have hidx_lt' : idx < ((r : ℤ) - -(r : ℤ) + 1).toNat := by omega
      rw [List.getElem?_eq_getElem (by rw [length_walkWord]; exact hidx_lt),
        List.getElem?_ofFn] at hwi
      simp only [hidx_lt', ↓reduceDIte, getElem_walkWord, hk_eq, Option.some.injEq] at hwi
      rwa [hei]
    have hG_anti : ∀ r, G (r + 1) ⊆ G r := fun _ _ ⟨he_two, he_lbl⟩ ↦
      ⟨he_two, fun k hlo hhi ↦ he_lbl k (by omega) (by omega)⟩
    have hG0_compact : IsCompact (G 0) :=
      (isCompact_edgeTwoSidedShift A).of_isClosed_subset (hG_closed 0) inter_subset_left
    obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed G
      hG_anti hG_nonempty hG0_compact hG_closed
    rw [mem_iInter] at he
    exact (mem_twoSidedShift_iff A).mpr
      ⟨e, (he 0).1, fun k ↦ ((he k.natAbs).2 k (by omega) (by omega)).symm⟩

/-- Under `(transitionMatrixReal A).IsIrreducible`, every vertex `v : V` has both an incoming edge
and an outgoing edge in `A.edges`. -/
theorem exists_in_out_edge_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (v : V) :
    (∃ u : V, (u, v) ∈ A.edges) ∧ (∃ w : V, (v, w) ∈ A.edges) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨k, hk_pos, hk_entry⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrixReal_nonneg A)).mp hirr v v
  rw [transitionMatrixReal_pow_apply, Nat.cast_pos] at hk_entry
  obtain ⟨p, hp, _, _, hhead, hlast⟩ :=
    (transitionMatrix_pow_apply_pos_iff A hk_pos v v).mp hk_entry
  refine ⟨⟨(p.getLast hp).1.1, ?_⟩, ⟨(p.head hp).1.2, ?_⟩⟩
  · have hmem := (p.getLast hp).2; rwa [← hlast]
  · have hmem := (p.head hp).2; rwa [← hhead]

/-- Under `(transitionMatrixReal A).IsPrimitive`, every vertex `v : V` has both an incoming edge and
an outgoing edge in `A.edges`. -/
theorem exists_in_out_edge_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) (v : V) :
    (∃ u : V, (u, v) ∈ A.edges) ∧ (∃ w : V, (v, w) ∈ A.edges) :=
  exists_in_out_edge_of_isIrreducible A hprim.isIrreducible v

/-- König finite-prefix characterization of `initialShift A` for an irreducible automaton. -/
theorem mem_initialShift_iff_forall_prefix_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {x : ℕ → ℤ} :
    x ∈ initialShift A ↔
      ∀ n ≥ 1, ∃ p : List A.edges, ∃ hp : p ≠ [],
        p.length = n ∧ IsEdgeChain A p ∧ (p.head hp).1.1 ∈ A.initial ∧
          walkWord A p = List.ofFn (fun i : Fin n ↦ x i) :=
  mem_initialShift_iff_forall_prefix A (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).2)

/-- König finite-prefix characterization of `initialShift A` for a primitive automaton. -/
theorem mem_initialShift_iff_forall_prefix_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {x : ℕ → ℤ} :
    x ∈ initialShift A ↔
      ∀ n ≥ 1, ∃ p : List A.edges, ∃ hp : p ≠ [],
        p.length = n ∧ IsEdgeChain A p ∧ (p.head hp).1.1 ∈ A.initial ∧
          walkWord A p = List.ofFn (fun i : Fin n ↦ x i) :=
  mem_initialShift_iff_forall_prefix_of_isIrreducible A hprim.isIrreducible

/-- König finite-prefix characterization of `oneSidedShift A` for an irreducible automaton. -/
theorem mem_oneSidedShift_iff_forall_prefix_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {x : ℕ → ℤ} :
    x ∈ oneSidedShift A ↔
      ∀ n ≥ 1, ∃ p : List A.edges,
        p.length = n ∧ IsEdgeChain A p ∧ walkWord A p = List.ofFn (fun i : Fin n ↦ x i) :=
  mem_oneSidedShift_iff_forall_prefix A (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).2)

/-- König finite-prefix characterization of `oneSidedShift A` for a primitive automaton. -/
theorem mem_oneSidedShift_iff_forall_prefix_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {x : ℕ → ℤ} :
    x ∈ oneSidedShift A ↔
      ∀ n ≥ 1, ∃ p : List A.edges,
        p.length = n ∧ IsEdgeChain A p ∧ walkWord A p = List.ofFn (fun i : Fin n ↦ x i) :=
  mem_oneSidedShift_iff_forall_prefix_of_isIrreducible A hprim.isIrreducible

/-- König finite-block characterization of `twoSidedShift A` for an irreducible automaton. -/
theorem mem_twoSidedShift_iff_forall_Icc_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) {x : ℤ → ℤ} :
    x ∈ twoSidedShift A ↔
      ∀ (m n : ℤ), m ≤ n →
        ∃ p : List A.edges, p.length = (n - m + 1).toNat ∧ IsEdgeChain A p ∧
          walkWord A p = List.ofFn (fun i : Fin (n - m + 1).toNat ↦ x (m + i)) :=
  mem_twoSidedShift_iff_forall_Icc A
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).1)
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).2)

/-- König finite-block characterization of `twoSidedShift A` for a primitive automaton. -/
theorem mem_twoSidedShift_iff_forall_Icc_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) {x : ℤ → ℤ} :
    x ∈ twoSidedShift A ↔
      ∀ (m n : ℤ), m ≤ n →
        ∃ p : List A.edges, p.length = (n - m + 1).toNat ∧ IsEdgeChain A p ∧
          walkWord A p = List.ofFn (fun i : Fin (n - m + 1).toNat ↦ x (m + i)) :=
  mem_twoSidedShift_iff_forall_Icc_of_isIrreducible A hprim.isIrreducible

/-- For an irreducible automaton on a nonempty vertex type, `oneSidedShift A` is nonempty. -/
theorem nonempty_oneSidedShift_of_isIrreducible [Finite V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) : (oneSidedShift A).Nonempty := by
  let v₀ : V := Classical.arbitrary V
  obtain ⟨w₀, hw₀⟩ := (exists_in_out_edge_of_isIrreducible A hirr v₀).2
  obtain ⟨e, he, _⟩ := exists_edgeOneSidedShift_extending_walk A
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).2) (p := [⟨(v₀, w₀), hw₀⟩])
    (List.cons_ne_nil _ _) (isEdgeChain_singleton A _)
  rw [oneSidedShift_eq_image_edgeOneSidedShift]; exact ⟨edgeLabelNat A e, e, he, rfl⟩

/-- For a primitive automaton on a nonempty vertex type, `oneSidedShift A` is nonempty. -/
theorem nonempty_oneSidedShift_of_isPrimitive [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) : (oneSidedShift A).Nonempty :=
  nonempty_oneSidedShift_of_isIrreducible A hprim.isIrreducible

/-- For an irreducible automaton on a nonempty vertex type, `twoSidedShift A` is nonempty. -/
theorem nonempty_twoSidedShift_of_isIrreducible [Finite V] [Nonempty V]
    (hirr : (transitionMatrixReal A).IsIrreducible) : (twoSidedShift A).Nonempty := by
  let v₀ : V := Classical.arbitrary V
  obtain ⟨w₀, hw₀⟩ := (exists_in_out_edge_of_isIrreducible A hirr v₀).2
  obtain ⟨e, he, _⟩ := exists_edgeTwoSidedShift_extending_walk A
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).1)
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).2) 0
    (p := [⟨(v₀, w₀), hw₀⟩]) (List.cons_ne_nil _ _) (isEdgeChain_singleton A _)
  rw [twoSidedShift_eq_image_edgeTwoSidedShift]; exact ⟨edgeLabelInt A e, e, he, rfl⟩

/-- For a primitive automaton on a nonempty vertex type, `twoSidedShift A` is nonempty. -/
theorem nonempty_twoSidedShift_of_isPrimitive [Fintype V] [DecidableEq V] [Nonempty V]
    (hprim : (transitionMatrixReal A).IsPrimitive) : (twoSidedShift A).Nonempty :=
  nonempty_twoSidedShift_of_isIrreducible A hprim.isIrreducible

/-- For an irreducible automaton with `A.initial.Nonempty`, `initialShift A` is nonempty. -/
theorem nonempty_initialShift_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    (initialShift A).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hI
  obtain ⟨w₀, hw₀⟩ := (exists_in_out_edge_of_isIrreducible A hirr u₀).2
  obtain ⟨e, he, _⟩ := exists_edgeInitialShift_extending_walk A
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).2) (p := [⟨(u₀, w₀), hw₀⟩])
    (List.cons_ne_nil _ _) (isEdgeChain_singleton A _) hu₀
  rw [initialShift_eq_image_edgeInitialShift]; exact ⟨edgeLabelNat A e, e, he, rfl⟩

/-- For a primitive automaton with `A.initial.Nonempty`, `initialShift A` is nonempty. -/
theorem nonempty_initialShift_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty) :
    (initialShift A).Nonempty :=
  nonempty_initialShift_of_isIrreducible A hprim.isIrreducible hI

/-! ### 4. Shift transformations, positive-coordinate projection, inclusion, and finite union -/

/-- `oneSidedShift A` is invariant under the left shift `x ↦ (x (k + 1))_{k ∈ ℕ}`. -/
theorem shift_mem_oneSidedShift {x : ℕ → ℤ} (hx : x ∈ oneSidedShift A) :
    (fun k ↦ x (k + 1)) ∈ oneSidedShift A := by
  obtain ⟨e, hch, hlbl⟩ := (mem_oneSidedShift_iff A).mp hx
  exact (mem_oneSidedShift_iff A).mpr ⟨fun k ↦ e (k + 1), fun k ↦ hch (k + 1), fun k ↦ hlbl (k + 1)⟩

/-- `oneSidedShift A` is invariant under `n`-fold shift `x ↦ (x (k + n))_{k ∈ ℕ}`. -/
theorem iterate_shift_mem_oneSidedShift {x : ℕ → ℤ} (hx : x ∈ oneSidedShift A) (n : ℕ) :
    (fun k ↦ x (k + n)) ∈ oneSidedShift A := by
  obtain ⟨e, hch, hlbl⟩ := (mem_oneSidedShift_iff A).mp hx
  exact (mem_oneSidedShift_iff A).mpr
    ⟨fun k ↦ e (k + n), fun k ↦ by simpa [Nat.add_right_comm] using hch (k + n),
      fun k ↦ hlbl (k + n)⟩

/-- The one-sided shift transformation `σ⁺ : oneSidedShift A → oneSidedShift A` sending
`(x_k)_{k ∈ ℕ}` to `(x_{k+1})_{k ∈ ℕ}`. -/
def shiftPlus (x : oneSidedShift A) : oneSidedShift A :=
  ⟨fun k ↦ x.1 (k + 1), shift_mem_oneSidedShift A x.2⟩

/-- Definitional expansion of `shiftPlus`. -/
theorem shiftPlus_def (x : oneSidedShift A) :
    shiftPlus A x = ⟨fun k ↦ x.1 (k + 1), shift_mem_oneSidedShift A x.2⟩ := by rfl

@[simp, grind =] theorem coe_shiftPlus_apply (x : oneSidedShift A) (k : ℕ) :
    (shiftPlus A x).1 k = x.1 (k + 1) := by rfl

/-- `shiftPlus A` is continuous. -/
theorem continuous_shiftPlus : Continuous (shiftPlus A) :=
  Continuous.subtype_mk
    (continuous_pi fun k ↦
      (continuous_apply (k + 1)).comp (continuous_subtype_val (p := (· ∈ oneSidedShift A)))) _

/-- `shiftPlus A` is Borel measurable. -/
theorem measurable_shiftPlus : Measurable (shiftPlus A) := (continuous_shiftPlus A).measurable

@[simp, grind =] theorem coe_shiftPlus_iterate_apply (n : ℕ) (x : oneSidedShift A) (k : ℕ) :
    ((shiftPlus A)^[n] x).1 k = x.1 (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coe_shiftPlus_apply, ih]; exact congrArg x.1 (by omega)

/-- `twoSidedShift A` is invariant under the forward shift `x ↦ (x (k + 1))_{k ∈ ℤ}`. -/
theorem shift_mem_twoSidedShift {x : ℤ → ℤ} (hx : x ∈ twoSidedShift A) :
    (fun k ↦ x (k + 1)) ∈ twoSidedShift A := by
  obtain ⟨e, hch, hlbl⟩ := (mem_twoSidedShift_iff A).mp hx
  exact (mem_twoSidedShift_iff A).mpr ⟨fun k ↦ e (k + 1), fun k ↦ hch (k + 1), fun k ↦ hlbl (k + 1)⟩

/-- `twoSidedShift A` is invariant under the backward shift `x ↦ (x (k - 1))_{k ∈ ℤ}`. -/
theorem unshift_mem_twoSidedShift {x : ℤ → ℤ} (hx : x ∈ twoSidedShift A) :
    (fun k ↦ x (k - 1)) ∈ twoSidedShift A := by
  obtain ⟨e, hch, hlbl⟩ := (mem_twoSidedShift_iff A).mp hx
  refine (mem_twoSidedShift_iff A).mpr ⟨fun k ↦ e (k - 1), fun k ↦ ?_, fun k ↦ hlbl (k - 1)⟩
  simpa using hch (k - 1)

/-- The two-sided shift homeomorphism `σ : twoSidedShift A ≃ₜ twoSidedShift A` sending
`(x_k)_{k ∈ ℤ}` to `(x_{k+1})_{k ∈ ℤ}` with inverse `(x_{k-1})_{k ∈ ℤ}`. -/
def shiftTwoSided : twoSidedShift A ≃ₜ twoSidedShift A where
  toFun (x : twoSidedShift A) := ⟨fun (k : ℤ) ↦ x.1 (k + 1), shift_mem_twoSidedShift A x.2⟩
  invFun (x : twoSidedShift A) := ⟨fun (k : ℤ) ↦ x.1 (k - 1), unshift_mem_twoSidedShift A x.2⟩
  left_inv x := Subtype.ext (funext fun k ↦ by simp)
  right_inv x := Subtype.ext (funext fun k ↦ by simp)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun k : ℤ ↦
      (continuous_apply (k + 1)).comp (continuous_subtype_val (p := (· ∈ twoSidedShift A)))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun k : ℤ ↦
      (continuous_apply (k - 1)).comp (continuous_subtype_val (p := (· ∈ twoSidedShift A)))) _

@[simp, grind =] theorem coe_shiftTwoSided_apply (x : twoSidedShift A) (k : ℤ) :
    (shiftTwoSided A x).1 k = x.1 (k + 1) := by rfl

@[simp, grind =] theorem coe_shiftTwoSided_symm_apply (x : twoSidedShift A) (k : ℤ) :
    ((shiftTwoSided A).symm x).1 k = x.1 (k - 1) := by rfl

/-- `shiftTwoSided A` is bijective. -/
theorem bijective_shiftTwoSided : Function.Bijective (shiftTwoSided A) :=
  (shiftTwoSided A).bijective

/-- `shiftTwoSided A` is continuous. -/
theorem continuous_shiftTwoSided : Continuous (shiftTwoSided A) := (shiftTwoSided A).continuous

/-- `shiftTwoSided A` is Borel measurable. -/
theorem measurable_shiftTwoSided : Measurable (shiftTwoSided A) :=
  (shiftTwoSided A).continuous.measurable

/-- `(shiftTwoSided A).symm` is Borel measurable. -/
theorem measurable_shiftTwoSided_symm : Measurable (shiftTwoSided A).symm :=
  (shiftTwoSided A).symm.continuous.measurable

@[simp, grind =] theorem coe_shiftTwoSided_iterate_apply (n : ℕ) (x : twoSidedShift A) (k : ℤ) :
    ((shiftTwoSided A)^[n] x).1 k = x.1 (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coe_shiftTwoSided_apply, ih]; exact congrArg x.1 (by omega)

/-- Restricting a sequence in `twoSidedShift A` to positive integer indices `1, 2, …` produces a
sequence in `oneSidedShift A`. -/
theorem projPlus_mem_oneSidedShift {x : ℤ → ℤ} (hx : x ∈ twoSidedShift A) :
    (fun k : ℕ ↦ x ((k : ℤ) + 1)) ∈ oneSidedShift A := by
  obtain ⟨e, hch, hlbl⟩ := (mem_twoSidedShift_iff A).mp hx
  refine (mem_oneSidedShift_iff A).mpr ⟨fun k : ℕ ↦ e ((k : ℤ) + 1), fun k ↦ ?_,
    fun k ↦ hlbl ((k : ℤ) + 1)⟩
  have hidx : ((k : ℤ) + 1) + 1 = ((k + 1 : ℕ) : ℤ) + 1 := by omega
  simpa [hidx] using hch ((k : ℤ) + 1)

/-- Positive-coordinate projection `projPlus A : twoSidedShift A → oneSidedShift A` sending
`(x_k)_{k ∈ ℤ}` to `(x_{k+1})_{k ∈ ℕ}` (reading indices `1, 2, …` of `ℤ → ℤ` as `0, 1, …` of
`ℕ → ℤ`). -/
def projPlus (x : twoSidedShift A) : oneSidedShift A :=
  ⟨fun k : ℕ ↦ x.1 ((k : ℤ) + 1), projPlus_mem_oneSidedShift A x.2⟩

/-- Definitional expansion of `projPlus`. -/
theorem projPlus_def (x : twoSidedShift A) :
    projPlus A x = ⟨fun k : ℕ ↦ x.1 ((k : ℤ) + 1), projPlus_mem_oneSidedShift A x.2⟩ := by rfl

@[simp, grind =] theorem coe_projPlus_apply (x : twoSidedShift A) (k : ℕ) :
    (projPlus A x).1 k = x.1 ((k : ℤ) + 1) := by rfl

/-- `projPlus A` is continuous. -/
theorem continuous_projPlus : Continuous (projPlus A) :=
  Continuous.subtype_mk
    (continuous_pi fun k : ℕ ↦
      (continuous_apply ((k : ℤ) + 1)).comp
        (continuous_subtype_val (p := (· ∈ twoSidedShift A)))) _

/-- `projPlus A` is Borel measurable. -/
theorem measurable_projPlus : Measurable (projPlus A) := (continuous_projPlus A).measurable

/-- `projPlus A` intertwines the two-sided shift `shiftTwoSided A` with the one-sided shift
`shiftPlus A`. -/
@[simp, grind =] theorem projPlus_shiftTwoSided (x : twoSidedShift A) :
    projPlus A (shiftTwoSided A x) = shiftPlus A (projPlus A x) := by ext k; simp

/-- `projPlus A` intertwines `n`-fold iterates of `shiftTwoSided A` and `shiftPlus A`. -/
@[simp, grind =] theorem projPlus_shiftTwoSided_iterate (n : ℕ) (x : twoSidedShift A) :
    projPlus A ((shiftTwoSided A)^[n] x) = (shiftPlus A)^[n] (projPlus A x) := by
  ext k
  simp only [coe_projPlus_apply, coe_shiftTwoSided_iterate_apply, coe_shiftPlus_iterate_apply]
  exact congrArg x.1 (by omega)

/-- If every vertex of `A` has an incoming edge, `projPlus A` is surjective. -/
theorem surjective_projPlus_of_forall_exists_in_edge (hin : ∀ v : V, ∃ u : V, (u, v) ∈ A.edges) :
    Function.Surjective (projPlus A) := by
  intro y
  obtain ⟨e, he, hlbl⟩ := (mem_oneSidedShift_iff A).mp y.2
  obtain ⟨e', he', hext⟩ := exists_edgeTwoSidedShift_extending_oneSided A hin 1 he
  have hx_mem : edgeLabelInt A e' ∈ twoSidedShift A := by
    rw [twoSidedShift_eq_image_edgeTwoSidedShift]; exact ⟨e', he', rfl⟩
  refine ⟨⟨edgeLabelInt A e', hx_mem⟩, Subtype.ext (funext fun k ↦ ?_)⟩
  have hidx : (k : ℤ) + 1 = 1 + (k : ℤ) := by omega
  simp [hidx, hext k, hlbl k]

/-- For an irreducible automaton, `projPlus A` is surjective. -/
theorem surjective_projPlus_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) : Function.Surjective (projPlus A) :=
  surjective_projPlus_of_forall_exists_in_edge A
    (fun v ↦ (exists_in_out_edge_of_isIrreducible A hirr v).1)

/-- For a primitive automaton, `projPlus A` is surjective. -/
theorem surjective_projPlus_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) : Function.Surjective (projPlus A) :=
  surjective_projPlus_of_isIrreducible A hprim.isIrreducible

/-- Canonical inclusion `inclInitial A : initialShift A → oneSidedShift A`. -/
def inclInitial (x : initialShift A) : oneSidedShift A :=
  ⟨x.1, initialShift_subset_oneSidedShift A x.2⟩

/-- Definitional expansion of `inclInitial`. -/
theorem inclInitial_def (x : initialShift A) :
    inclInitial A x = ⟨x.1, initialShift_subset_oneSidedShift A x.2⟩ := by rfl

@[simp, grind =] theorem coe_inclInitial (x : initialShift A) :
    (inclInitial A x : ℕ → ℤ) = x := by rfl

@[grind =] theorem coe_inclInitial_apply (x : initialShift A) (k : ℕ) :
    (inclInitial A x).1 k = x.1 k := by rfl

/-- `inclInitial A` is injective. -/
theorem injective_inclInitial : Function.Injective (inclInitial A) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- The range of `inclInitial A` is `{x : oneSidedShift A | x.1 ∈ initialShift A}`. -/
theorem range_inclInitial :
    Set.range (inclInitial A) = Subtype.val ⁻¹' initialShift A := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; exact y.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩

/-- `inclInitial A` is continuous. -/
theorem continuous_inclInitial : Continuous (inclInitial A) :=
  Continuous.subtype_mk (continuous_subtype_val (p := (· ∈ initialShift A))) _

/-- `inclInitial A` is Borel measurable. -/
theorem measurable_inclInitial : Measurable (inclInitial A) := (continuous_inclInitial A).measurable

/-- `inclInitial A` is a closed topological embedding. -/
theorem isClosedEmbedding_inclInitial : Topology.IsClosedEmbedding (inclInitial A) :=
  (continuous_inclInitial A).isClosedEmbedding (injective_inclInitial A)

/-- `inclInitial A` is a measurable embedding. -/
theorem measurableEmbedding_inclInitial : MeasurableEmbedding (inclInitial A) :=
  (isClosedEmbedding_inclInitial A).measurableEmbedding

/-- Finite shift-union covering identity: for an irreducible automaton `A` with nonempty initial
state set `A.initial`, there exists `N : ℕ` such that `oneSidedShift A` equals the union over
`n ≤ N` of the `n`-shifted images of `initialShift A`. -/
theorem exists_iUnion_shift_initialShift_eq_oneSidedShift [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    ∃ N : ℕ, oneSidedShift A = ⋃ n ≤ N, (fun (x : ℕ → ℤ) k ↦ x (k + n)) '' initialShift A := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨u₀, hu₀⟩ := hI
  have hwalk : ∀ v : V, ∃ m : ℕ, ∃ p : List A.edges, ∃ hp : p ≠ [],
      p.length = m ∧ IsEdgeChain A p ∧ (p.head hp).1.1 = u₀ ∧ (p.getLast hp).1.2 = v := fun v ↦ by
    obtain ⟨m, hm_pos, hm_entry⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrixReal_nonneg A)).mp hirr u₀ v
    rw [transitionMatrixReal_pow_apply, Nat.cast_pos] at hm_entry
    exact ⟨m, (transitionMatrix_pow_apply_pos_iff A hm_pos u₀ v).mp hm_entry⟩
  let mFn : V → ℕ := fun v ↦ (hwalk v).choose
  let N : ℕ := Finset.univ.sup mFn
  refine ⟨N, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨e, he_ch, hlbl⟩ := (mem_oneSidedShift_iff A).mp hx
    let v : V := (e 0).1.1
    obtain ⟨p, hp, hp_len, hp_ch, hp_head, hp_last⟩ := (hwalk v).choose_spec
    let e' : ℕ → A.edges := fun k ↦ if hk : k < p.length then p[k] else e (k - p.length)
    have hplen_pos : 0 < p.length := List.length_pos_iff.mpr hp
    have he'_init : e' ∈ edgeInitialShift A := by
      refine ⟨?_, fun k ↦ ?_⟩
      · simp only [e', hplen_pos, ↓reduceDIte]
        rw [List.head_eq_getElem hp] at hp_head; rwa [hp_head]
      · by_cases hk1 : k + 1 < p.length
        · have hk : k < p.length := by omega
          simp only [e', hk, hk1, ↓reduceDIte]; exact (isEdgeChain_iff_getElem A).mp hp_ch k hk1
        · by_cases hk : k < p.length
          · have hkeq : k + 1 = p.length := by omega
            have hnot : ¬ p.length < p.length := Nat.lt_irrefl _
            simp only [e', hk, hkeq, hnot, ↓reduceDIte, Nat.sub_self]
            have hlast_eq : p[k] = p.getLast hp := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [hlast_eq, hp_last]
          · have hsub : k + 1 - p.length = (k - p.length) + 1 := by omega
            simp only [e', hk, hk1, ↓reduceDIte, hsub]; exact he_ch (k - p.length)
    have hy_mem : edgeLabelNat A e' ∈ initialShift A := by
      rw [initialShift_eq_image_edgeInitialShift]; exact ⟨e', he'_init, rfl⟩
    rw [mem_iUnion₂]
    have hle : p.length ≤ N := hp_len.trans_le (Finset.le_sup (f := mFn) (Finset.mem_univ v))
    refine ⟨p.length, hle, edgeLabelNat A e', hy_mem, funext fun k ↦ ?_⟩
    have hnot : ¬ k + p.length < p.length := by omega
    simp [edgeLabelNat_apply, e', hnot, hlbl k]
  · rw [iUnion₂_subset_iff]
    rintro n _ _ ⟨y, hy, rfl⟩
    exact iterate_shift_mem_oneSidedShift A (initialShift_subset_oneSidedShift A hy) n

/-- Subtype form of the finite shift-union covering identity for an irreducible automaton:
`Set.univ = ⋃ n ≤ N, (shiftPlus A)^[n] '' Set.range (inclInitial A)`. -/
theorem exists_iUnion_shiftPlus_image_initialShift [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) (hI : A.initial.Nonempty) :
    ∃ N : ℕ, (Set.univ : Set (oneSidedShift A)) =
      ⋃ n ≤ N, (shiftPlus A)^[n] '' Set.range (inclInitial A) := by
  obtain ⟨N, hN⟩ := exists_iUnion_shift_initialShift_eq_oneSidedShift A hirr hI
  refine ⟨N, (eq_univ_of_forall fun x ↦ ?_).symm⟩
  have hx : x.1 ∈ ⋃ n ≤ N, (fun (y : ℕ → ℤ) k ↦ y (k + n)) '' initialShift A := hN ▸ x.2
  rw [mem_iUnion₂] at hx ⊢
  obtain ⟨n, hn, y, hy, hyx⟩ := hx
  refine ⟨n, hn, inclInitial A ⟨y, hy⟩, mem_range_self _, Subtype.ext (funext fun k ↦ ?_)⟩
  rw [coe_shiftPlus_iterate_apply, coe_inclInitial_apply]; exact congrFun hyx k

/-- Finite shift-union covering identity for a primitive automaton `A` with nonempty initial state
set `A.initial`. -/
theorem exists_iUnion_shift_initialShift_eq_oneSidedShift_of_isPrimitive
    [Fintype V] [DecidableEq V] (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) :
    ∃ N : ℕ, oneSidedShift A = ⋃ n ≤ N, (fun (x : ℕ → ℤ) k ↦ x (k + n)) '' initialShift A :=
  exists_iUnion_shift_initialShift_eq_oneSidedShift A hprim.isIrreducible hI

/-- Subtype form of the finite shift-union covering identity for a primitive automaton `A` with
nonempty initial state set `A.initial`. -/
theorem exists_iUnion_shiftPlus_image_initialShift_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty) :
    ∃ N : ℕ, (Set.univ : Set (oneSidedShift A)) =
      ⋃ n ≤ N, (shiftPlus A)^[n] '' Set.range (inclInitial A) :=
  exists_iUnion_shiftPlus_image_initialShift A hprim.isIrreducible hI

end SoficShiftSpaces

/-- Whereas `shiftTwoSided` is always bijective, there exists a primitive automaton on `Fin 2`
whose one-sided shift `shiftPlus` is not injective. -/
theorem exists_not_injective_shiftPlus :
    ∃ A : LabeledAutomaton (Fin 2),
      (transitionMatrixReal A).IsPrimitive ∧ ¬ Function.Injective (shiftPlus A) := by
  let A : LabeledAutomaton (Fin 2) :=
    { alphabet := {0, 1}
      edges := Finset.univ
      label := fun e ↦ if e.1.1 = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
      initial := Finset.univ
      terminal := Finset.univ }
  refine ⟨A, ?_, ?_⟩
  · refine ⟨fun i j ↦ transitionMatrixReal_nonneg A i j, 1, Nat.zero_lt_one, fun i j ↦ ?_⟩
    rw [pow_one, transitionMatrixReal_apply, transitionMatrix_apply]; simp [A]
  · intro hinj
    let e₀ : ℕ → A.edges := fun _ ↦ ⟨(0, 0), Finset.mem_univ _⟩
    let e₁ : ℕ → A.edges := fun k ↦
      if k = 0 then ⟨(1, 0), Finset.mem_univ _⟩ else ⟨(0, 0), Finset.mem_univ _⟩
    have hx₀ : edgeLabelNat A e₀ ∈ oneSidedShift A := by
      rw [oneSidedShift_eq_image_edgeOneSidedShift]; exact ⟨e₀, fun _ ↦ rfl, rfl⟩
    have hx₁ : edgeLabelNat A e₁ ∈ oneSidedShift A := by
      rw [oneSidedShift_eq_image_edgeOneSidedShift]
      refine ⟨e₁, fun k ↦ ?_, rfl⟩
      rcases eq_or_ne k 0 with rfl | hk <;> simp [e₁, *]
    let x₀ : oneSidedShift A := ⟨edgeLabelNat A e₀, hx₀⟩
    let x₁ : oneSidedShift A := ⟨edgeLabelNat A e₁, hx₁⟩
    have hshift : shiftPlus A x₀ = shiftPlus A x₁ := by ext k; simp [x₀, x₁, e₀, e₁]
    have heq : x₀.1 0 = x₁.1 0 := congrFun (congrArg Subtype.val (hinj hshift)) 0
    simp [x₀, x₁, e₀, e₁, A] at heq

/-! ### 5. Word cylinder sets, preimage identities, and topological / Borel generation -/

section Cylinders

variable {V : Type*} (A : LabeledAutomaton V)

/-- Word cylinder set `[w]` in `initialShift A`: sequences whose prefix of length `w.length`
equals `w`. -/
def initialCylinder (w : List ℤ) : Set (initialShift A) :=
  {x | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]}

/-- Definitional expansion of `initialCylinder`. -/
theorem initialCylinder_def (w : List ℤ) :
    initialCylinder A w = {x | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]} := by rfl

@[simp, grind =] theorem mem_initialCylinder_iff {w : List ℤ} {x : initialShift A} :
    x ∈ initialCylinder A w ↔ ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i] := by rfl

@[simp, grind =] theorem initialCylinder_nil : initialCylinder A [] = Set.univ := by ext x; simp

/-- Word cylinder set `[w]` in `oneSidedShift A`: sequences whose prefix of length `w.length`
equals `w`. -/
def oneSidedCylinder (w : List ℤ) : Set (oneSidedShift A) :=
  {x | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]}

/-- Definitional expansion of `oneSidedCylinder`. -/
theorem oneSidedCylinder_def (w : List ℤ) :
    oneSidedCylinder A w = {x | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]} := by rfl

@[simp, grind =] theorem mem_oneSidedCylinder_iff {w : List ℤ} {x : oneSidedShift A} :
    x ∈ oneSidedCylinder A w ↔ ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i] := by rfl

@[simp, grind =] theorem oneSidedCylinder_nil : oneSidedCylinder A [] = Set.univ := by ext x; simp

/-- Anchored word cylinder set `[w]_m` in `twoSidedShift A`: bi-infinite sequences satisfying
`x_{m + i + 1} = w[i]` for `0 ≤ i < w.length` (matching `[ε₁, …, ε_k]_m = {x ∈ 𝒦 | x_{m+1} = ε₁,
…, x_{m+k} = ε_k}`). -/
def twoSidedCylinder (m : ℤ) (w : List ℤ) : Set (twoSidedShift A) :=
  {x | ∀ (i : ℕ) (hi : i < w.length), x.1 (m + (i : ℤ) + 1) = w[i]}

/-- Definitional expansion of `twoSidedCylinder`. -/
theorem twoSidedCylinder_def (m : ℤ) (w : List ℤ) :
    twoSidedCylinder A m w =
      {x | ∀ (i : ℕ) (hi : i < w.length), x.1 (m + (i : ℤ) + 1) = w[i]} := by rfl

@[simp, grind =] theorem mem_twoSidedCylinder_iff {m : ℤ} {w : List ℤ} {x : twoSidedShift A} :
    x ∈ twoSidedCylinder A m w ↔
      ∀ (i : ℕ) (hi : i < w.length), x.1 (m + (i : ℤ) + 1) = w[i] := by rfl

@[simp, grind =] theorem twoSidedCylinder_nil (m : ℤ) :
    twoSidedCylinder A m [] = Set.univ := by ext x; simp

private theorem isClopen_subtype_prefixCylinder {S : Set (ℕ → ℤ)} (w : List ℤ) :
    IsClopen {x : S | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]} := by
  have heq : {x : S | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]} =
      ⋂ i : Fin w.length, (fun x : S ↦ x.1 i.1) ⁻¹' {w[i.1]} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]
  exact isClopen_iInter_of_finite fun i ↦
    (isClopen_discrete {w[i.1]}).preimage
      ((continuous_apply i.1).comp (continuous_subtype_val (p := (· ∈ S))))

/-- Every word cylinder `initialCylinder A w` is clopen in `initialShift A`. -/
theorem isClopen_initialCylinder (w : List ℤ) : IsClopen (initialCylinder A w) :=
  isClopen_subtype_prefixCylinder w

/-- Every word cylinder `initialCylinder A w` is open in `initialShift A`. -/
theorem isOpen_initialCylinder (w : List ℤ) : IsOpen (initialCylinder A w) :=
  (isClopen_initialCylinder A w).isOpen

/-- Every word cylinder `initialCylinder A w` is closed in `initialShift A`. -/
theorem isClosed_initialCylinder (w : List ℤ) : IsClosed (initialCylinder A w) :=
  (isClopen_initialCylinder A w).isClosed

/-- Every word cylinder `initialCylinder A w` is Borel measurable in `initialShift A`. -/
theorem measurableSet_initialCylinder (w : List ℤ) : MeasurableSet (initialCylinder A w) :=
  (isOpen_initialCylinder A w).measurableSet

/-- Every word cylinder `oneSidedCylinder A w` is clopen in `oneSidedShift A`. -/
theorem isClopen_oneSidedCylinder (w : List ℤ) : IsClopen (oneSidedCylinder A w) :=
  isClopen_subtype_prefixCylinder w

/-- Every word cylinder `oneSidedCylinder A w` is open in `oneSidedShift A`. -/
theorem isOpen_oneSidedCylinder (w : List ℤ) : IsOpen (oneSidedCylinder A w) :=
  (isClopen_oneSidedCylinder A w).isOpen

/-- Every word cylinder `oneSidedCylinder A w` is closed in `oneSidedShift A`. -/
theorem isClosed_oneSidedCylinder (w : List ℤ) : IsClosed (oneSidedCylinder A w) :=
  (isClopen_oneSidedCylinder A w).isClosed

/-- Every word cylinder `oneSidedCylinder A w` is Borel measurable in `oneSidedShift A`. -/
theorem measurableSet_oneSidedCylinder (w : List ℤ) : MeasurableSet (oneSidedCylinder A w) :=
  (isOpen_oneSidedCylinder A w).measurableSet

/-- Every anchored word cylinder `twoSidedCylinder A m w` is clopen in `twoSidedShift A`. -/
theorem isClopen_twoSidedCylinder (m : ℤ) (w : List ℤ) : IsClopen (twoSidedCylinder A m w) := by
  have heq : twoSidedCylinder A m w =
      ⋂ i : Fin w.length,
        (fun x : twoSidedShift A ↦ x.1 (m + (i.1 : ℤ) + 1)) ⁻¹' {w[i.1]} := by
    ext x; simp only [mem_twoSidedCylinder_iff, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]; exact isClopen_iInter_of_finite fun i ↦ (isClopen_discrete {w[i.1]}).preimage
    ((continuous_apply (m + (i.1 : ℤ) + 1)).comp
      (continuous_subtype_val (p := (· ∈ twoSidedShift A))))

/-- Every anchored word cylinder `twoSidedCylinder A m w` is open in `twoSidedShift A`. -/
theorem isOpen_twoSidedCylinder (m : ℤ) (w : List ℤ) : IsOpen (twoSidedCylinder A m w) :=
  (isClopen_twoSidedCylinder A m w).isOpen

/-- Every anchored word cylinder `twoSidedCylinder A m w` is closed in `twoSidedShift A`. -/
theorem isClosed_twoSidedCylinder (m : ℤ) (w : List ℤ) : IsClosed (twoSidedCylinder A m w) :=
  (isClopen_twoSidedCylinder A m w).isClosed

/-- Every anchored word cylinder `twoSidedCylinder A m w` is Borel measurable in
`twoSidedShift A`. -/
theorem measurableSet_twoSidedCylinder (m : ℤ) (w : List ℤ) :
    MeasurableSet (twoSidedCylinder A m w) := (isOpen_twoSidedCylinder A m w).measurableSet

/-- Preimage of a cylinder `oneSidedCylinder A w` under `shiftPlus A` decomposes over
`a ∈ A.alphabet` into `oneSidedCylinder A (a :: w)`. -/
theorem preimage_shiftPlus_oneSidedCylinder (w : List ℤ) :
    shiftPlus A ⁻¹' oneSidedCylinder A w = ⋃ a ∈ A.alphabet, oneSidedCylinder A (a :: w) := by
  ext x; simp only [mem_preimage, mem_oneSidedCylinder_iff, coe_shiftPlus_apply, mem_iUnion,
    List.length_cons]
  refine ⟨fun hx ↦ ⟨x.1 0, mem_alphabet_of_mem_oneSidedShift A x.2 0, fun j hj ↦ ?_⟩,
    fun ⟨a, _, hx⟩ i hi ↦ ?_⟩
  · cases j with
    | zero => rfl
    | succ i => simpa [List.getElem_cons_succ] using hx i (by omega)
  · have h := hx (i + 1) (by omega); rwa [List.getElem_cons_succ] at h

private theorem prefixCylinder_eq_biUnion_append_singleton {S : Set (ℕ → ℤ)}
    (halph : ∀ x ∈ S, ∀ k : ℕ, x k ∈ A.alphabet) (w : List ℤ) :
    {x : S | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]} =
      ⋃ a ∈ A.alphabet,
        {x : S | ∀ (i : ℕ) (hi : i < (w ++ [a]).length), x.1 i = (w ++ [a])[i]} := by
  ext x; simp only [mem_ofPred_eq, mem_iUnion, List.length_append, List.length_singleton]
  refine ⟨fun hx ↦ ⟨x.1 w.length, halph x.1 x.2 w.length, fun i hi ↦ ?_⟩, fun ⟨a, _, hx⟩ i hi ↦ ?_⟩
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hx i hlt
    · simp
  · simpa [List.getElem_append_left hi] using hx i (by omega)

/-- Every cylinder `oneSidedCylinder A w` decomposes as the union over `a ∈ A.alphabet` of
`oneSidedCylinder A (w ++ [a])`. -/
theorem oneSidedCylinder_eq_biUnion_append_singleton (w : List ℤ) :
    oneSidedCylinder A w = ⋃ a ∈ A.alphabet, oneSidedCylinder A (w ++ [a]) :=
  prefixCylinder_eq_biUnion_append_singleton A (fun _ hx ↦ mem_alphabet_of_mem_oneSidedShift A hx) w

/-- Every cylinder `initialCylinder A w` decomposes as the union over `a ∈ A.alphabet` of
`initialCylinder A (w ++ [a])`. -/
theorem initialCylinder_eq_biUnion_append_singleton (w : List ℤ) :
    initialCylinder A w = ⋃ a ∈ A.alphabet, initialCylinder A (w ++ [a]) :=
  prefixCylinder_eq_biUnion_append_singleton A (fun _ hx ↦ mem_alphabet_of_mem_initialShift A hx) w

/-- Right-extension partition of `twoSidedCylinder A m w` over `a ∈ A.alphabet`. -/
theorem twoSidedCylinder_eq_biUnion_append_singleton (m : ℤ) (w : List ℤ) :
    twoSidedCylinder A m w = ⋃ a ∈ A.alphabet, twoSidedCylinder A m (w ++ [a]) := by
  ext x; simp only [mem_twoSidedCylinder_iff, mem_iUnion, List.length_append, List.length_singleton]
  refine ⟨fun hx ↦ ⟨x.1 (m + (w.length : ℤ) + 1),
    mem_alphabet_of_mem_twoSidedShift A x.2 (m + (w.length : ℤ) + 1), fun i hi ↦ ?_⟩,
    fun ⟨a, _, hx⟩ i hi ↦ by simpa [List.getElem_append_left hi] using hx i (by omega)⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · simp

/-- Left-extension partition of `twoSidedCylinder A m w` over `a ∈ A.alphabet`. -/
theorem twoSidedCylinder_eq_biUnion_cons (m : ℤ) (w : List ℤ) :
    twoSidedCylinder A m w = ⋃ a ∈ A.alphabet, twoSidedCylinder A (m - 1) (a :: w) := by
  ext x; simp only [mem_twoSidedCylinder_iff, mem_iUnion, List.length_cons]
  refine ⟨fun hx ↦ ⟨x.1 m, mem_alphabet_of_mem_twoSidedShift A x.2 m, fun j hj ↦ ?_⟩,
    fun ⟨a, _, hx⟩ i hi ↦ ?_⟩
  · cases j with
    | zero => simp
    | succ i =>
      have hidx : m - 1 + ((i + 1 : ℕ) : ℤ) + 1 = m + (i : ℤ) + 1 := by omega
      rw [hidx, List.getElem_cons_succ]; exact hx i (by omega)
  · have hidx : m - 1 + ((i + 1 : ℕ) : ℤ) + 1 = m + (i : ℤ) + 1 := by omega
    have h := hx (i + 1) (by omega); rwa [hidx, List.getElem_cons_succ] at h

/-- Distinct words of equal length define disjoint cylinders in `oneSidedShift A`. -/
theorem disjoint_oneSidedCylinder_of_ne {w₁ w₂ : List ℤ} (hlen : w₁.length = w₂.length)
    (hne : w₁ ≠ w₂) : Disjoint (oneSidedCylinder A w₁) (oneSidedCylinder A w₂) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (List.ext_getElem hlen fun i hi₁ hi₂ ↦ (hx₁ i hi₁).symm.trans (hx₂ i hi₂))

/-- Distinct words of equal length define disjoint cylinders in `initialShift A`. -/
theorem disjoint_initialCylinder_of_ne {w₁ w₂ : List ℤ} (hlen : w₁.length = w₂.length)
    (hne : w₁ ≠ w₂) : Disjoint (initialCylinder A w₁) (initialCylinder A w₂) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (List.ext_getElem hlen fun i hi₁ hi₂ ↦ (hx₁ i hi₁).symm.trans (hx₂ i hi₂))

/-- Distinct words of equal length anchored at the same `m : ℤ` define disjoint cylinders in
`twoSidedShift A`. -/
theorem disjoint_twoSidedCylinder_of_ne (m : ℤ) {w₁ w₂ : List ℤ} (hlen : w₁.length = w₂.length)
    (hne : w₁ ≠ w₂) : Disjoint (twoSidedCylinder A m w₁) (twoSidedCylinder A m w₂) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (List.ext_getElem hlen fun i hi₁ hi₂ ↦ (hx₁ i hi₁).symm.trans (hx₂ i hi₂))

/-- Preimage of `twoSidedCylinder A m w` under `shiftTwoSided A` is `twoSidedCylinder A (m + 1) w`.
-/
@[simp, grind =] theorem preimage_shiftTwoSided_twoSidedCylinder (m : ℤ) (w : List ℤ) :
    shiftTwoSided A ⁻¹' twoSidedCylinder A m w = twoSidedCylinder A (m + 1) w := by
  ext x; simp only [mem_preimage, mem_twoSidedCylinder_iff, coe_shiftTwoSided_apply]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  have hidx : m + (i : ℤ) + 1 + 1 = m + 1 + (i : ℤ) + 1 := by omega
  rw [hidx]

/-- Preimage of `twoSidedCylinder A m w` under `(shiftTwoSided A).symm` is
`twoSidedCylinder A (m - 1) w`. -/
@[simp, grind =] theorem preimage_shiftTwoSided_symm_twoSidedCylinder (m : ℤ) (w : List ℤ) :
    (shiftTwoSided A).symm ⁻¹' twoSidedCylinder A m w = twoSidedCylinder A (m - 1) w := by
  ext x; simp only [mem_preimage, mem_twoSidedCylinder_iff, coe_shiftTwoSided_symm_apply]
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  have hidx : m + (i : ℤ) + 1 - 1 = m - 1 + (i : ℤ) + 1 := by omega
  rw [hidx]

/-- Preimage of `oneSidedCylinder A w` under `projPlus A` is `twoSidedCylinder A 0 w`. -/
@[simp, grind =] theorem preimage_projPlus_oneSidedCylinder (w : List ℤ) :
    projPlus A ⁻¹' oneSidedCylinder A w = twoSidedCylinder A 0 w := by ext x; simp

/-- Preimage of `oneSidedCylinder A w` under `inclInitial A` is `initialCylinder A w`. -/
@[simp, grind =] theorem preimage_inclInitial_oneSidedCylinder (w : List ℤ) :
    inclInitial A ⁻¹' oneSidedCylinder A w = initialCylinder A w := by ext x; simp

private theorem exists_subtype_prefix_subset_of_isOpen {S : Set (ℕ → ℤ)} {U : Set S} (hU : IsOpen U)
    {x : S} (hx : x ∈ U) :
    ∃ k : ℕ, {y : S | ∀ (i : ℕ) (hi : i < k),
      y.1 i = (List.ofFn fun j : Fin k ↦ x.1 j)[i]'(by simpa using hi)} ⊆ U := by
  rw [isOpen_induced_iff] at hU; obtain ⟨V₀, hV₀, rfl⟩ := hU
  obtain ⟨I, u, hu_mem, hu_sub⟩ := isOpen_pi_iff.mp hV₀ x.1 hx
  let k : ℕ := I.sup (· + 1)
  refine ⟨k, fun y hy ↦ hu_sub fun i hi ↦ ?_⟩
  have hik : i < k := lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
  have hyi := hy i hik; rw [List.getElem_ofFn] at hyi; rw [hyi]; exact (hu_mem i hi).2

/-- Every open neighborhood `U` of `x` in `oneSidedShift A` contains the prefix cylinder
`oneSidedCylinder A (List.ofFn fun i : Fin k ↦ x.1 i)` for some `k : ℕ`. -/
theorem exists_oneSidedCylinder_subset_of_isOpen {U : Set (oneSidedShift A)} (hU : IsOpen U)
    {x : oneSidedShift A} (hx : x ∈ U) :
    ∃ k : ℕ, oneSidedCylinder A (List.ofFn fun i : Fin k ↦ x.1 i) ⊆ U := by
  obtain ⟨k, hk⟩ := exists_subtype_prefix_subset_of_isOpen hU hx
  exact ⟨k, fun y hy ↦ hk fun i hi ↦ hy i (by rw [List.length_ofFn]; exact hi)⟩

/-- Every open neighborhood `U` of `x` in `initialShift A` contains the prefix cylinder
`initialCylinder A (List.ofFn fun i : Fin k ↦ x.1 i)` for some `k : ℕ`. -/
theorem exists_initialCylinder_subset_of_isOpen {U : Set (initialShift A)} (hU : IsOpen U)
    {x : initialShift A} (hx : x ∈ U) :
    ∃ k : ℕ, initialCylinder A (List.ofFn fun i : Fin k ↦ x.1 i) ⊆ U := by
  obtain ⟨k, hk⟩ := exists_subtype_prefix_subset_of_isOpen hU hx
  exact ⟨k, fun y hy ↦ hk fun i hi ↦ hy i (by rw [List.length_ofFn]; exact hi)⟩

/-- Every open neighborhood `U` of `x` in `twoSidedShift A` contains a symmetric anchored cylinder
`twoSidedCylinder A m (List.ofFn fun i : Fin k ↦ x.1 (m + i + 1))` for some `m : ℤ` and `k : ℕ`. -/
theorem exists_twoSidedCylinder_subset_of_isOpen {U : Set (twoSidedShift A)} (hU : IsOpen U)
    {x : twoSidedShift A} (hx : x ∈ U) :
    ∃ (m : ℤ) (k : ℕ),
      twoSidedCylinder A m (List.ofFn fun i : Fin k ↦ x.1 (m + i + 1)) ⊆ U := by
  rw [isOpen_induced_iff] at hU; obtain ⟨V₀, hV₀, rfl⟩ := hU
  obtain ⟨I, u, hu_mem, hu_sub⟩ := isOpen_pi_iff.mp hV₀ x.1 hx
  let R : ℕ := I.sup Int.natAbs; let m : ℤ := -(R : ℤ) - 1; let k : ℕ := 2 * R + 1
  refine ⟨m, k, fun y hy ↦ hu_sub fun j hj ↦ ?_⟩
  have hj_abs : j.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hj
  let idx : ℕ := (j - (m + 1)).toNat
  have hidx_lt : idx < k := by omega
  have hj_eq : m + (idx : ℤ) + 1 = j := by omega
  have hyj := hy idx (by rw [List.length_ofFn]; exact hidx_lt)
  rw [List.getElem_ofFn, hj_eq] at hyj; rw [hyj]; exact (hu_mem j hj).2

private theorem isPiSystem_range_subtype_prefixCylinder {S : Set (ℕ → ℤ)} :
    IsPiSystem (Set.range fun w : List ℤ ↦
      {x : S | ∀ (i : ℕ) (hi : i < w.length), x.1 i = w[i]}) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ ⟨x, hx₁, hx₂⟩
  rcases le_total w₁.length w₂.length with hle | hle
  · refine ⟨w₂, Set.ext fun y ↦ ?_⟩
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨fun i hi ↦ by
      have hi₂ := lt_of_lt_of_le hi hle; rw [hy i hi₂, ← hx₂ i hi₂, hx₁ i hi], hy⟩, And.right⟩
  · refine ⟨w₁, Set.ext fun y ↦ ?_⟩
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨hy, fun i hi ↦ by
      have hi₁ := lt_of_lt_of_le hi hle; rw [hy i hi₁, ← hx₁ i hi₁, hx₂ i hi]⟩, And.left⟩

/-- The family `Set.range (oneSidedCylinder A)` of one-sided cylinder sets forms a π-system. -/
theorem isPiSystem_range_oneSidedCylinder : IsPiSystem (Set.range (oneSidedCylinder A)) :=
  isPiSystem_range_subtype_prefixCylinder

/-- The family `Set.range (initialCylinder A)` of initial cylinder sets forms a π-system. -/
theorem isPiSystem_range_initialCylinder : IsPiSystem (Set.range (initialCylinder A)) :=
  isPiSystem_range_subtype_prefixCylinder

/-- `Set.range (oneSidedCylinder A)` is a topological basis for `oneSidedShift A`. -/
theorem isTopologicalBasis_range_oneSidedCylinder :
    IsTopologicalBasis (Set.range (oneSidedCylinder A)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨w, rfl⟩; exact isOpen_oneSidedCylinder A w) fun x U hx hU ↦ ?_
  obtain ⟨k, hk⟩ := exists_oneSidedCylinder_subset_of_isOpen A hU hx
  exact ⟨oneSidedCylinder A (List.ofFn fun i : Fin k ↦ x.1 i), mem_range_self _,
    (mem_oneSidedCylinder_iff A).mpr fun i hi ↦ by simp, hk⟩

/-- `Set.range (initialCylinder A)` is a topological basis for `initialShift A`. -/
theorem isTopologicalBasis_range_initialCylinder :
    IsTopologicalBasis (Set.range (initialCylinder A)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨w, rfl⟩; exact isOpen_initialCylinder A w) fun x U hx hU ↦ ?_
  obtain ⟨k, hk⟩ := exists_initialCylinder_subset_of_isOpen A hU hx
  exact ⟨initialCylinder A (List.ofFn fun i : Fin k ↦ x.1 i), mem_range_self _,
    (mem_initialCylinder_iff A).mpr fun i hi ↦ by simp, hk⟩

/-- The family of anchored cylinder sets `{s | ∃ m w, s = twoSidedCylinder A m w}` is a topological
basis for `twoSidedShift A`. -/
theorem isTopologicalBasis_twoSidedCylinder :
    IsTopologicalBasis {s : Set (twoSidedShift A) | ∃ (m : ℤ) (w : List ℤ),
      s = twoSidedCylinder A m w} := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨m, w, rfl⟩; exact isOpen_twoSidedCylinder A m w) fun x U hx hU ↦ ?_
  obtain ⟨m, k, hmk⟩ := exists_twoSidedCylinder_subset_of_isOpen A hU hx
  exact ⟨twoSidedCylinder A m (List.ofFn fun i : Fin k ↦ x.1 (m + i + 1)), ⟨m, _, rfl⟩,
    (mem_twoSidedCylinder_iff A).mpr fun i hi ↦ by simp, hmk⟩

/-- The Borel σ-algebra on `oneSidedShift A` is generated by `Set.range (oneSidedCylinder A)`. -/
theorem borel_eq_generateFrom_range_oneSidedCylinder :
    (inferInstance : MeasurableSpace (oneSidedShift A)) =
      MeasurableSpace.generateFrom (Set.range (oneSidedCylinder A)) :=
  (BorelSpace.measurable_eq (α := oneSidedShift A)).trans
    (isTopologicalBasis_range_oneSidedCylinder A).borel_eq_generateFrom

/-- The Borel σ-algebra on `initialShift A` is generated by `Set.range (initialCylinder A)`. -/
theorem borel_eq_generateFrom_range_initialCylinder :
    (inferInstance : MeasurableSpace (initialShift A)) =
      MeasurableSpace.generateFrom (Set.range (initialCylinder A)) :=
  (BorelSpace.measurable_eq (α := initialShift A)).trans
    (isTopologicalBasis_range_initialCylinder A).borel_eq_generateFrom

/-- The Borel σ-algebra on `twoSidedShift A` is generated by the anchored word cylinders
`twoSidedCylinder A m w`. -/
theorem borel_eq_generateFrom_twoSidedCylinder :
    (inferInstance : MeasurableSpace (twoSidedShift A)) =
      MeasurableSpace.generateFrom
        {s : Set (twoSidedShift A) | ∃ (m : ℤ) (w : List ℤ), s = twoSidedCylinder A m w} :=
  (BorelSpace.measurable_eq (α := twoSidedShift A)).trans
    (isTopologicalBasis_twoSidedCylinder A).borel_eq_generateFrom

end Cylinders

end Papers.arxiv_1908_09023
