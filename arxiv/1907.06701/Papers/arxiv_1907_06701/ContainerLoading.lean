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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Dimensional Container Loading with Time Availability Constraints

Three-dimensional orthogonal cuboid packing geometry, Lebesgue volume bounds, continuous-time box
availability, temporal-geometric problem decomposition, optimal single-container loaded and
unloaded volumes, empty-volume fraction, multi-container terminal ceiling bounds, and concrete
three-dimensional packing benchmarks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_06701.closedCuboid`, `Papers.arxiv_1907_06701.openCuboid`,
  `Papers.arxiv_1907_06701.cuboidVolume`, `Papers.arxiv_1907_06701.totalCuboidVolume`,
  `Papers.arxiv_1907_06701.volume_closedCuboid`, `Papers.arxiv_1907_06701.volume_openCuboid`:
  axis-aligned closed and open cuboids in $\mathbb{R}^3$ and their Lebesgue volumes.
- `Papers.arxiv_1907_06701.IsOrthogonalPacking`,
  `Papers.arxiv_1907_06701.IsOrthogonallyPackable`,
  `Papers.arxiv_1907_06701.isOrthogonalPacking_iff_closedCuboid_subset_and_disjoint_openCuboid`,
  `Papers.arxiv_1907_06701.totalCuboidVolume_le_of_isOrthogonalPacking`,
  `Papers.arxiv_1907_06701.totalCuboidVolume_le_of_isOrthogonallyPackable`:
  fixed-orientation three-dimensional orthogonal packing inside a container `[0, L₁] × [0, L₂] ×
  [0, L₃]`, open-interior disjointness characterization, and Lebesgue volume upper bound.
- `Papers.arxiv_1907_06701.availableBoxes`,
  `Papers.arxiv_1907_06701.IsTimeAvailablePacking`,
  `Papers.arxiv_1907_06701.IsTimeAvailablePackable`,
  `Papers.arxiv_1907_06701.isTimeAvailablePackable_iff_subset_availableBoxes`:
  box availability over a finite planning horizon `[0, T]`, persistence of availability, and exact
  decomposition of time-available feasibility into arrival filtering and static orthogonal packing.
- `Papers.arxiv_1907_06701.packableSubsets`,
  `Papers.arxiv_1907_06701.maxLoadedVolume`,
  `Papers.arxiv_1907_06701.optimalLoadedSubset`,
  `Papers.arxiv_1907_06701.unloadedVolume`,
  `Papers.arxiv_1907_06701.emptyVolumeFraction`:
  traditional container loading value $\mathcal{E}(X)$, optimal loaded subset, unloaded volume
  $\overline{\mathcal{E}}(X)$, and container empty-volume fraction $1 - \mathcal{E}(X)/(L_1L_2L_3)$,
  together with monotonicity in the available box set.
- `Papers.arxiv_1907_06701.ceil_unloadedVolume_div_le_of_cover`,
  `Papers.arxiv_1907_06701.mul_ceil_unloadedVolume_div_le_of_cover`:
  lower bound on the number and total volume of identical containers needed to orthogonally pack
  all boxes remaining after loading a feasible subset.
- `Papers.arxiv_1907_06701.twoUnitContainerDim`,
  `Papers.arxiv_1907_06701.unitCubeBoxDim`:
  concrete three-dimensional benchmark of unit cubes inside a $2 \times 1 \times 1$ container.

## Source correspondence

Formalizes `ms.tex` (`arXiv:1907.06701v1`):
- : three-dimensional orthogonal container loading problem with time
  availability constraints (CLPTAC-Om), persistence of box availability over $[0, T]$, and
  separation of temporal availability from geometric orthogonal packing (`availableBoxes`,
  `availableBoxes_mono`, `IsTimeAvailablePacking`, `IsTimeAvailablePackable`,
  `isTimeAvailablePackable_iff_subset_availableBoxes`, `isGreatest_loadedVolume_at_readyTime`).
- : traditional
  container loading maximum loaded volume $\mathcal{E}(\mathcal{X}_t)$ (`maxLoadedVolume`),
  unloaded box volume $\overline{\mathcal{E}}(\mathcal{X}_t)$ (`unloadedVolume`), normalized empty
  volume $1 - \mathcal{E}(\mathcal{X}_t)/(L_1L_2L_3)$ (`emptyVolumeFraction`), monotonicity of
  volume occupation under waiting (`maxLoadedVolume_mono`, `emptyVolumeFraction_anti`), and the
  multi-container terminal volume relaxation bound $L_1L_2L_3 \lceil
  \overline{\mathcal{E}}(\mathcal{X}_{|\mathcal{T}|}) / (L_1L_2L_3) \rceil$
  (`ceil_unloadedVolume_div_le_of_cover`, `mul_ceil_unloadedVolume_div_le_of_cover`).

## Formalization Notes

None for the geometric and continuous-time problem definitions formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_1907_06701

/-! ### Three-dimensional axis-aligned cuboids and Lebesgue volume -/

section Cuboids

/-- Closed axis-aligned cuboid $\prod_{k=0}^{2} [\mathrm{corner}_k, \mathrm{corner}_k +
\mathrm{dim}_k]$ in $\mathbb{R}^3$. -/
def closedCuboid (corner dim : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ (fun k ↦ Set.Icc (corner k) (corner k + dim k))

theorem closedCuboid_def (corner dim : Fin 3 → ℝ) :
    closedCuboid corner dim = Set.pi Set.univ (fun k ↦ Set.Icc (corner k) (corner k + dim k)) :=
  rfl

@[simp, grind =]
theorem mem_closedCuboid_iff {corner dim x : Fin 3 → ℝ} :
    x ∈ closedCuboid corner dim ↔ ∀ k, corner k ≤ x k ∧ x k ≤ corner k + dim k := by
  simp only [closedCuboid, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

/-- Every closed axis-aligned cuboid in $\mathbb{R}^3$ is Lebesgue measurable. -/
theorem measurableSet_closedCuboid (corner dim : Fin 3 → ℝ) :
    MeasurableSet (closedCuboid corner dim) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Open axis-aligned cuboid $\prod_{k=0}^{2} (\mathrm{corner}_k, \mathrm{corner}_k +
\mathrm{dim}_k)$ in $\mathbb{R}^3$, representing the open interior of a box. -/
def openCuboid (corner dim : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ (fun k ↦ Set.Ioo (corner k) (corner k + dim k))

theorem openCuboid_def (corner dim : Fin 3 → ℝ) :
    openCuboid corner dim = Set.pi Set.univ (fun k ↦ Set.Ioo (corner k) (corner k + dim k)) :=
  rfl

@[simp, grind =]
theorem mem_openCuboid_iff {corner dim x : Fin 3 → ℝ} :
    x ∈ openCuboid corner dim ↔ ∀ k, corner k < x k ∧ x k < corner k + dim k := by
  simp only [openCuboid, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const]

/-- The open cuboid is contained in the closed cuboid with the same lower corner and dimensions. -/
theorem openCuboid_subset_closedCuboid (corner dim : Fin 3 → ℝ) :
    openCuboid corner dim ⊆ closedCuboid corner dim :=
  Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self

/-- Every open axis-aligned cuboid in $\mathbb{R}^3$ is Lebesgue measurable. -/
theorem measurableSet_openCuboid (corner dim : Fin 3 → ℝ) :
    MeasurableSet (openCuboid corner dim) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Euclidean volume $\prod_{k=0}^{2} \mathrm{dim}_k = \mathrm{dim}_0 \cdot \mathrm{dim}_1 \cdot
\mathrm{dim}_2$ of a three-dimensional cuboid with axis lengths `dim`. -/
def cuboidVolume (dim : Fin 3 → ℝ) : ℝ :=
  ∏ k : Fin 3, dim k

theorem cuboidVolume_def (dim : Fin 3 → ℝ) :
    cuboidVolume dim = ∏ k : Fin 3, dim k :=
  rfl

/-- Explicit three-axis product formula for `cuboidVolume`. -/
theorem cuboidVolume_eq_mul (dim : Fin 3 → ℝ) :
    cuboidVolume dim = dim 0 * dim 1 * dim 2 := by
  rw [cuboidVolume, Fin.prod_univ_three]

@[simp]
theorem cuboidVolume_zero : cuboidVolume 0 = 0 := by
  simp [cuboidVolume_eq_mul]

/-- A cuboid with nonnegative side lengths has nonnegative volume. -/
theorem cuboidVolume_nonneg {dim : Fin 3 → ℝ} (hdim : ∀ k, 0 ≤ dim k) :
    0 ≤ cuboidVolume dim :=
  Finset.prod_nonneg fun k _ ↦ hdim k

/-- A cuboid with strictly positive side lengths has strictly positive volume. -/
theorem cuboidVolume_pos {dim : Fin 3 → ℝ} (hdim : ∀ k, 0 < dim k) :
    0 < cuboidVolume dim :=
  Finset.prod_pos fun k _ ↦ hdim k

/-- Total Euclidean volume $\sum_{i \in S} \prod_{k=0}^{2} \mathrm{boxDim}_{i,k}$ of a finite set
`S` of boxes. -/
def totalCuboidVolume {ι : Type*} (boxDim : ι → Fin 3 → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, cuboidVolume (boxDim i)

theorem totalCuboidVolume_def {ι : Type*} (boxDim : ι → Fin 3 → ℝ) (S : Finset ι) :
    totalCuboidVolume boxDim S = ∑ i ∈ S, cuboidVolume (boxDim i) :=
  rfl

@[simp]
theorem totalCuboidVolume_empty {ι : Type*} (boxDim : ι → Fin 3 → ℝ) :
    totalCuboidVolume boxDim ∅ = 0 := by
  simp [totalCuboidVolume]

@[simp]
theorem totalCuboidVolume_singleton {ι : Type*} (boxDim : ι → Fin 3 → ℝ) (i : ι) :
    totalCuboidVolume boxDim {i} = cuboidVolume (boxDim i) := by
  simp [totalCuboidVolume]

/-- If every box in `S` has nonnegative side lengths, the total volume of `S` is nonnegative. -/
theorem totalCuboidVolume_nonneg {ι : Type*} {boxDim : ι → Fin 3 → ℝ} {S : Finset ι}
    (hbox : ∀ i ∈ S, ∀ k, 0 ≤ boxDim i k) :
    0 ≤ totalCuboidVolume boxDim S :=
  Finset.sum_nonneg fun i hi ↦ cuboidVolume_nonneg (hbox i hi)

/-- Total cuboid volume is monotone with respect to subset inclusion on sets of boxes with
nonnegative side lengths. -/
theorem totalCuboidVolume_mono {ι : Type*} {boxDim : ι → Fin 3 → ℝ} {S T : Finset ι}
    (hST : S ⊆ T) (hbox : ∀ i ∈ T, ∀ k, 0 ≤ boxDim i k) :
    totalCuboidVolume boxDim S ≤ totalCuboidVolume boxDim T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i hi _ ↦ cuboidVolume_nonneg (hbox i hi)

/-- Lebesgue volume of a closed cuboid in $\mathbb{R}^3$ with nonnegative side lengths equals
`ENNReal.ofReal (cuboidVolume dim)`. -/
theorem volume_closedCuboid (corner : Fin 3 → ℝ) {dim : Fin 3 → ℝ} (hdim : ∀ k, 0 ≤ dim k) :
    MeasureTheory.volume (closedCuboid corner dim) = ENNReal.ofReal (cuboidVolume dim) := by
  rw [closedCuboid, MeasureTheory.volume_pi_pi]
  simp_rw [Real.volume_Icc, add_sub_cancel_left]
  rw [cuboidVolume, ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hdim k]

/-- Lebesgue volume of an open cuboid in $\mathbb{R}^3$ with nonnegative side lengths equals
`ENNReal.ofReal (cuboidVolume dim)`. -/
theorem volume_openCuboid (corner : Fin 3 → ℝ) {dim : Fin 3 → ℝ} (hdim : ∀ k, 0 ≤ dim k) :
    MeasureTheory.volume (openCuboid corner dim) = ENNReal.ofReal (cuboidVolume dim) := by
  rw [openCuboid, Real.volume_pi_Ioo]
  simp_rw [add_sub_cancel_left]
  rw [cuboidVolume, ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hdim k]

end Cuboids

/-! ### Three-dimensional orthogonal packing without rotation -/

section OrthogonalPacking

variable {ι : Type*}

/-- An assignment `pos : ι → Fin 3 → ℝ` of lower corners is a fixed-orientation three-dimensional
orthogonal packing of the finite box set `S` with side lengths `boxDim` inside a container of
dimensions `containerDim` if the container dimensions are nonnegative, every box in `S` lies wholly
within $\prod_{k=0}^{2} [0, \mathrm{containerDim}_k]$, and any two distinct boxes in `S` are
separated along at least one coordinate axis. -/
def IsOrthogonalPacking (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (S : Finset ι)
    (pos : ι → Fin 3 → ℝ) : Prop :=
  (∀ k, 0 ≤ containerDim k) ∧
    (∀ i ∈ S, ∀ k, 0 ≤ pos i k ∧ pos i k + boxDim i k ≤ containerDim k) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ k, pos i k + boxDim i k ≤ pos j k ∨ pos j k + boxDim j k ≤ pos i k)

theorem isOrthogonalPacking_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (S : Finset ι)
    (pos : ι → Fin 3 → ℝ) :
    IsOrthogonalPacking containerDim boxDim S pos =
      ((∀ k, 0 ≤ containerDim k) ∧
        (∀ i ∈ S, ∀ k, 0 ≤ pos i k ∧ pos i k + boxDim i k ≤ containerDim k) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          ∃ k, pos i k + boxDim i k ≤ pos j k ∨ pos j k + boxDim j k ≤ pos i k)) :=
  rfl

@[simp, grind =]
theorem isOrthogonalPacking_iff {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {S : Finset ι} {pos : ι → Fin 3 → ℝ} :
    IsOrthogonalPacking containerDim boxDim S pos ↔
      (∀ k, 0 ≤ containerDim k) ∧
        (∀ i ∈ S, ∀ k, 0 ≤ pos i k ∧ pos i k + boxDim i k ≤ containerDim k) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          ∃ k, pos i k + boxDim i k ≤ pos j k ∨ pos j k + boxDim j k ≤ pos i k) :=
  Iff.rfl

/-- A finite set of boxes `S` is orthogonally packable (without rotation) in a container of
dimensions `containerDim` if there exists a lower-corner assignment `pos` forming an orthogonal
packing. -/
def IsOrthogonallyPackable (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (S : Finset ι) : Prop :=
  ∃ pos, IsOrthogonalPacking containerDim boxDim S pos

theorem isOrthogonallyPackable_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (S : Finset ι) :
    IsOrthogonallyPackable containerDim boxDim S =
      ∃ pos, IsOrthogonalPacking containerDim boxDim S pos :=
  rfl

@[simp, grind =]
theorem isOrthogonallyPackable_iff {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {S : Finset ι} :
    IsOrthogonallyPackable containerDim boxDim S ↔
      ∃ pos, IsOrthogonalPacking containerDim boxDim S pos :=
  Iff.rfl

/-- Any orthogonal packing witnesses nonnegativity of the container dimensions. -/
theorem IsOrthogonalPacking.containerDim_nonneg {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S : Finset ι} {pos : ι → Fin 3 → ℝ}
    (hp : IsOrthogonalPacking containerDim boxDim S pos) :
    ∀ k, 0 ≤ containerDim k :=
  hp.1

/-- Orthogonal packability of any subset witnesses nonnegativity of the container dimensions. -/
theorem IsOrthogonallyPackable.containerDim_nonneg {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S : Finset ι}
    (hp : IsOrthogonallyPackable containerDim boxDim S) :
    ∀ k, 0 ≤ containerDim k := by
  rcases hp with ⟨_, hp⟩
  exact hp.1

/-- The empty set of boxes is orthogonally packable in any container with nonnegative dimensions. -/
theorem isOrthogonallyPackable_empty {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    (hL : ∀ k, 0 ≤ containerDim k) :
    IsOrthogonallyPackable containerDim boxDim ∅ :=
  ⟨0, hL, by simp, by simp⟩

/-- Restricting an orthogonal packing to a subset of boxes preserves orthogonal packing. -/
theorem IsOrthogonalPacking.subset {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {S T : Finset ι} {pos : ι → Fin 3 → ℝ}
    (hp : IsOrthogonalPacking containerDim boxDim T pos) (hST : S ⊆ T) :
    IsOrthogonalPacking containerDim boxDim S pos :=
  ⟨hp.1, fun i hi ↦ hp.2.1 i (hST hi), fun i hi j hj ↦ hp.2.2 i (hST hi) j (hST hj)⟩

/-- Orthogonal packability is hereditary under taking subsets of boxes. -/
theorem IsOrthogonallyPackable.subset {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {S T : Finset ι} (hp : IsOrthogonallyPackable containerDim boxDim T) (hST : S ⊆ T) :
    IsOrthogonallyPackable containerDim boxDim S := by
  rcases hp with ⟨pos, hp⟩
  exact ⟨pos, hp.subset hST⟩

/-- Enlarging container dimensions coordinatewise preserves any orthogonal packing. -/
theorem IsOrthogonalPacking.mono_container {containerDim₁ containerDim₂ : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S : Finset ι} {pos : ι → Fin 3 → ℝ}
    (hp : IsOrthogonalPacking containerDim₁ boxDim S pos)
    (hL : ∀ k, containerDim₁ k ≤ containerDim₂ k) :
    IsOrthogonalPacking containerDim₂ boxDim S pos :=
  ⟨fun k ↦ (hp.1 k).trans (hL k),
   fun i hi k ↦ ⟨(hp.2.1 i hi k).1, (hp.2.1 i hi k).2.trans (hL k)⟩,
   hp.2.2⟩

/-- Enlarging container dimensions coordinatewise preserves orthogonal packability. -/
theorem IsOrthogonallyPackable.mono_container {containerDim₁ containerDim₂ : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S : Finset ι}
    (hp : IsOrthogonallyPackable containerDim₁ boxDim S)
    (hL : ∀ k, containerDim₁ k ≤ containerDim₂ k) :
    IsOrthogonallyPackable containerDim₂ boxDim S := by
  rcases hp with ⟨pos, hp⟩
  exact ⟨pos, hp.mono_container hL⟩

/-- Geometric characterization of orthogonal packing for boxes of strictly positive dimensions:
`pos` is an orthogonal packing of `S` in `containerDim` if and only if every closed box cuboid is
contained in the closed container cuboid `closedCuboid 0 containerDim` and the open box interiors
`openCuboid (pos i) (boxDim i)` are pairwise disjoint across `i ∈ S`. -/
theorem isOrthogonalPacking_iff_closedCuboid_subset_and_disjoint_openCuboid
    {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ} {S : Finset ι} {pos : ι → Fin 3 → ℝ}
    (hL : ∀ k, 0 ≤ containerDim k) (hbox : ∀ i ∈ S, ∀ k, 0 < boxDim i k) :
    IsOrthogonalPacking containerDim boxDim S pos ↔
      (∀ i ∈ S, closedCuboid (pos i) (boxDim i) ⊆ closedCuboid 0 containerDim) ∧
        (S : Set ι).PairwiseDisjoint (fun i ↦ openCuboid (pos i) (boxDim i)) := by
  constructor
  · rintro ⟨_, hcont, hsep⟩
    refine ⟨fun i hi x hx ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · rw [mem_closedCuboid_iff] at hx ⊢
      intro k
      have hik := hcont i hi k
      have hxk := hx k
      simp only [Pi.zero_apply, zero_add]
      exact ⟨hik.1.trans hxk.1, hxk.2.trans hik.2⟩
    · change Disjoint (openCuboid (pos i) (boxDim i)) (openCuboid (pos j) (boxDim j))
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [mem_openCuboid_iff] at hxi hxj
      obtain ⟨k, hk | hk⟩ := hsep i hi j hj hij
      · linarith [(hxi k).2, (hxj k).1]
      · linarith [(hxi k).1, (hxj k).2]
  · rintro ⟨hcont, hdisj⟩
    refine ⟨hL, fun i hi k ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have hlo : pos i ∈ closedCuboid 0 containerDim :=
        hcont i hi (mem_closedCuboid_iff.mpr fun m ↦ ⟨le_rfl, by linarith [hbox i hi m]⟩)
      have hhi : pos i + boxDim i ∈ closedCuboid 0 containerDim :=
        hcont i hi (mem_closedCuboid_iff.mpr fun m ↦
          ⟨by dsimp; linarith [hbox i hi m], le_rfl⟩)
      rw [mem_closedCuboid_iff] at hlo hhi
      exact ⟨by simpa using (hlo k).1, by simpa using (hhi k).2⟩
    · by_contra! hno
      let x : Fin 3 → ℝ := fun k ↦
        (max (pos i k) (pos j k) + min (pos i k + boxDim i k) (pos j k + boxDim j k)) / 2
      have hxi : x ∈ openCuboid (pos i) (boxDim i) := by
        rw [mem_openCuboid_iff]
        intro k
        have hk := hno k
        have hipos := hbox i hi k
        have hjpos := hbox j hj k
        have hlt : max (pos i k) (pos j k) < min (pos i k + boxDim i k) (pos j k + boxDim j k) :=
          max_lt (lt_min (by linarith) hk.2) (lt_min hk.1 (by linarith))
        have hle_max : pos i k ≤ max (pos i k) (pos j k) := le_max_left _ _
        have hmin_le : min (pos i k + boxDim i k) (pos j k + boxDim j k) ≤ pos i k + boxDim i k :=
          min_le_left _ _
        exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have hxj : x ∈ openCuboid (pos j) (boxDim j) := by
        rw [mem_openCuboid_iff]
        intro k
        have hk := hno k
        have hipos := hbox i hi k
        have hjpos := hbox j hj k
        have hlt : max (pos i k) (pos j k) < min (pos i k + boxDim i k) (pos j k + boxDim j k) :=
          max_lt (lt_min (by linarith) hk.2) (lt_min hk.1 (by linarith))
        have hle_max : pos j k ≤ max (pos i k) (pos j k) := le_max_right _ _
        have hmin_le : min (pos i k + boxDim i k) (pos j k + boxDim j k) ≤ pos j k + boxDim j k :=
          min_le_right _ _
        exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact Set.disjoint_left.mp (hdisj hi hj hij) hxi hxj

/-- Lebesgue volume upper bound for orthogonal packing: if every box in `S` has nonnegative side
lengths and `S` admits an orthogonal packing `pos` in `containerDim`, then the total volume of `S`
is at most the container volume `cuboidVolume containerDim`. -/
theorem totalCuboidVolume_le_of_isOrthogonalPacking {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S : Finset ι} {pos : ι → Fin 3 → ℝ}
    (hbox : ∀ i ∈ S, ∀ k, 0 ≤ boxDim i k)
    (hp : IsOrthogonalPacking containerDim boxDim S pos) :
    totalCuboidVolume boxDim S ≤ cuboidVolume containerDim := by
  classical
  let Spos : Finset ι := S.filter fun i ↦ ∀ k, 0 < boxDim i k
  have hsum_eq : totalCuboidVolume boxDim S = totalCuboidVolume boxDim Spos := by
    rw [totalCuboidVolume, totalCuboidVolume, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with hpos
    · rfl
    · have hex : ∃ k, boxDim i k ≤ 0 := by simpa using hpos
      obtain ⟨k, hk⟩ := hex
      have hk0 : boxDim i k = 0 := le_antisymm hk (hbox i hi k)
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk0
  rw [hsum_eq]
  have hSpos_sub : Spos ⊆ S := Finset.filter_subset _ S
  have hbox_pos : ∀ i ∈ Spos, ∀ k, 0 < boxDim i k := fun i hi ↦ (Finset.mem_filter.mp hi).2
  obtain ⟨hcont, hdisj⟩ :=
    (isOrthogonalPacking_iff_closedCuboid_subset_and_disjoint_openCuboid hp.1 hbox_pos).mp
      (hp.subset hSpos_sub)
  have hmeas : ∀ i ∈ Spos, MeasurableSet (openCuboid (pos i) (boxDim i)) :=
    fun i _ ↦ measurableSet_openCuboid (pos i) (boxDim i)
  have hsub : (⋃ i ∈ Spos, openCuboid (pos i) (boxDim i)) ⊆ closedCuboid 0 containerDim :=
    Set.iUnion₂_subset fun i hi ↦
      (openCuboid_subset_closedCuboid (pos i) (boxDim i)).trans (hcont i hi)
  have hineq : ENNReal.ofReal (totalCuboidVolume boxDim Spos) ≤
      ENNReal.ofReal (cuboidVolume containerDim) := by
    rw [totalCuboidVolume, ENNReal.ofReal_sum_of_nonneg fun i hi ↦
      cuboidVolume_nonneg fun k ↦ (hbox_pos i hi k).le]
    calc
      ∑ i ∈ Spos, ENNReal.ofReal (cuboidVolume (boxDim i))
          = ∑ i ∈ Spos, MeasureTheory.volume (openCuboid (pos i) (boxDim i)) :=
            Finset.sum_congr rfl fun i hi ↦
              (volume_openCuboid (pos i) fun k ↦ (hbox_pos i hi k).le).symm
      _ = MeasureTheory.volume (⋃ i ∈ Spos, openCuboid (pos i) (boxDim i)) :=
            (MeasureTheory.measure_biUnion_finset hdisj hmeas).symm
      _ ≤ MeasureTheory.volume (closedCuboid 0 containerDim) :=
            MeasureTheory.measure_mono hsub
      _ = ENNReal.ofReal (cuboidVolume containerDim) :=
            volume_closedCuboid 0 hp.1
  exact (ENNReal.ofReal_le_ofReal_iff (cuboidVolume_nonneg hp.1)).mp hineq

/-- If every box in `S` has nonnegative side lengths and `S` is orthogonally packable in
`containerDim`, then `totalCuboidVolume boxDim S ≤ cuboidVolume containerDim`. -/
theorem totalCuboidVolume_le_of_isOrthogonallyPackable {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S : Finset ι}
    (hbox : ∀ i ∈ S, ∀ k, 0 ≤ boxDim i k)
    (hp : IsOrthogonallyPackable containerDim boxDim S) :
    totalCuboidVolume boxDim S ≤ cuboidVolume containerDim := by
  rcases hp with ⟨pos, hp⟩
  exact totalCuboidVolume_le_of_isOrthogonalPacking hbox hp

end OrthogonalPacking

/-! ### Continuous-time availability and temporal-geometric decomposition -/

section TimeAvailability

variable {ι : Type*}

/-- Subset of boxes in `B` whose arrival time `arrivalTime i` is at most the ready time `τ`. -/
noncomputable def availableBoxes (B : Finset ι) (arrivalTime : ι → ℝ) (τ : ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ arrivalTime i ≤ τ) (Classical.decPred _) B

theorem availableBoxes_def (B : Finset ι) (arrivalTime : ι → ℝ) (τ : ℝ) :
    availableBoxes B arrivalTime τ =
      @Finset.filter ι (fun i ↦ arrivalTime i ≤ τ) (Classical.decPred _) B :=
  rfl

@[simp, grind =]
theorem mem_availableBoxes_iff {B : Finset ι} {arrivalTime : ι → ℝ} {τ : ℝ} {i : ι} :
    i ∈ availableBoxes B arrivalTime τ ↔ i ∈ B ∧ arrivalTime i ≤ τ := by
  simp [availableBoxes]

/-- Every box available at time `τ` belongs to the ambient box family `B`. -/
theorem availableBoxes_subset (B : Finset ι) (arrivalTime : ι → ℝ) (τ : ℝ) :
    availableBoxes B arrivalTime τ ⊆ B :=
  @Finset.filter_subset ι (fun i ↦ arrivalTime i ≤ τ) (Classical.decPred _) B

/-- Persistence of box availability: once a box becomes available at time `τ₁`, it remains
available at every later time `τ₂ ≥ τ₁`. -/
theorem availableBoxes_mono {B : Finset ι} {arrivalTime : ι → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    availableBoxes B arrivalTime τ₁ ⊆ availableBoxes B arrivalTime τ₂ := by
  intro i hi
  rw [mem_availableBoxes_iff] at hi ⊢
  exact ⟨hi.1, hi.2.trans hτ⟩

/-- A pair `(pos, τ)` is a feasible time-available orthogonal packing of subset `S ⊆ B` over the
planning horizon `[0, horizon]` if the dispatch ready time satisfies `0 ≤ τ ≤ horizon`, every
selected box `i ∈ S` has arrived by time `τ`, and `pos` is an orthogonal packing of `S` in
`containerDim`. -/
def IsTimeAvailablePacking (horizon : ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (arrivalTime : ι → ℝ) (B S : Finset ι) (pos : ι → Fin 3 → ℝ) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ τ ≤ horizon ∧ S ⊆ B ∧ (∀ i ∈ S, arrivalTime i ≤ τ) ∧
    IsOrthogonalPacking containerDim boxDim S pos

theorem isTimeAvailablePacking_def (horizon : ℝ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (arrivalTime : ι → ℝ) (B S : Finset ι) (pos : ι → Fin 3 → ℝ)
    (τ : ℝ) :
    IsTimeAvailablePacking horizon containerDim boxDim arrivalTime B S pos τ =
      (0 ≤ τ ∧ τ ≤ horizon ∧ S ⊆ B ∧ (∀ i ∈ S, arrivalTime i ≤ τ) ∧
        IsOrthogonalPacking containerDim boxDim S pos) :=
  rfl

@[simp, grind =]
theorem isTimeAvailablePacking_iff {horizon : ℝ} {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {arrivalTime : ι → ℝ} {B S : Finset ι} {pos : ι → Fin 3 → ℝ}
    {τ : ℝ} :
    IsTimeAvailablePacking horizon containerDim boxDim arrivalTime B S pos τ ↔
      0 ≤ τ ∧ τ ≤ horizon ∧ S ⊆ B ∧ (∀ i ∈ S, arrivalTime i ≤ τ) ∧
        IsOrthogonalPacking containerDim boxDim S pos :=
  Iff.rfl

/-- Subset `S` is time-available packable at ready time `τ` over `[0, horizon]` if there exists a
lower-corner placement `pos` forming a time-available orthogonal packing of `S` at `τ`. -/
def IsTimeAvailablePackable (horizon : ℝ) (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (arrivalTime : ι → ℝ) (B S : Finset ι) (τ : ℝ) : Prop :=
  ∃ pos, IsTimeAvailablePacking horizon containerDim boxDim arrivalTime B S pos τ

theorem isTimeAvailablePackable_def (horizon : ℝ) (containerDim : Fin 3 → ℝ)
    (boxDim : ι → Fin 3 → ℝ) (arrivalTime : ι → ℝ) (B S : Finset ι) (τ : ℝ) :
    IsTimeAvailablePackable horizon containerDim boxDim arrivalTime B S τ =
      ∃ pos, IsTimeAvailablePacking horizon containerDim boxDim arrivalTime B S pos τ :=
  rfl

@[simp, grind =]
theorem isTimeAvailablePackable_iff {horizon : ℝ} {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {arrivalTime : ι → ℝ} {B S : Finset ι} {τ : ℝ} :
    IsTimeAvailablePackable horizon containerDim boxDim arrivalTime B S τ ↔
      ∃ pos, IsTimeAvailablePacking horizon containerDim boxDim arrivalTime B S pos τ :=
  Iff.rfl

/-- Temporal-geometric decomposition: at any ready time `τ ∈ [0, horizon]`, a subset `S` is
time-available packable if and only if `S` is contained in `availableBoxes B arrivalTime τ` and is
geometrically orthogonally packable without temporal constraints. -/
theorem isTimeAvailablePackable_iff_subset_availableBoxes {horizon : ℝ}
    {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ} {arrivalTime : ι → ℝ}
    {B S : Finset ι} {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτT : τ ≤ horizon) :
    IsTimeAvailablePackable horizon containerDim boxDim arrivalTime B S τ ↔
      S ⊆ availableBoxes B arrivalTime τ ∧ IsOrthogonallyPackable containerDim boxDim S := by
  constructor
  · rintro ⟨pos, _, _, hSB, harr, hp⟩
    refine ⟨fun i hi ↦ mem_availableBoxes_iff.mpr ⟨hSB hi, harr i hi⟩, ⟨pos, hp⟩⟩
  · rintro ⟨hsub, pos, hp⟩
    refine ⟨pos, hτ₀, hτT, ?_, ?_, hp⟩
    · exact fun i hi ↦ (mem_availableBoxes_iff.mp (hsub hi)).1
    · exact fun i hi ↦ (mem_availableBoxes_iff.mp (hsub hi)).2

end TimeAvailability

/-! ### Optimal loaded volume, unloaded volume, and multi-container ceiling bound -/

section OptimalLoading

variable {ι : Type*}

/-- Finite family of subsets `S ⊆ X` that are orthogonally packable in `containerDim`. -/
noncomputable def packableSubsets (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : Finset (Finset ι) :=
  @Finset.filter (Finset ι) (IsOrthogonallyPackable containerDim boxDim)
    (Classical.decPred _) X.powerset

theorem packableSubsets_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (X : Finset ι) :
    packableSubsets containerDim boxDim X =
      @Finset.filter (Finset ι) (IsOrthogonallyPackable containerDim boxDim)
        (Classical.decPred _) X.powerset :=
  rfl

@[simp, grind =]
theorem mem_packableSubsets_iff {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X S : Finset ι} :
    S ∈ packableSubsets containerDim boxDim X ↔
      S ⊆ X ∧ IsOrthogonallyPackable containerDim boxDim S := by
  simp [packableSubsets]

/-- When `containerDim` is nonnegative, `∅` belongs to `packableSubsets containerDim boxDim X`. -/
theorem empty_mem_packableSubsets {containerDim : Fin 3 → ℝ} (boxDim : ι → Fin 3 → ℝ)
    (hL : ∀ k, 0 ≤ containerDim k) (X : Finset ι) :
    ∅ ∈ packableSubsets containerDim boxDim X :=
  mem_packableSubsets_iff.mpr ⟨Finset.empty_subset X, isOrthogonallyPackable_empty hL⟩

/-- When `containerDim` is nonnegative, `packableSubsets containerDim boxDim X` is nonempty. -/
theorem packableSubsets_nonempty {containerDim : Fin 3 → ℝ} (boxDim : ι → Fin 3 → ℝ)
    (hL : ∀ k, 0 ≤ containerDim k) (X : Finset ι) :
    (packableSubsets containerDim boxDim X).Nonempty :=
  ⟨∅, empty_mem_packableSubsets boxDim hL X⟩

/-- Traditional single-container maximum loaded volume $\mathcal{E}(X)$ achievable from available
boxes `X` inside a container of dimensions `containerDim`, without temporal constraints
(returning `0` when `containerDim` fails coordinatewise nonnegativity). -/
noncomputable def maxLoadedVolume (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : ℝ :=
  @dite ℝ (∀ k, 0 ≤ containerDim k) (Classical.propDecidable _)
    (fun hL ↦ (packableSubsets containerDim boxDim X).sup'
      (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim))
    (fun _ ↦ 0)

theorem maxLoadedVolume_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (X : Finset ι) :
    maxLoadedVolume containerDim boxDim X =
      @dite ℝ (∀ k, 0 ≤ containerDim k) (Classical.propDecidable _)
        (fun hL ↦ (packableSubsets containerDim boxDim X).sup'
          (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim))
        (fun _ ↦ 0) :=
  rfl

/-- Canonical subset `S ⊆ X` attaining the maximum loaded volume `maxLoadedVolume` when
`containerDim` is nonnegative (and `∅` otherwise). -/
noncomputable def optimalLoadedSubset (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : Finset ι :=
  @dite (Finset ι) (∀ k, 0 ≤ containerDim k) (Classical.propDecidable _)
    (fun hL ↦ Classical.choose
      ((packableSubsets containerDim boxDim X).exists_mem_eq_sup'
        (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim)))
    (fun _ ↦ ∅)

theorem optimalLoadedSubset_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    optimalLoadedSubset containerDim boxDim X =
      @dite (Finset ι) (∀ k, 0 ≤ containerDim k) (Classical.propDecidable _)
        (fun hL ↦ Classical.choose
          ((packableSubsets containerDim boxDim X).exists_mem_eq_sup'
            (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim)))
        (fun _ ↦ ∅) :=
  rfl

/-- The chosen optimal loaded subset is always contained in `X`. -/
theorem optimalLoadedSubset_subset (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    optimalLoadedSubset containerDim boxDim X ⊆ X := by
  rw [optimalLoadedSubset]
  split_ifs with hL
  · have hspec := Classical.choose_spec
      ((packableSubsets containerDim boxDim X).exists_mem_eq_sup'
        (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim))
    exact (mem_packableSubsets_iff.mp hspec.1).1
  · exact Finset.empty_subset X

/-- When `containerDim` is nonnegative, `optimalLoadedSubset` is orthogonally packable in
`containerDim`. -/
theorem isOrthogonallyPackable_optimalLoadedSubset {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X : Finset ι} (hL : ∀ k, 0 ≤ containerDim k) :
    IsOrthogonallyPackable containerDim boxDim (optimalLoadedSubset containerDim boxDim X) := by
  rw [optimalLoadedSubset]
  split_ifs
  have hspec := Classical.choose_spec
    ((packableSubsets containerDim boxDim X).exists_mem_eq_sup'
      (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim))
  exact (mem_packableSubsets_iff.mp hspec.1).2

/-- When `containerDim` is nonnegative, `optimalLoadedSubset` attains total volume equal to
`maxLoadedVolume`. -/
theorem totalCuboidVolume_optimalLoadedSubset {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X : Finset ι} (hL : ∀ k, 0 ≤ containerDim k) :
    totalCuboidVolume boxDim (optimalLoadedSubset containerDim boxDim X) =
      maxLoadedVolume containerDim boxDim X := by
  rw [optimalLoadedSubset, maxLoadedVolume]
  split_ifs
  exact (Classical.choose_spec
    ((packableSubsets containerDim boxDim X).exists_mem_eq_sup'
      (packableSubsets_nonempty boxDim hL X) (totalCuboidVolume boxDim))).2.symm

@[simp]
theorem maxLoadedVolume_empty (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    maxLoadedVolume containerDim boxDim ∅ = 0 := by
  rw [maxLoadedVolume]
  split_ifs with hL
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (packableSubsets_nonempty boxDim hL ∅) (totalCuboidVolume boxDim)
        fun S hS ↦ ?_
      have hS0 : S = ∅ := Finset.subset_empty.mp (mem_packableSubsets_iff.mp hS).1
      simp [hS0]
    · have hle := Finset.le_sup' (totalCuboidVolume boxDim)
        (empty_mem_packableSubsets boxDim hL ∅)
      rwa [totalCuboidVolume_empty] at hle
  · rfl

/-- Every orthogonally packable subset `S ⊆ X` has total volume at most `maxLoadedVolume`. -/
theorem totalCuboidVolume_le_maxLoadedVolume {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {S X : Finset ι}
    (hSX : S ⊆ X) (hp : IsOrthogonallyPackable containerDim boxDim S) :
    totalCuboidVolume boxDim S ≤ maxLoadedVolume containerDim boxDim X := by
  have hL : ∀ k, 0 ≤ containerDim k := hp.containerDim_nonneg
  rw [maxLoadedVolume]
  split_ifs
  exact Finset.le_sup' (totalCuboidVolume boxDim) (mem_packableSubsets_iff.mpr ⟨hSX, hp⟩)

/-- `maxLoadedVolume containerDim boxDim X` is the greatest total volume achieved among all
orthogonally packable subsets `S ⊆ X`. -/
theorem isGreatest_maxLoadedVolume {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X : Finset ι} (hL : ∀ k, 0 ≤ containerDim k) :
    IsGreatest
      {v : ℝ | ∃ S ⊆ X, IsOrthogonallyPackable containerDim boxDim S ∧
        totalCuboidVolume boxDim S = v}
      (maxLoadedVolume containerDim boxDim X) := by
  refine ⟨⟨optimalLoadedSubset containerDim boxDim X,
    optimalLoadedSubset_subset containerDim boxDim X,
    isOrthogonallyPackable_optimalLoadedSubset hL,
    totalCuboidVolume_optimalLoadedSubset hL⟩, ?_⟩
  rintro _ ⟨S, hSX, hp, rfl⟩
  exact totalCuboidVolume_le_maxLoadedVolume hSX hp

/-- At any valid ready time `τ ∈ [0, horizon]`, the maximum loaded volume over all subsets `S` that
are time-available packable at `τ` equals `maxLoadedVolume` evaluated on
`availableBoxes B arrivalTime τ`. -/
theorem isGreatest_loadedVolume_at_readyTime {horizon : ℝ} {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {arrivalTime : ι → ℝ} {B : Finset ι} {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτT : τ ≤ horizon) (hL : ∀ k, 0 ≤ containerDim k) :
    IsGreatest
      {v : ℝ | ∃ S, IsTimeAvailablePackable horizon containerDim boxDim arrivalTime B S τ ∧
        totalCuboidVolume boxDim S = v}
      (maxLoadedVolume containerDim boxDim (availableBoxes B arrivalTime τ)) := by
  have hset :
      {v : ℝ | ∃ S, IsTimeAvailablePackable horizon containerDim boxDim arrivalTime B S τ ∧
        totalCuboidVolume boxDim S = v} =
      {v : ℝ | ∃ S ⊆ availableBoxes B arrivalTime τ,
        IsOrthogonallyPackable containerDim boxDim S ∧ totalCuboidVolume boxDim S = v} := by
    ext v
    simp only [Set.mem_ofPred_eq, isTimeAvailablePackable_iff_subset_availableBoxes hτ₀ hτT,
      and_assoc]
  rw [hset]
  exact isGreatest_maxLoadedVolume hL

/-- `maxLoadedVolume` is always nonnegative (since `∅` is packable with zero loaded volume). -/
theorem maxLoadedVolume_nonneg (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    0 ≤ maxLoadedVolume containerDim boxDim X := by
  rw [maxLoadedVolume]
  split_ifs with hL
  · have hle := Finset.le_sup' (totalCuboidVolume boxDim)
      (empty_mem_packableSubsets boxDim hL X)
    rwa [totalCuboidVolume_empty] at hle
  · exact le_rfl

/-- If `containerDim` and all boxes in `X` have nonnegative side lengths, `maxLoadedVolume` never
exceeds the container volume `cuboidVolume containerDim`. -/
theorem maxLoadedVolume_le_cuboidVolume {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X : Finset ι} (hL : ∀ k, 0 ≤ containerDim k) (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k) :
    maxLoadedVolume containerDim boxDim X ≤ cuboidVolume containerDim := by
  rw [← totalCuboidVolume_optimalLoadedSubset hL]
  exact totalCuboidVolume_le_of_isOrthogonallyPackable
    (fun i hi ↦ hbox i (optimalLoadedSubset_subset containerDim boxDim X hi))
    (isOrthogonallyPackable_optimalLoadedSubset hL)

/-- Enlarging the available box set can only increase or preserve `maxLoadedVolume`. -/
theorem maxLoadedVolume_mono {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X Y : Finset ι} (hXY : X ⊆ Y) :
    maxLoadedVolume containerDim boxDim X ≤ maxLoadedVolume containerDim boxDim Y := by
  by_cases hL : ∀ k, 0 ≤ containerDim k
  · rw [← totalCuboidVolume_optimalLoadedSubset (X := X) hL]
    exact totalCuboidVolume_le_maxLoadedVolume
      ((optimalLoadedSubset_subset containerDim boxDim X).trans hXY)
      (isOrthogonallyPackable_optimalLoadedSubset hL)
  · rw [maxLoadedVolume, maxLoadedVolume]
    split_ifs
    exact le_rfl

/-- Waiting longer in continuous time can only increase or preserve `maxLoadedVolume` on the
available box set. -/
theorem maxLoadedVolume_availableBoxes_mono {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {B : Finset ι} {arrivalTime : ι → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    maxLoadedVolume containerDim boxDim (availableBoxes B arrivalTime τ₁) ≤
      maxLoadedVolume containerDim boxDim (availableBoxes B arrivalTime τ₂) :=
  maxLoadedVolume_mono (availableBoxes_mono hτ)

/-- Subadditivity of marginal loaded volume: adding newly arrived boxes `Y \ X` to `X` increases
`maxLoadedVolume` by at most the total volume of `Y \ X`. -/
theorem maxLoadedVolume_sub_le_sdiff [DecidableEq ι] {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X Y : Finset ι} (hXY : X ⊆ Y)
    (hbox : ∀ i ∈ Y \ X, ∀ k, 0 ≤ boxDim i k) (hL : ∀ k, 0 ≤ containerDim k) :
    maxLoadedVolume containerDim boxDim Y - maxLoadedVolume containerDim boxDim X ≤
      totalCuboidVolume boxDim (Y \ X) := by
  let S := optimalLoadedSubset containerDim boxDim Y
  have hSY : S ⊆ Y := optimalLoadedSubset_subset containerDim boxDim Y
  have hSpack : IsOrthogonallyPackable containerDim boxDim S :=
    isOrthogonallyPackable_optimalLoadedSubset hL
  have hSX_pack : IsOrthogonallyPackable containerDim boxDim (S ∩ X) :=
    hSpack.subset Finset.inter_subset_left
  have hSX_le : totalCuboidVolume boxDim (S ∩ X) ≤ maxLoadedVolume containerDim boxDim X :=
    totalCuboidVolume_le_maxLoadedVolume Finset.inter_subset_right hSX_pack
  have hsplit : totalCuboidVolume boxDim S =
      totalCuboidVolume boxDim (S \ X) + totalCuboidVolume boxDim (S ∩ X) := by
    rw [totalCuboidVolume, totalCuboidVolume, totalCuboidVolume,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter S X), Finset.sdiff_union_inter]
  have hsdiff_sub : S \ X ⊆ Y \ X := Finset.sdiff_subset_sdiff hSY (Finset.Subset.refl X)
  have hyx : totalCuboidVolume boxDim (Y \ X) =
      totalCuboidVolume boxDim Y - totalCuboidVolume boxDim X := by
    rw [totalCuboidVolume, Finset.sum_sdiff_eq_sub hXY, ← totalCuboidVolume, ← totalCuboidVolume]
  have hsdiff_le : totalCuboidVolume boxDim (S \ X) ≤
      totalCuboidVolume boxDim Y - totalCuboidVolume boxDim X :=
    (totalCuboidVolume_mono hsdiff_sub hbox).trans_eq hyx
  have hvolY : totalCuboidVolume boxDim S = maxLoadedVolume containerDim boxDim Y :=
    totalCuboidVolume_optimalLoadedSubset hL
  linarith

/-- If the entire set `X` of nonnegative boxes is orthogonally packable in `containerDim`, then
`maxLoadedVolume containerDim boxDim X` equals `totalCuboidVolume boxDim X`. -/
theorem maxLoadedVolume_eq_totalCuboidVolume_of_isOrthogonallyPackable
    {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ} {X : Finset ι}
    (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k)
    (hp : IsOrthogonallyPackable containerDim boxDim X) :
    maxLoadedVolume containerDim boxDim X = totalCuboidVolume boxDim X := by
  have hL : ∀ k, 0 ≤ containerDim k := hp.containerDim_nonneg
  refine le_antisymm ?_ (totalCuboidVolume_le_maxLoadedVolume (Finset.Subset.refl X) hp)
  rw [← totalCuboidVolume_optimalLoadedSubset hL]
  exact totalCuboidVolume_mono (optimalLoadedSubset_subset containerDim boxDim X) hbox

/-- Unloaded box volume $\overline{\mathcal{E}}(X) = \sum_{i \in X} \mathrm{vol}(i) -
\mathcal{E}(X)$ remaining outside the container after an optimal single-container loading of `X`. -/
noncomputable def unloadedVolume (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : ℝ :=
  totalCuboidVolume boxDim X - maxLoadedVolume containerDim boxDim X

theorem unloadedVolume_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) (X : Finset ι) :
    unloadedVolume containerDim boxDim X =
      totalCuboidVolume boxDim X - maxLoadedVolume containerDim boxDim X :=
  rfl

@[simp]
theorem unloadedVolume_empty (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    unloadedVolume containerDim boxDim ∅ = 0 := by
  simp [unloadedVolume]

/-- For any optimal packable subset `S ⊆ X` attaining `maxLoadedVolume`, the total volume of the
unpacked complement `X \ S` equals `unloadedVolume containerDim boxDim X`, showing that
$\overline{\mathcal{E}}(X)$ is independent of the choice of optimal packing. -/
theorem totalCuboidVolume_sdiff_eq_unloadedVolume [DecidableEq ι] {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X S : Finset ι} (hSX : S ⊆ X)
    (hopt : totalCuboidVolume boxDim S = maxLoadedVolume containerDim boxDim X) :
    totalCuboidVolume boxDim (X \ S) = unloadedVolume containerDim boxDim X := by
  rw [totalCuboidVolume, Finset.sum_sdiff_eq_sub hSX, ← totalCuboidVolume,
    ← totalCuboidVolume, hopt, unloadedVolume]

/-- When `containerDim` is nonnegative, `unloadedVolume` equals the total volume of the complement
`X \ optimalLoadedSubset containerDim boxDim X`. -/
theorem unloadedVolume_eq_sdiff_optimalLoadedSubset [DecidableEq ι] {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X : Finset ι} (hL : ∀ k, 0 ≤ containerDim k) :
    unloadedVolume containerDim boxDim X =
      totalCuboidVolume boxDim (X \ optimalLoadedSubset containerDim boxDim X) :=
  (totalCuboidVolume_sdiff_eq_unloadedVolume
    (optimalLoadedSubset_subset containerDim boxDim X)
    (totalCuboidVolume_optimalLoadedSubset hL)).symm

/-- When `containerDim` and all boxes in `X` have nonnegative side lengths, `unloadedVolume` is
nonnegative. -/
theorem unloadedVolume_nonneg {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X : Finset ι} (hL : ∀ k, 0 ≤ containerDim k) (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k) :
    0 ≤ unloadedVolume containerDim boxDim X := by
  rw [unloadedVolume, sub_nonneg, ← totalCuboidVolume_optimalLoadedSubset hL]
  exact totalCuboidVolume_mono (optimalLoadedSubset_subset containerDim boxDim X) hbox

/-- Monotonicity of unloaded volume: enlarging the available set of nonnegative boxes from `X` to
`Y` cannot decrease the remaining unloaded volume `unloadedVolume`. -/
theorem unloadedVolume_mono {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X Y : Finset ι} (hXY : X ⊆ Y) (hL : ∀ k, 0 ≤ containerDim k)
    (hbox : ∀ i ∈ Y, ∀ k, 0 ≤ boxDim i k) :
    unloadedVolume containerDim boxDim X ≤ unloadedVolume containerDim boxDim Y := by
  classical
  have hsub := maxLoadedVolume_sub_le_sdiff hXY
    (fun i hi ↦ hbox i (Finset.sdiff_subset hi)) hL
  have hsum : totalCuboidVolume boxDim (Y \ X) =
      totalCuboidVolume boxDim Y - totalCuboidVolume boxDim X := by
    rw [totalCuboidVolume, Finset.sum_sdiff_eq_sub hXY, ← totalCuboidVolume, ← totalCuboidVolume]
  rw [unloadedVolume, unloadedVolume]
  linarith

/-- If `X` consists of nonnegative boxes and is orthogonally packable in `containerDim`, then the
unloaded volume `unloadedVolume containerDim boxDim X` is zero. -/
theorem unloadedVolume_eq_zero_of_isOrthogonallyPackable {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X : Finset ι}
    (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k)
    (hp : IsOrthogonallyPackable containerDim boxDim X) :
    unloadedVolume containerDim boxDim X = 0 := by
  rw [unloadedVolume, maxLoadedVolume_eq_totalCuboidVolume_of_isOrthogonallyPackable hbox hp,
    sub_self]

/-- Fraction of empty container volume $1 - \mathcal{E}(X)/(L_1L_2L_3)$ remaining when loading an
optimal subset of `X` into `containerDim`. -/
noncomputable def emptyVolumeFraction (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) : ℝ :=
  1 - maxLoadedVolume containerDim boxDim X / cuboidVolume containerDim

theorem emptyVolumeFraction_def (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    emptyVolumeFraction containerDim boxDim X =
      1 - maxLoadedVolume containerDim boxDim X / cuboidVolume containerDim :=
  rfl

@[simp]
theorem emptyVolumeFraction_empty (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ) :
    emptyVolumeFraction containerDim boxDim ∅ = 1 := by
  simp [emptyVolumeFraction]

/-- In a container of strictly positive dimensions, `emptyVolumeFraction` is nonnegative whenever
all boxes in `X` have nonnegative side lengths. -/
theorem emptyVolumeFraction_nonneg {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X : Finset ι} (hL : ∀ k, 0 < containerDim k) (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k) :
    0 ≤ emptyVolumeFraction containerDim boxDim X := by
  rw [emptyVolumeFraction, sub_nonneg, div_le_one (cuboidVolume_pos hL)]
  exact maxLoadedVolume_le_cuboidVolume (fun k ↦ (hL k).le) hbox

/-- `emptyVolumeFraction` never exceeds `1`. -/
theorem emptyVolumeFraction_le_one (containerDim : Fin 3 → ℝ) (boxDim : ι → Fin 3 → ℝ)
    (X : Finset ι) :
    emptyVolumeFraction containerDim boxDim X ≤ 1 := by
  by_cases hL : ∀ k, 0 ≤ containerDim k
  · rw [emptyVolumeFraction, sub_le_self_iff]
    exact div_nonneg (maxLoadedVolume_nonneg containerDim boxDim X) (cuboidVolume_nonneg hL)
  · rw [emptyVolumeFraction, maxLoadedVolume]
    split_ifs
    simp

/-- Enlarging the available box set decreases or preserves `emptyVolumeFraction` in any container
of strictly positive dimensions. -/
theorem emptyVolumeFraction_anti {containerDim : Fin 3 → ℝ} {boxDim : ι → Fin 3 → ℝ}
    {X Y : Finset ι} (hXY : X ⊆ Y) (hL : ∀ k, 0 < containerDim k) :
    emptyVolumeFraction containerDim boxDim Y ≤ emptyVolumeFraction containerDim boxDim X := by
  rw [emptyVolumeFraction, emptyVolumeFraction]
  have hdiv : maxLoadedVolume containerDim boxDim X / cuboidVolume containerDim ≤
      maxLoadedVolume containerDim boxDim Y / cuboidVolume containerDim :=
    div_le_div_of_nonneg_right (maxLoadedVolume_mono hXY)
      (cuboidVolume_nonneg fun k ↦ (hL k).le)
  linarith

/-- Waiting longer in continuous time decreases or preserves `emptyVolumeFraction` on the available
box set in any container of strictly positive dimensions. -/
theorem emptyVolumeFraction_availableBoxes_anti {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {B : Finset ι} {arrivalTime : ι → ℝ} {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (hL : ∀ k, 0 < containerDim k) :
    emptyVolumeFraction containerDim boxDim (availableBoxes B arrivalTime τ₂) ≤
      emptyVolumeFraction containerDim boxDim (availableBoxes B arrivalTime τ₁) :=
  emptyVolumeFraction_anti (availableBoxes_mono hτ) hL

private lemma sum_biUnion_le_of_nonneg {κ : Type*} [DecidableEq ι] (s : Finset κ)
    (t : κ → Finset ι) (f : ι → ℝ) (hf : ∀ r ∈ s, ∀ i ∈ t r, 0 ≤ f i) :
    ∑ i ∈ s.biUnion t, f i ≤ ∑ r ∈ s, ∑ i ∈ t r, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hrs]
    have h1 : ∑ i ∈ t r ∪ s.biUnion t, f i ≤
        ∑ i ∈ t r, f i + ∑ i ∈ s.biUnion t, f i := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ i ∈ t r ∩ s.biUnion t, f i :=
        Finset.sum_nonneg fun i hi ↦
          hf r (Finset.mem_insert_self r s) i (Finset.mem_of_mem_inter_left hi)
      linarith
    have h2 := ih fun r' hr' i hi ↦ hf r' (Finset.mem_insert_of_mem hr') i hi
    linarith

/-- Multi-container terminal ceiling bound: if `S₀ ⊆ X` is orthogonally packable in the primary
container `containerDim` and `m` additional identical containers orthogonally pack subsets
`C 0, ..., C (m - 1)` covering the remaining boxes `X \ S₀`, then
`⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ ≤ m`. -/
theorem ceil_unloadedVolume_div_le_of_cover [DecidableEq ι] {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X S₀ : Finset ι} {m : ℕ} {C : Fin m → Finset ι}
    (hL : ∀ k, 0 < containerDim k) (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k)
    (hS₀_sub : S₀ ⊆ X) (hS₀_pack : IsOrthogonallyPackable containerDim boxDim S₀)
    (hcover : X \ S₀ ⊆ Finset.univ.biUnion C)
    (hC : ∀ r : Fin m, C r ⊆ X ∧ IsOrthogonallyPackable containerDim boxDim (C r)) :
    ⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ ≤ (m : ℤ) := by
  have hS₀_vol : totalCuboidVolume boxDim S₀ ≤ maxLoadedVolume containerDim boxDim X :=
    totalCuboidVolume_le_maxLoadedVolume hS₀_sub hS₀_pack
  have hunl_le_sdiff : unloadedVolume containerDim boxDim X ≤
      totalCuboidVolume boxDim (X \ S₀) := by
    have hsdiff : totalCuboidVolume boxDim (X \ S₀) =
        totalCuboidVolume boxDim X - totalCuboidVolume boxDim S₀ := by
      rw [totalCuboidVolume, Finset.sum_sdiff_eq_sub hS₀_sub,
        ← totalCuboidVolume, ← totalCuboidVolume]
    rw [unloadedVolume, hsdiff]
    linarith
  have hbiU_box : ∀ i ∈ Finset.univ.biUnion C, ∀ k, 0 ≤ boxDim i k := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
    exact hbox i ((hC r).1 hir)
  have hsdiff_le_biU : totalCuboidVolume boxDim (X \ S₀) ≤
      totalCuboidVolume boxDim (Finset.univ.biUnion C) :=
    totalCuboidVolume_mono hcover hbiU_box
  have hbiU_le_sum : totalCuboidVolume boxDim (Finset.univ.biUnion C) ≤
      ∑ r : Fin m, totalCuboidVolume boxDim (C r) :=
    sum_biUnion_le_of_nonneg Finset.univ C (fun i ↦ cuboidVolume (boxDim i))
      fun r _ i hir ↦ cuboidVolume_nonneg (hbox i ((hC r).1 hir))
  have hsum_le_m : ∑ r : Fin m, totalCuboidVolume boxDim (C r) ≤
      (m : ℝ) * cuboidVolume containerDim := by
    calc
      ∑ r : Fin m, totalCuboidVolume boxDim (C r)
          ≤ ∑ _r : Fin m, cuboidVolume containerDim :=
            Finset.sum_le_sum fun r _ ↦
              totalCuboidVolume_le_of_isOrthogonallyPackable
                (fun i hi ↦ hbox i ((hC r).1 hi)) (hC r).2
      _ = (m : ℝ) * cuboidVolume containerDim := by simp
  have hunl_le : unloadedVolume containerDim boxDim X ≤ (m : ℝ) * cuboidVolume containerDim :=
    hunl_le_sdiff.trans (hsdiff_le_biU.trans (hbiU_le_sum.trans hsum_le_m))
  have hdiv_le : unloadedVolume containerDim boxDim X / cuboidVolume containerDim ≤ (m : ℝ) :=
    (div_le_iff₀ (cuboidVolume_pos hL)).mpr hunl_le
  exact Int.ceil_le.mpr (by exact_mod_cast hdiv_le)

/-- Multi-container terminal volume bound: under the hypotheses of
`ceil_unloadedVolume_div_le_of_cover`, the terminal holding penalty
`cuboidVolume containerDim * ⌈unloadedVolume / cuboidVolume⌉` is bounded above by the total
Euclidean volume `m * cuboidVolume containerDim` of the `m` additional containers. -/
theorem mul_ceil_unloadedVolume_div_le_of_cover [DecidableEq ι] {containerDim : Fin 3 → ℝ}
    {boxDim : ι → Fin 3 → ℝ} {X S₀ : Finset ι} {m : ℕ} {C : Fin m → Finset ι}
    (hL : ∀ k, 0 < containerDim k) (hbox : ∀ i ∈ X, ∀ k, 0 ≤ boxDim i k)
    (hS₀_sub : S₀ ⊆ X) (hS₀_pack : IsOrthogonallyPackable containerDim boxDim S₀)
    (hcover : X \ S₀ ⊆ Finset.univ.biUnion C)
    (hC : ∀ r : Fin m, C r ⊆ X ∧ IsOrthogonallyPackable containerDim boxDim (C r)) :
    cuboidVolume containerDim *
        (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ) ≤
      (m : ℝ) * cuboidVolume containerDim := by
  have hceil :
      (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast ceil_unloadedVolume_div_le_of_cover hL hbox hS₀_sub hS₀_pack hcover hC
  have hvol_nonneg : 0 ≤ cuboidVolume containerDim := cuboidVolume_nonneg fun k ↦ (hL k).le
  calc
    cuboidVolume containerDim *
        (⌈unloadedVolume containerDim boxDim X / cuboidVolume containerDim⌉ : ℝ)
        ≤ cuboidVolume containerDim * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hceil hvol_nonneg
    _ = (m : ℝ) * cuboidVolume containerDim := mul_comm _ _

end OptimalLoading

/-! ### Concrete three-dimensional packing benchmark -/

section ConcreteBenchmark

/-- Dimensions `(2, 1, 1)` of a two-unit container in $\mathbb{R}^3$. -/
def twoUnitContainerDim : Fin 3 → ℝ :=
  fun k ↦ if k = 0 then 2 else 1

theorem twoUnitContainerDim_def :
    twoUnitContainerDim = fun k ↦ if k = 0 then 2 else 1 :=
  rfl

@[simp, grind =]
theorem twoUnitContainerDim_zero : twoUnitContainerDim 0 = 2 := by
  simp [twoUnitContainerDim]

@[simp, grind =]
theorem twoUnitContainerDim_one : twoUnitContainerDim 1 = 1 := by
  simp [twoUnitContainerDim]

@[simp, grind =]
theorem twoUnitContainerDim_two : twoUnitContainerDim 2 = 1 := by
  simp [twoUnitContainerDim]

/-- All side lengths of `twoUnitContainerDim` are strictly positive. -/
theorem twoUnitContainerDim_pos : ∀ k, 0 < twoUnitContainerDim k := by
  intro k
  fin_cases k <;> norm_num

/-- All side lengths of `twoUnitContainerDim` are nonnegative. -/
theorem twoUnitContainerDim_nonneg : ∀ k, 0 ≤ twoUnitContainerDim k :=
  fun k ↦ (twoUnitContainerDim_pos k).le

@[simp]
theorem cuboidVolume_twoUnitContainerDim : cuboidVolume twoUnitContainerDim = 2 := by
  rw [cuboidVolume_eq_mul]
  norm_num

/-- Uniform unit-cube dimensions `(1, 1, 1)` for every box index in `ι`. -/
def unitCubeBoxDim {ι : Type*} : ι → Fin 3 → ℝ :=
  fun _ _ ↦ 1

theorem unitCubeBoxDim_def {ι : Type*} :
    (unitCubeBoxDim : ι → Fin 3 → ℝ) = fun _ _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem unitCubeBoxDim_apply {ι : Type*} (i : ι) (k : Fin 3) :
    unitCubeBoxDim i k = 1 :=
  rfl

/-- Every axis length of `unitCubeBoxDim` is strictly positive. -/
theorem unitCubeBoxDim_pos {ι : Type*} (i : ι) (k : Fin 3) :
    0 < unitCubeBoxDim i k := by
  norm_num

/-- Every axis length of `unitCubeBoxDim` is nonnegative. -/
theorem unitCubeBoxDim_nonneg {ι : Type*} (i : ι) (k : Fin 3) :
    0 ≤ unitCubeBoxDim i k := by
  norm_num

@[simp]
theorem cuboidVolume_unitCubeBoxDim {ι : Type*} (i : ι) :
    cuboidVolume (unitCubeBoxDim i) = 1 := by
  rw [cuboidVolume_eq_mul]
  norm_num

@[simp]
theorem totalCuboidVolume_unitCubeBoxDim {ι : Type*} (S : Finset ι) :
    totalCuboidVolume unitCubeBoxDim S = (S.card : ℝ) := by
  simp [totalCuboidVolume]

/-- Any finite set `S` of at most two unit cubes is orthogonally packable inside the $2 \times 1
\times 1$ container `twoUnitContainerDim`. -/
theorem isOrthogonallyPackable_twoUnitContainerDim_of_card_le_two {ι : Type*} {S : Finset ι}
    (hS : S.card ≤ 2) :
    IsOrthogonallyPackable twoUnitContainerDim unitCubeBoxDim S := by
  classical
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    exact isOrthogonallyPackable_empty twoUnitContainerDim_nonneg
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨0, twoUnitContainerDim_nonneg, fun i hi k ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · fin_cases k <;> norm_num
    · rw [Finset.mem_singleton] at hi hj
      exact absurd (hi.trans hj.symm) hij
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    let pos : ι → Fin 3 → ℝ := fun i k ↦ if i = a then 0 else if k = 0 then 1 else 0
    refine ⟨pos, twoUnitContainerDim_nonneg, fun i hi k ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · by_cases hia : i = a <;> fin_cases k <;>
        simp only [pos, hia, ↓reduceIte, unitCubeBoxDim_apply] <;> norm_num
    · rw [Finset.mem_insert, Finset.mem_singleton] at hi hj
      refine ⟨0, ?_⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · left
        simp [pos, hab.symm]
      · right
        simp [pos, hab.symm]
      · exact absurd rfl hij

/-- For any set `S` of at most two unit cubes, the maximum loaded volume in `twoUnitContainerDim`
equals `S.card`. -/
theorem maxLoadedVolume_twoUnitContainerDim_of_card_le_two {ι : Type*} {S : Finset ι}
    (hS : S.card ≤ 2) :
    maxLoadedVolume twoUnitContainerDim unitCubeBoxDim S = (S.card : ℝ) := by
  rw [maxLoadedVolume_eq_totalCuboidVolume_of_isOrthogonallyPackable
    (fun i _ k ↦ unitCubeBoxDim_nonneg i k)
    (isOrthogonallyPackable_twoUnitContainerDim_of_card_le_two hS),
    totalCuboidVolume_unitCubeBoxDim]

/-- For any set `S` of at most two unit cubes, the unloaded volume in `twoUnitContainerDim` is
zero. -/
theorem unloadedVolume_twoUnitContainerDim_of_card_le_two {ι : Type*} {S : Finset ι}
    (hS : S.card ≤ 2) :
    unloadedVolume twoUnitContainerDim unitCubeBoxDim S = 0 :=
  unloadedVolume_eq_zero_of_isOrthogonallyPackable
    (fun i _ k ↦ unitCubeBoxDim_nonneg i k)
    (isOrthogonallyPackable_twoUnitContainerDim_of_card_le_two hS)

/-- Three unit cubes (`Finset.univ : Finset (Fin 3)`) cannot be orthogonally packed into the
$2 \times 1 \times 1$ container `twoUnitContainerDim`. -/
theorem not_isOrthogonallyPackable_twoUnitContainerDim_univ :
    ¬ IsOrthogonallyPackable twoUnitContainerDim unitCubeBoxDim
      (Finset.univ : Finset (Fin 3)) := by
  intro hp
  have hle := totalCuboidVolume_le_of_isOrthogonallyPackable
    (fun i _ k ↦ unitCubeBoxDim_nonneg i k) hp
  simp only [totalCuboidVolume_unitCubeBoxDim, cuboidVolume_twoUnitContainerDim,
    Finset.card_univ, Fintype.card_fin] at hle
  norm_num at hle

/-- With three available unit cubes (`Finset.univ : Finset (Fin 3)`), the maximum loaded volume in
`twoUnitContainerDim` is `2`. -/
theorem maxLoadedVolume_twoUnitContainerDim_univ :
    maxLoadedVolume twoUnitContainerDim unitCubeBoxDim (Finset.univ : Finset (Fin 3)) = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using maxLoadedVolume_le_cuboidVolume twoUnitContainerDim_nonneg
      (X := (Finset.univ : Finset (Fin 3))) (fun i _ k ↦ unitCubeBoxDim_nonneg i k)
  · let S₀ : Finset (Fin 3) := {0, 1}
    have hcard : S₀.card = 2 := by decide
    have hpack : IsOrthogonallyPackable twoUnitContainerDim unitCubeBoxDim S₀ :=
      isOrthogonallyPackable_twoUnitContainerDim_of_card_le_two hcard.le
    have hle := totalCuboidVolume_le_maxLoadedVolume (Finset.subset_univ S₀) hpack
    simpa [totalCuboidVolume_unitCubeBoxDim, hcard] using hle

/-- With three available unit cubes (`Finset.univ : Finset (Fin 3)`), the unloaded volume in
`twoUnitContainerDim` is `1`. -/
theorem unloadedVolume_twoUnitContainerDim_univ :
    unloadedVolume twoUnitContainerDim unitCubeBoxDim (Finset.univ : Finset (Fin 3)) = 1 := by
  rw [unloadedVolume, totalCuboidVolume_unitCubeBoxDim, maxLoadedVolume_twoUnitContainerDim_univ]
  simp only [Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Sharpness witness for `ceil_unloadedVolume_div_le_of_cover` on the three-unit-cube benchmark:
after packing `{0, 1}` into the primary $2 \times 1 \times 1$ container, the remaining box `{2}`
fits in `m = 1` additional container and `⌈unloadedVolume / cuboidVolume⌉ = 1`. -/
theorem ceil_unloadedVolume_div_twoUnitContainerDim_univ :
    ⌈unloadedVolume twoUnitContainerDim unitCubeBoxDim (Finset.univ : Finset (Fin 3)) /
      cuboidVolume twoUnitContainerDim⌉ = 1 := by
  rw [unloadedVolume_twoUnitContainerDim_univ, cuboidVolume_twoUnitContainerDim]
  norm_num

end ConcreteBenchmark

end Papers.arxiv_1907_06701
