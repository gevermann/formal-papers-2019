module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Ellerman, "A Graph-theoretic Method to Define any Boolean Operation on Partitions",
arXiv:1906.04539v1, https://arxiv.org/abs/1906.04539 (DOI: 10.26493/2590-9770.1259.9d5). Original
paper copyright (c) 2019 David Ellerman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Setoid.Partition

/-!
# Partition Basics, Join, and Meet via Simple Graphs

This module formalizes Sections 1, 2, and 3 of David Ellerman, *A Graph-theoretic Method to Define
any Boolean Operation on Partitions* (`arXiv:1906.04539v1`), working over an arbitrary universe
`U : Type*` on canonical `Setoid.Partitions U`, `Setoid U`, and `SimpleGraph U` carriers without
finiteness or decidability assumptions.

## Main declarations

* `Papers.arxiv_1906_04539.toPartition`: the partition of vertices of a simple graph into connected
  components.
* `Papers.arxiv_1906_04539.inditRel`, `Papers.arxiv_1906_04539.inditSetoid`,
  `Papers.arxiv_1906_04539.indit`: the indistinction equivalence relation and indit set of a
  partition.
* `Papers.arxiv_1906_04539.dit`: the distinction (apartness) relation of a partition as the
  complement of its indit set.
* `Papers.arxiv_1906_04539.blockOf`: the unique block of a partition containing a given element.
* `Papers.arxiv_1906_04539.Refines`, `Papers.arxiv_1906_04539.discrete`,
  `Papers.arxiv_1906_04539.indiscrete`: the refinement partial order on partitions (`OrderDual` of
  Mathlib's unrefinement order) together with its top (`discrete`) and bottom (`indiscrete`)
  elements.
* `Papers.arxiv_1906_04539.blocksJoin`, `Papers.arxiv_1906_04539.joinGraph`,
  `Papers.arxiv_1906_04539.graphJoin_eq_blocksJoin`: the set-of-blocks join of two partitions via
  non-empty block intersections, the corresponding join graph, and their equality.
* `Papers.arxiv_1906_04539.overlapRel`, `Papers.arxiv_1906_04539.overlapClosure`,
  `Papers.arxiv_1906_04539.blocksMeet`, `Papers.arxiv_1906_04539.meetGraph`,
  `Papers.arxiv_1906_04539.overlapClosure_iff_reachable_meetGraph`,
  `Papers.arxiv_1906_04539.graphMeet_eq_blocksMeet`: Ore's block-overlap equivalence closure, the
  set-of-blocks meet of two partitions, the corresponding meet graph, the equivalence between
  overlap chains and graph reachability, and the equality of the two meet constructions.

## Source correspondence

* Section 1 (`PortorozPaper.tex`, lines 75–144): partitions as collections of disjoint non-empty
  blocks covering `U`, indit sets (`Papers.arxiv_1906_04539.indit`), dit sets
  (`Papers.arxiv_1906_04539.dit`), the refinement partial order (`Papers.arxiv_1906_04539.Refines`,
  `refines_iff_dit_subset`, `refines_iff_le_dual`), the discrete partition
  (`Papers.arxiv_1906_04539.discrete`), and the indiscrete partition
  (`Papers.arxiv_1906_04539.indiscrete`, with `[Nonempty U]` made explicit for `toSet_indiscrete`
  since empty blocks are excluded from `Setoid.IsPartition`).
* Section 2 (`PortorozPaper.tex`, lines 145–192): set-of-blocks join
  (`Papers.arxiv_1906_04539.blocksJoin`), ditset union identity (`dit_blocksJoin_eq_union`), join
  graph (`Papers.arxiv_1906_04539.joinGraph`), and connected-component characterization
  (`Papers.arxiv_1906_04539.graphJoin_eq_blocksJoin`).
* Section 3 (`PortorozPaper.tex`, lines 193–255): Ore's overlap relation and equivalence closure on
  combined blocks (`Papers.arxiv_1906_04539.overlapRel`, `Papers.arxiv_1906_04539.overlapClosure`),
  set-of-blocks meet (`Papers.arxiv_1906_04539.blocksMeet`), meet graph
  (`Papers.arxiv_1906_04539.meetGraph`), overlap-chain versus graph-reachability equivalence
  (`Papers.arxiv_1906_04539.overlapClosure_iff_reachable_meetGraph`,
  `Papers.arxiv_1906_04539.overlapClosure_iff_exists_reachable_meetGraph`), and connected-component
  characterization (`Papers.arxiv_1906_04539.graphMeet_eq_blocksMeet`).
-/

@[expose] public section

namespace Papers.arxiv_1906_04539

open Setoid (Partitions)

section GraphPartition

open SimpleGraph (ConnectedComponent)

variable {U : Type*}

/-- The partition of `U` induced by the connected components of a simple graph `G`, defined via the
canonical order isomorphism from `Setoid U` applied to `G.reachableSetoid`. -/
def toPartition (G : SimpleGraph U) : Setoid.Partitions U :=
  Setoid.Partition.orderIso U G.reachableSetoid

/-- Definitional unfolding of `Papers.arxiv_1906_04539.toPartition` in terms of
`G.reachableSetoid`. -/
theorem toPartition_def (G : SimpleGraph U) :
    toPartition G = Setoid.Partition.orderIso U G.reachableSetoid :=
  rfl

/-- A subset `B` of vertices is a block of `G.toPartition` if and only if `B` is the support of
some connected component of `G`. -/
@[simp]
theorem mem_toSet_toPartition_iff (G : SimpleGraph U) {B : Set U} :
    B ∈ (toPartition G).toSet ↔ ∃ c : G.ConnectedComponent, c.supp = B := by
  rw [ConnectedComponent.exists]
  change (∃ y : U, B = { x | G.Reachable x y }) ↔ ∃ v : U, (G.connectedComponentMk v).supp = B
  refine exists_congr fun v ↦ ?_
  have hsupp : (G.connectedComponentMk v).supp = { x | G.Reachable x v } := by
    ext x
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
  rw [hsupp, eq_comm]

/-- Two simple graphs with the same reachability relation induce the same connected-component
partition. -/
theorem toPartition_eq_of_reachable_eq {G₁ G₂ : SimpleGraph U}
    (h : ∀ u v, G₁.Reachable u v ↔ G₂.Reachable u v) :
    toPartition G₁ = toPartition G₂ := by
  simp only [toPartition_def, EmbeddingLike.apply_eq_iff_eq]
  ext u v
  exact h u v

end GraphPartition

section Section1

variable {U : Type*}

/-- The indistinction relation of a partition `π`: two elements `u` and `v` are related when they
belong to a common block of `π`. -/
def inditRel (π : Partitions U) (u v : U) : Prop :=
  ∃ B ∈ π.toSet, u ∈ B ∧ v ∈ B

/-- Definitional unfolding of `Papers.arxiv_1906_04539.inditRel`. -/
theorem inditRel_def (π : Partitions U) (u v : U) :
    inditRel π u v ↔ ∃ B ∈ π.toSet, u ∈ B ∧ v ∈ B :=
  Iff.rfl

/-- Two elements satisfy `π.inditRel` if and only if they are related by the equivalence relation
`Setoid.mkClasses` associated to `π.toSet`. -/
theorem inditRel_iff_mkClasses (π : Partitions U) {u v : U} :
    inditRel π u v ↔ Setoid.mkClasses π.toSet π.isPartition.2 u v := by
  constructor
  · rintro ⟨B, hB, hu, hv⟩ s hs hus
    rwa [Setoid.eq_of_mem_eqv_class π.isPartition.2 hs hus hB hu]
  · intro h
    obtain ⟨B, ⟨hB, hu⟩, _⟩ := π.isPartition.2 u
    exact ⟨B, hB, hu, h B hB hu⟩

/-- The indistinction relation `π.inditRel` of a partition `π` is an equivalence relation on `U`. -/
theorem equivalence_inditRel (π : Partitions U) : Equivalence (inditRel π) where
  refl u := by
    rw [inditRel_iff_mkClasses]
  symm h := by
    rw [inditRel_iff_mkClasses] at h ⊢
    exact (Setoid.mkClasses π.toSet π.isPartition.2).symm' h
  trans h₁ h₂ := by
    rw [inditRel_iff_mkClasses] at h₁ h₂ ⊢
    exact (Setoid.mkClasses π.toSet π.isPartition.2).trans' h₁ h₂

/-- The `Setoid U` structure given by the indistinction relation of a partition `π`. -/
@[instance_reducible]
def inditSetoid (π : Partitions U) : Setoid U :=
  ⟨inditRel π, equivalence_inditRel π⟩

/-- The indistinction setoid `π.inditSetoid` agrees with `Setoid.mkClasses` on `π.toSet`. -/
theorem inditSetoid_eq_mkClasses (π : Partitions U) :
    inditSetoid π = Setoid.mkClasses π.toSet π.isPartition.2 := by
  ext u v
  exact inditRel_iff_mkClasses π

private theorem orderIso_symm_eq_inditSetoid (π : Partitions U) :
    (Setoid.Partition.orderIso U).symm π = inditSetoid π :=
  (inditSetoid_eq_mkClasses π).symm

private theorem orderIso_inditSetoid (π : Partitions U) :
    Setoid.Partition.orderIso U (inditSetoid π) = π := by
  rw [← orderIso_symm_eq_inditSetoid, OrderIso.apply_symm_apply]

private theorem inditSetoid_orderIso (r : Setoid U) :
    inditSetoid (Setoid.Partition.orderIso U r) = r := by
  rw [← orderIso_symm_eq_inditSetoid, OrderIso.symm_apply_apply]

/-- The indit set of a partition `π`: the set of ordered pairs `(u, v) : U × U` lying in a common
block of `π`. -/
def indit (π : Partitions U) : Set (U × U) :=
  {p | inditRel π p.1 p.2}

/-- Definitional unfolding of `Papers.arxiv_1906_04539.indit`. -/
theorem indit_def (π : Partitions U) : indit π = {p | inditRel π p.1 p.2} :=
  rfl

/-- An ordered pair `(u, v)` belongs to `π.indit` if and only if some block of `π` contains both
`u` and `v`. -/
theorem mem_indit_iff (π : Partitions U) {u v : U} :
    (u, v) ∈ indit π ↔ ∃ B ∈ π.toSet, u ∈ B ∧ v ∈ B :=
  Iff.rfl

/-- Reflexivity of the indit set: every diagonal pair `(u, u)` belongs to `π.indit`. -/
@[simp]
theorem refl_mem_indit (π : Partitions U) (u : U) : (u, u) ∈ indit π :=
  (equivalence_inditRel π).refl u

/-- Symmetry of the indit set: if `(u, v) ∈ π.indit`, then `(v, u) ∈ π.indit`. -/
theorem mem_indit_symm {π : Partitions U} {u v : U} (h : (u, v) ∈ indit π) :
    (v, u) ∈ indit π :=
  (equivalence_inditRel π).symm h

/-- Transitivity of the indit set: if `(u, v) ∈ π.indit` and `(v, w) ∈ π.indit`, then
`(u, w) ∈ π.indit`. -/
theorem mem_indit_trans {π : Partitions U} {u v w : U}
    (huv : (u, v) ∈ indit π) (hvw : (v, w) ∈ indit π) : (u, w) ∈ indit π :=
  (equivalence_inditRel π).trans huv hvw

/-- Two partitions have the same indit set if and only if they are equal. -/
theorem indit_inj {π σ : Partitions U} : indit π = indit σ ↔ π = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← orderIso_inditSetoid π, ← orderIso_inditSetoid σ]
  congr 1
  ext u v
  exact Set.ext_iff.mp h (u, v)

/-- Two vertices lie in the indit set of `G.toPartition` if and only if they are reachable from
each other in `G`. -/
@[simp]
theorem mem_indit_toPartition_iff (G : SimpleGraph U) {u v : U} :
    (u, v) ∈ indit (toPartition G) ↔ G.Reachable u v := by
  change inditSetoid (toPartition G) u v ↔ G.reachableSetoid u v
  rw [toPartition_def, inditSetoid_orderIso]

/-- The dit set (distinction or apartness relation) of a partition `π`, defined as the complement
of `π.indit` in `U × U`. -/
def dit (π : Partitions U) : Set (U × U) :=
  (indit π)ᶜ

/-- Definitional unfolding of `Papers.arxiv_1906_04539.dit`. -/
theorem dit_def (π : Partitions U) : dit π = (indit π)ᶜ :=
  rfl

/-- A pair belongs to `π.dit` if and only if it does not belong to `π.indit`. -/
theorem mem_dit_iff (π : Partitions U) {u v : U} :
    (u, v) ∈ dit π ↔ (u, v) ∉ (indit π) :=
  Iff.rfl

/-- An ordered pair `(u, v)` is a distinction of `π` if and only if no block of `π` contains both
`u` and `v`. -/
theorem mem_dit_iff_forall (π : Partitions U) {u v : U} :
    (u, v) ∈ dit π ↔ ∀ B ∈ π.toSet, u ∈ B → v ∉ B := by
  change ¬ (∃ B ∈ π.toSet, u ∈ B ∧ v ∈ B) ↔ _
  push Not
  rfl

/-- Irreflexivity of the dit set: no diagonal pair `(u, u)` belongs to `π.dit`. -/
theorem not_refl_mem_dit (π : Partitions U) (u : U) : (u, u) ∉ (dit π) := by
  intro h
  exact h (refl_mem_indit π u)

/-- Symmetry of the dit set: if `(u, v) ∈ π.dit`, then `(v, u) ∈ π.dit`. -/
theorem mem_dit_symm {π : Partitions U} {u v : U} (h : (u, v) ∈ dit π) :
    (v, u) ∈ dit π :=
  fun hvu ↦ h (mem_indit_symm hvu)

/-- Two partitions have the same dit set if and only if they are equal. -/
theorem dit_inj {π σ : Partitions U} : dit π = dit σ ↔ π = σ := by
  rw [dit_def, dit_def, compl_inj_iff, indit_inj]

/-- The indit set and dit set of a partition cover `U × U`. -/
theorem indit_union_dit (π : Partitions U) : indit π ∪ dit π = Set.univ :=
  Set.union_compl_self (indit π)

/-- The indit set and dit set of a partition are disjoint. -/
theorem disjoint_indit_dit (π : Partitions U) : Disjoint (indit π) (dit π) :=
  disjoint_compl_right

/-- The unique block of a partition `π` containing `u`, realized as the set of elements `v`
indistinguished from `u` by `π`. -/
noncomputable def blockOf (π : Partitions U) (u : U) : Set U :=
  {v | (u, v) ∈ indit π}

/-- An element `v` belongs to `π.blockOf u` if and only if `(u, v) ∈ π.indit`. -/
@[simp]
theorem mem_blockOf_iff (π : Partitions U) {u v : U} :
    v ∈ blockOf π u ↔ (u, v) ∈ indit π :=
  Iff.rfl

/-- Every element `u` belongs to its own block `π.blockOf u`. -/
theorem mem_blockOf_self (π : Partitions U) (u : U) : u ∈ blockOf π u :=
  refl_mem_indit π u

/-- If `B` is a block of `π` containing `u`, then `π.blockOf u = B`. -/
theorem blockOf_eq_of_mem {π : Partitions U} {B : Set U} {u : U}
    (hB : B ∈ π.toSet) (hu : u ∈ B) : blockOf π u = B := by
  ext v
  change (∃ B' ∈ π.toSet, u ∈ B' ∧ v ∈ B') ↔ v ∈ B
  constructor
  · rintro ⟨B', hB', hu', hv'⟩
    rwa [Setoid.eq_of_mem_eqv_class π.isPartition.2 hB' hu' hB hu] at hv'
  · exact fun hv ↦ ⟨B, hB, hu, hv⟩

/-- For every `u : U`, `π.blockOf u` is a block of `π`. -/
@[simp]
theorem blockOf_mem_toSet (π : Partitions U) (u : U) : blockOf π u ∈ π.toSet := by
  obtain ⟨B, ⟨hB, hu⟩, _⟩ := π.isPartition.2 u
  rwa [blockOf_eq_of_mem hB hu]

/-- A subset `B` belongs to `π.toSet` if and only if `B = π.blockOf u` for some `u : U`. -/
theorem mem_toSet_iff_exists_blockOf (π : Partitions U) {B : Set U} :
    B ∈ π.toSet ↔ ∃ u : U, blockOf π u = B := by
  constructor
  · intro hB
    obtain ⟨u, hu⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    exact ⟨u, blockOf_eq_of_mem hB hu⟩
  · rintro ⟨u, rfl⟩
    exact blockOf_mem_toSet π u

/-- The refinement partial order on partitions (`σ ≼ π` in Ellerman's notation): `σ.Refines π`
holds when every block of `π` is contained in some block of `σ`. -/
def Refines (σ π : Partitions U) : Prop :=
  ∀ B ∈ π.toSet, ∃ C ∈ σ.toSet, B ⊆ C

/-- Definitional unfolding of `Papers.arxiv_1906_04539.Refines`. -/
theorem refines_def (σ π : Partitions U) :
    Refines σ π ↔ ∀ B ∈ π.toSet, ∃ C ∈ σ.toSet, B ⊆ C :=
  Iff.rfl

/-- `σ.Refines π` holds if and only if every indit of `π` is also an indit of `σ`. -/
theorem refines_iff_indit_le {σ π : Partitions U} :
    Refines σ π ↔ ∀ {u v : U}, (u, v) ∈ indit π → (u, v) ∈ indit σ := by
  constructor
  · intro h u v huv
    obtain ⟨B, hB, hu, hv⟩ := huv
    obtain ⟨C, hC, hBC⟩ := h B hB
    exact ⟨C, hC, hBC hu, hBC hv⟩
  · intro h B hB
    obtain ⟨u, hu⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    refine ⟨blockOf σ u, blockOf_mem_toSet σ u, fun v hv ↦ ?_⟩
    exact h ⟨B, hB, hu, hv⟩

/-- `σ.Refines π` holds if and only if the dit set of `σ` is contained in the dit set of `π`. -/
theorem refines_iff_dit_subset {σ π : Partitions U} :
    Refines σ π ↔ dit σ ⊆ dit π := by
  rw [dit_def, dit_def, Set.compl_subset_compl, refines_iff_indit_le]
  exact ⟨fun h ⟨u, v⟩ huv ↦ h huv, fun h {u v} huv ↦ h huv⟩

/-- `σ.Refines π` agrees with the dual of Mathlib's unrefinement partial order on `Partitions U`. -/
theorem refines_iff_le_dual {σ π : Partitions U} :
    Refines σ π ↔ OrderDual.toDual σ ≤ OrderDual.toDual π := by
  rw [OrderDual.toDual_le_toDual, refines_iff_indit_le]
  change (∀ {u v : U}, inditRel π u v → inditRel σ u v) ↔
    Setoid.mkClasses π.toSet π.isPartition.2 ≤ Setoid.mkClasses σ.toSet σ.isPartition.2
  simp only [Setoid.le_def, inditRel_iff_mkClasses]

private theorem le_iff_refines {π σ : Partitions U} : π ≤ σ ↔ Refines σ π :=
  (refines_iff_le_dual.trans OrderDual.toDual_le_toDual).symm

/-- Reflexivity of the refinement order on partitions. -/
theorem refines_refl (π : Partitions U) : Refines π π :=
  refines_iff_le_dual.mpr le_rfl

/-- Transitivity of the refinement order on partitions. -/
theorem refines_trans {π σ τ : Partitions U} (h₁ : Refines π σ) (h₂ : Refines σ τ) :
    Refines π τ :=
  refines_iff_le_dual.mpr ((refines_iff_le_dual.mp h₁).trans (refines_iff_le_dual.mp h₂))

/-- Antisymmetry of the refinement order on partitions. -/
theorem refines_antisymm {π σ : Partitions U} (h₁ : Refines π σ) (h₂ : Refines σ π) :
    π = σ :=
  OrderDual.toDual.injective <|
    le_antisymm (refines_iff_le_dual.mp h₁) (refines_iff_le_dual.mp h₂)

/-- The discrete partition on `U` whose blocks are singletons, sitting at the top of the refinement
partial order (`⊥` in Mathlib's unrefinement order). -/
def discrete (U : Type*) : Partitions U := ⊥

/-- Definitional unfolding of `Papers.arxiv_1906_04539.discrete`. -/
theorem discrete_def (U : Type*) : discrete U = (⊥ : Partitions U) :=
  rfl

private theorem discrete_eq_orderIso_bot (U : Type*) :
    discrete U = Setoid.Partition.orderIso U ⊥ :=
  (OrderIso.map_bot (Setoid.Partition.orderIso U)).symm

/-- The blocks of `discrete U` are precisely the singleton subsets `{u}` for `u : U`. -/
@[simp]
theorem toSet_discrete {U : Type*} :
    (discrete U).toSet = Set.range (fun u : U ↦ ({u} : Set U)) := by
  rw [discrete_eq_orderIso_bot]
  ext B
  change (∃ u : U, B = { x | x = u }) ↔ ∃ u : U, {u} = B
  refine exists_congr fun u ↦ ?_
  rw [eq_comm]
  rfl

/-- A pair `(u, v)` is an indit of `discrete U` if and only if `u = v`. -/
@[simp]
theorem mem_indit_discrete_iff {u v : U} :
    (u, v) ∈ indit (discrete U) ↔ u = v := by
  change inditSetoid (discrete U) u v ↔ u = v
  rw [discrete_eq_orderIso_bot, inditSetoid_orderIso]
  rfl

/-- A pair `(u, v)` is a dit of `discrete U` if and only if `u ≠ v`. -/
@[simp]
theorem mem_dit_discrete_iff {u v : U} :
    (u, v) ∈ dit (discrete U) ↔ u ≠ v := by
  change (u, v) ∉ (indit (discrete U)) ↔ u ≠ v
  rw [mem_indit_discrete_iff]

/-- Every partition is refined by `discrete U` (`π ≼ 1` in the refinement order). -/
@[simp]
theorem refines_discrete (π : Partitions U) : Refines π (discrete U) := by
  rw [← le_iff_refines, discrete_def]
  exact bot_le

/-- `discrete U` is refined by `π` (`1 ≼ π`) if and only if `π = discrete U`. -/
@[simp]
theorem discrete_refines_iff {π : Partitions U} :
    Refines (discrete U) π ↔ π = discrete U := by
  rw [← le_iff_refines, discrete_def, le_bot_iff]

/-- The indiscrete partition on `U` placing all elements in a single equivalence class, sitting at
the bottom of the refinement partial order (`⊤` in Mathlib's unrefinement order). -/
def indiscrete (U : Type*) : Partitions U := ⊤

/-- Definitional unfolding of `Papers.arxiv_1906_04539.indiscrete`. -/
theorem indiscrete_def (U : Type*) : indiscrete U = (⊤ : Partitions U) :=
  rfl

private theorem indiscrete_eq_orderIso_top (U : Type*) :
    indiscrete U = Setoid.Partition.orderIso U ⊤ :=
  (OrderIso.map_top (Setoid.Partition.orderIso U)).symm

/-- On a nonempty universe `U`, `indiscrete U` has `Set.univ` as its sole block. -/
@[simp]
theorem toSet_indiscrete [Nonempty U] :
    (indiscrete U).toSet = {Set.univ} := by
  rw [indiscrete_eq_orderIso_top]
  ext B
  change (∃ u : U, B = { _x | True }) ↔ B = Set.univ
  simp only [Set.ofPred_true, exists_const]

/-- Every ordered pair `(u, v)` belongs to the indit set of `indiscrete U`. -/
@[simp]
theorem mem_indit_indiscrete (u v : U) : (u, v) ∈ indit (indiscrete U) := by
  change inditSetoid (indiscrete U) u v
  rw [indiscrete_eq_orderIso_top, inditSetoid_orderIso]
  trivial

/-- The dit set of `indiscrete U` contains no pairs. -/
@[simp]
theorem not_mem_dit_indiscrete (u v : U) : (u, v) ∉ (dit (indiscrete U)) := by
  intro h
  exact h (mem_indit_indiscrete u v)

/-- `indiscrete U` sits below every partition in the refinement order (`0 ≼ π`). -/
@[simp]
theorem indiscrete_refines (π : Partitions U) : Refines (indiscrete U) π := by
  rw [← le_iff_refines, indiscrete_def]
  exact le_top

/-- A partition `π` lies below `indiscrete U` in the refinement order (`π ≼ 0`) if and only if
`π = indiscrete U`. -/
@[simp]
theorem refines_indiscrete_iff {π : Partitions U} :
    Refines π (indiscrete U) ↔ π = indiscrete U := by
  rw [refines_iff_le_dual, OrderDual.toDual_le_toDual, indiscrete_def, top_le_iff]

/-- On a nontrivial universe `U`, the discrete and indiscrete partitions are distinct. -/
theorem discrete_ne_indiscrete [Nontrivial U] : discrete U ≠ indiscrete U := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne U
  intro h
  have hind : (u, v) ∈ indit (discrete U) := h ▸ mem_indit_indiscrete u v
  exact huv (mem_indit_discrete_iff.mp hind)

end Section1

section Section2

variable {U : Type*}

/-- The family of non-empty pairwise intersections `B ∩ C` of blocks `B` of `π` and `C` of `σ`. -/
def blocksJoinSet (π σ : Partitions U) : Set (Set U) :=
  { S | ∃ B ∈ π.toSet, ∃ C ∈ σ.toSet, S = B ∩ C ∧ S.Nonempty }

/-- The non-empty intersections `blocksJoinSet π σ` form a partition of `U`. -/
theorem isPartition_blocksJoinSet (π σ : Partitions U) :
    Setoid.IsPartition (blocksJoinSet π σ) := by
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro ⟨_, _, _, _, _, hne⟩
    exact Set.not_nonempty_empty hne
  · refine ⟨blockOf π u ∩ blockOf σ u,
      ⟨⟨blockOf π u, blockOf_mem_toSet π u, blockOf σ u, blockOf_mem_toSet σ u, rfl,
        ⟨u, mem_blockOf_self π u, mem_blockOf_self σ u⟩⟩,
        mem_blockOf_self π u, mem_blockOf_self σ u⟩, ?_⟩
    rintro S ⟨⟨B, hB, C, hC, rfl, _⟩, huB, huC⟩
    rw [blockOf_eq_of_mem hB huB, blockOf_eq_of_mem hC huC]

/-- The set-of-blocks join `π ∨ σ` of two partitions `π` and `σ` (least upper bound in the
refinement order), whose blocks are the non-empty intersections of blocks of `π` and `σ`. -/
def blocksJoin (π σ : Partitions U) : Partitions U :=
  ⟨blocksJoinSet π σ, isPartition_blocksJoinSet π σ⟩

/-- Definitional unfolding of `Papers.arxiv_1906_04539.blocksJoin`. -/
theorem blocksJoin_def (π σ : Partitions U) :
    blocksJoin π σ = ⟨blocksJoinSet π σ, isPartition_blocksJoinSet π σ⟩ :=
  rfl

/-- A set `S` is a block of `blocksJoin π σ` if and only if `S` is a non-empty intersection `B ∩ C`
of blocks `B ∈ π.toSet` and `C ∈ σ.toSet`. -/
@[simp]
theorem mem_toSet_blocksJoin_iff (π σ : Partitions U) {S : Set U} :
    S ∈ (blocksJoin π σ).toSet ↔
      ∃ B ∈ π.toSet, ∃ C ∈ σ.toSet, S = B ∩ C ∧ S.Nonempty :=
  Iff.rfl

/-- A pair `(u, v)` is an indit of `blocksJoin π σ` if and only if it is an indit of both `π` and
`σ`. -/
@[simp]
theorem mem_indit_blocksJoin_iff (π σ : Partitions U) {u v : U} :
    (u, v) ∈ indit (blocksJoin π σ) ↔ (u, v) ∈ indit π ∧ (u, v) ∈ indit σ := by
  constructor
  · rintro ⟨S, ⟨B, hB, C, hC, rfl, _⟩, ⟨huB, huC⟩, ⟨hvB, hvC⟩⟩
    exact ⟨⟨B, hB, huB, hvB⟩, ⟨C, hC, huC, hvC⟩⟩
  · rintro ⟨⟨B, hB, huB, hvB⟩, ⟨C, hC, huC, hvC⟩⟩
    exact ⟨B ∩ C, ⟨B, hB, C, hC, rfl, ⟨u, huB, huC⟩⟩, ⟨huB, huC⟩, ⟨hvB, hvC⟩⟩

/-- A pair `(u, v)` is a dit of `blocksJoin π σ` if and only if it is a dit of `π` or of `σ`. -/
@[simp]
theorem mem_dit_blocksJoin_iff (π σ : Partitions U) {u v : U} :
    (u, v) ∈ dit (blocksJoin π σ) ↔ (u, v) ∈ dit π ∨ (u, v) ∈ dit σ := by
  change (u, v) ∉ (indit (blocksJoin π σ)) ↔ (u, v) ∉ (indit π) ∨ (u, v) ∉ (indit σ)
  rw [mem_indit_blocksJoin_iff, not_and_or]

/-- The dit set of `blocksJoin π σ` is the union of the dit sets of `π` and `σ`. -/
theorem dit_blocksJoin_eq_union (π σ : Partitions U) :
    dit (blocksJoin π σ) = dit π ∪ dit σ := by
  ext ⟨u, v⟩
  exact mem_dit_blocksJoin_iff π σ

/-- The indit set of `blocksJoin π σ` is the intersection of the indit sets of `π` and `σ`. -/
theorem indit_blocksJoin_eq_inter (π σ : Partitions U) :
    indit (blocksJoin π σ) = indit π ∩ indit σ := by
  ext ⟨u, v⟩
  exact mem_indit_blocksJoin_iff π σ

/-- The left factor `π` lies below `blocksJoin π σ` in the refinement order. -/
theorem refines_blocksJoin_left (π σ : Partitions U) : Refines π (blocksJoin π σ) :=
  refines_iff_indit_le.mpr fun h ↦ (mem_indit_blocksJoin_iff π σ |>.mp h).1

/-- The right factor `σ` lies below `blocksJoin π σ` in the refinement order. -/
theorem refines_blocksJoin_right (π σ : Partitions U) : Refines σ (blocksJoin π σ) :=
  refines_iff_indit_le.mpr fun h ↦ (mem_indit_blocksJoin_iff π σ |>.mp h).2

/-- Least-upper-bound property of `blocksJoin` in the refinement order: if both `π` and `σ` lie
below `τ`, then `blocksJoin π σ` lies below `τ`. -/
theorem blocksJoin_refines {π σ τ : Partitions U}
    (hπ : Refines π τ) (hσ : Refines σ τ) : Refines (blocksJoin π σ) τ :=
  refines_iff_indit_le.mpr fun h ↦
    (mem_indit_blocksJoin_iff π σ).mpr
      ⟨refines_iff_indit_le.mp hπ h, refines_iff_indit_le.mp hσ h⟩

/-- In Mathlib's unrefinement lattice on `Partitions U`, `blocksJoin π σ` is the infimum `π ⊓ σ`. -/
theorem blocksJoin_eq_inf (π σ : Partitions U) : blocksJoin π σ = π ⊓ σ := by
  apply le_antisymm
  · exact le_inf (le_iff_refines.mpr (refines_blocksJoin_left π σ))
      (le_iff_refines.mpr (refines_blocksJoin_right π σ))
  · exact le_iff_refines.mpr <|
      blocksJoin_refines (le_iff_refines.mp inf_le_left) (le_iff_refines.mp inf_le_right)

/-- In the dual lattice `(Partitions U)ᵒᵈ` (the refinement order), `blocksJoin` is the supremum. -/
theorem toDual_blocksJoin (π σ : Partitions U) :
    OrderDual.toDual (blocksJoin π σ) = OrderDual.toDual π ⊔ OrderDual.toDual σ := by
  rw [blocksJoin_eq_inf]
  rfl

/-- The graph `G(π ∨ σ)` of the partition join on `U`: two distinct vertices are adjacent when they
belong to both `π.indit` and `σ.indit` (corresponding to truth value `F` under disjunction on dits).
-/
def joinGraph (π σ : Partitions U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (u, v) ∈ indit π ∩ indit σ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, mem_indit_symm h.2.1, mem_indit_symm h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `Papers.arxiv_1906_04539.joinGraph`. -/
@[simp]
theorem joinGraph_adj_iff (π σ : Partitions U) {u v : U} :
    (joinGraph π σ).Adj u v ↔ u ≠ v ∧ (u, v) ∈ indit π ∩ indit σ :=
  Iff.rfl

/-- The connected components of `joinGraph π σ` reproduce the set-of-blocks join `blocksJoin π σ`.
-/
theorem graphJoin_eq_blocksJoin (π σ : Partitions U) :
    toPartition (joinGraph π σ) = blocksJoin π σ := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_toPartition_iff, mem_indit_blocksJoin_iff]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨refl_mem_indit π _, refl_mem_indit σ _⟩
    | cons hadj _ ih =>
      exact ⟨mem_indit_trans hadj.2.1 ih.1, mem_indit_trans hadj.2.2 ih.2⟩
  · rintro ⟨hπ, hσ⟩
    obtain rfl | huv := eq_or_ne u v
    · exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨huv, hπ, hσ⟩

end Section2

section Section3

variable {U : Type*}

/-- Ore's overlap relation `B ≬ C` on the combined collection of blocks `↥(π.toSet ∪ σ.toSet)`:
two blocks overlap when their intersection is non-empty. -/
def overlapRel (π σ : Partitions U) (B C : ↥(π.toSet ∪ σ.toSet)) : Prop :=
  (B.1 ∩ C.1).Nonempty

/-- Definitional unfolding of `Papers.arxiv_1906_04539.overlapRel`. -/
theorem overlapRel_def (π σ : Partitions U) (B C : ↥(π.toSet ∪ σ.toSet)) :
    overlapRel π σ B C ↔ (B.1 ∩ C.1).Nonempty :=
  Iff.rfl

/-- The reflexive-symmetric-transitive closure of `overlapRel π σ` on combined blocks
`↥(π.toSet ∪ σ.toSet)`. -/
def overlapClosure (π σ : Partitions U) :
    ↥(π.toSet ∪ σ.toSet) → ↥(π.toSet ∪ σ.toSet) → Prop :=
  Relation.EqvGen (overlapRel π σ)

/-- Definitional unfolding of `Papers.arxiv_1906_04539.overlapClosure`. -/
theorem overlapClosure_def (π σ : Partitions U) :
    overlapClosure π σ = Relation.EqvGen (overlapRel π σ) :=
  rfl

/-- The family of unions of equivalence classes of combined blocks under `overlapClosure π σ`. -/
def blocksMeetSet (π σ : Partitions U) : Set (Set U) :=
  { S | ∃ B : ↥(π.toSet ∪ σ.toSet),
    S = ⋃ (C : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ B C), C.1 }

private theorem nonempty_of_mem_union_blocks {π σ : Partitions U}
    (B : ↥(π.toSet ∪ σ.toSet)) : B.1.Nonempty := by
  rcases B.2 with hB | hB
  · exact Setoid.nonempty_of_mem_partition π.isPartition hB
  · exact Setoid.nonempty_of_mem_partition σ.isPartition hB

private theorem iUnion_overlapClosure_eq_of_overlapClosure {π σ : Partitions U}
    {B₁ B₂ : ↥(π.toSet ∪ σ.toSet)} (h : overlapClosure π σ B₁ B₂) :
    (⋃ (C : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ B₁ C), C.1) =
      ⋃ (C : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ B₂ C), C.1 := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨C, hC, hx⟩ ↦ ⟨C, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hC, hx⟩,
    fun ⟨C, hC, hx⟩ ↦ ⟨C, Relation.EqvGen.trans _ _ _ h hC, hx⟩⟩

/-- The overlap-closure block unions `blocksMeetSet π σ` form a partition of `U`. -/
theorem isPartition_blocksMeetSet (π σ : Partitions U) :
    Setoid.IsPartition (blocksMeetSet π σ) := by
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨x, hx⟩ := nonempty_of_mem_union_blocks B
    have hx_mem : x ∈ (∅ : Set U) := by
      rw [hB]
      exact Set.mem_iUnion₂.mpr ⟨B, Relation.EqvGen.refl B, hx⟩
    exact Set.notMem_empty x hx_mem
  · let B₀ : ↥(π.toSet ∪ σ.toSet) := ⟨blockOf π u, Or.inl (blockOf_mem_toSet π u)⟩
    let S₀ : Set U := ⋃ (C : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ B₀ C), C.1
    have hu₀ : u ∈ S₀ := Set.mem_iUnion₂.mpr ⟨B₀, Relation.EqvGen.refl B₀, mem_blockOf_self π u⟩
    refine ⟨S₀, ⟨⟨B₀, rfl⟩, hu₀⟩, ?_⟩
    rintro S ⟨⟨B, rfl⟩, huS⟩
    simp only [Set.mem_iUnion, exists_prop] at huS
    obtain ⟨C, hBC, huC⟩ := huS
    have hC₀ : overlapClosure π σ C B₀ :=
      Relation.EqvGen.rel _ _ ⟨u, huC, mem_blockOf_self π u⟩
    exact iUnion_overlapClosure_eq_of_overlapClosure (Relation.EqvGen.trans _ _ _ hBC hC₀)

/-- The set-of-blocks meet `π ∧ σ` of two partitions `π` and `σ` (greatest lower bound in the
refinement order), whose blocks are the unions of `overlapClosure`-equivalence classes of combined
blocks. -/
def blocksMeet (π σ : Partitions U) : Partitions U :=
  ⟨blocksMeetSet π σ, isPartition_blocksMeetSet π σ⟩

/-- Definitional unfolding of `Papers.arxiv_1906_04539.blocksMeet`. -/
theorem blocksMeet_def (π σ : Partitions U) :
    blocksMeet π σ = ⟨blocksMeetSet π σ, isPartition_blocksMeetSet π σ⟩ :=
  rfl

/-- A set `S` is a block of `blocksMeet π σ` if and only if `S` is the union of an
`overlapClosure π σ` equivalence class of combined blocks. -/
@[simp]
theorem mem_toSet_blocksMeet_iff (π σ : Partitions U) {S : Set U} :
    S ∈ (blocksMeet π σ).toSet ↔
      ∃ B : ↥(π.toSet ∪ σ.toSet),
        S = ⋃ (C : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ B C), C.1 :=
  Iff.rfl

/-- The graph `G(π ∧ σ)` of the partition meet on `U`: two distinct vertices are adjacent when they
belong to `π.indit`, `σ.indit`, or both (corresponding to truth value `F` under conjunction on
dits). -/
def meetGraph (π σ : Partitions U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ ((u, v) ∈ indit π ∨ (u, v) ∈ indit σ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp mem_indit_symm mem_indit_symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `Papers.arxiv_1906_04539.meetGraph`. -/
@[simp]
theorem meetGraph_adj_iff (π σ : Partitions U) {u v : U} :
    (meetGraph π σ).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ indit π ∨ (u, v) ∈ indit σ) :=
  Iff.rfl

private theorem reachable_meetGraph_iff_eqvGen (π σ : Partitions U) {u v : U} :
    (meetGraph π σ).Reachable u v ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ indit π ∨ (a, b) ∈ indit σ) u v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | cons hadj _ ih =>
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hadj.2) ih
  · intro h
    induction h with
    | rel x y hxy =>
      obtain rfl | hne := eq_or_ne x y
      · exact SimpleGraph.Reachable.refl x
      · exact SimpleGraph.Adj.reachable ⟨hne, hxy⟩
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem reachable_meetGraph_of_mem_union_block {π σ : Partitions U}
    (D : ↥(π.toSet ∪ σ.toSet)) {u v : U} (hu : u ∈ D.1) (hv : v ∈ D.1) :
    (meetGraph π σ).Reachable u v := by
  rw [reachable_meetGraph_iff_eqvGen]
  apply Relation.EqvGen.rel
  rcases D.2 with hD | hD
  · exact Or.inl ⟨D.1, hD, hu, hv⟩
  · exact Or.inr ⟨D.1, hD, hu, hv⟩

private theorem reachable_meetGraph_of_overlapClosure {π σ : Partitions U}
    {B C : ↥(π.toSet ∪ σ.toSet)} (h : overlapClosure π σ B C) :
    ∀ u ∈ B.1, ∀ v ∈ C.1, (meetGraph π σ).Reachable u v := by
  induction h with
  | rel X Y hXY =>
    obtain ⟨w, hwX, hwY⟩ := hXY
    exact fun u hu v hv ↦
      (reachable_meetGraph_of_mem_union_block X hu hwX).trans
        (reachable_meetGraph_of_mem_union_block Y hwY hv)
  | refl X => exact fun u hu v hv ↦ reachable_meetGraph_of_mem_union_block X hu hv
  | symm _ _ _ ih => exact fun u hu v hv ↦ (ih v hv u hu).symm
  | trans _ Y _ _ _ ih₁ ih₂ =>
    obtain ⟨w, hw⟩ := nonempty_of_mem_union_blocks Y
    exact fun u hu v hv ↦ (ih₁ u hu w hw).trans (ih₂ w hw v hv)

private theorem overlapClosure_blockOf_of_reachable_meetGraph {π σ : Partitions U} {u v : U}
    (h : (meetGraph π σ).Reachable u v) :
    overlapClosure π σ ⟨blockOf π u, Or.inl (blockOf_mem_toSet π u)⟩
      ⟨blockOf π v, Or.inl (blockOf_mem_toSet π v)⟩ := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Relation.EqvGen.refl _
  | @cons x y z hadj _ ih =>
    refine Relation.EqvGen.trans _ _ _ ?_ ih
    rcases hadj.2 with ⟨P, hP, hxP, hyP⟩ | ⟨Q, hQ, hxQ, hyQ⟩
    · have h₁ : overlapClosure π σ ⟨blockOf π x, Or.inl (blockOf_mem_toSet π x)⟩ ⟨P, Or.inl hP⟩ :=
        Relation.EqvGen.rel _ _ ⟨x, mem_blockOf_self π x, hxP⟩
      have h₂ : overlapClosure π σ ⟨P, Or.inl hP⟩ ⟨blockOf π y, Or.inl (blockOf_mem_toSet π y)⟩ :=
        Relation.EqvGen.rel _ _ ⟨y, hyP, mem_blockOf_self π y⟩
      exact Relation.EqvGen.trans _ _ _ h₁ h₂
    · have h₁ : overlapClosure π σ ⟨blockOf π x, Or.inl (blockOf_mem_toSet π x)⟩ ⟨Q, Or.inr hQ⟩ :=
        Relation.EqvGen.rel _ _ ⟨x, mem_blockOf_self π x, hxQ⟩
      have h₂ : overlapClosure π σ ⟨Q, Or.inr hQ⟩ ⟨blockOf π y, Or.inl (blockOf_mem_toSet π y)⟩ :=
        Relation.EqvGen.rel _ _ ⟨y, hyQ, mem_blockOf_self π y⟩
      exact Relation.EqvGen.trans _ _ _ h₁ h₂

private theorem overlapClosure_of_exists_reachable_meetGraph {π σ : Partitions U}
    {B C : ↥(π.toSet ∪ σ.toSet)} {u v : U}
    (hu : u ∈ B.1) (hv : v ∈ C.1) (h : (meetGraph π σ).Reachable u v) :
    overlapClosure π σ B C := by
  have hBu : overlapClosure π σ B ⟨blockOf π u, Or.inl (blockOf_mem_toSet π u)⟩ :=
    Relation.EqvGen.rel _ _ ⟨u, hu, mem_blockOf_self π u⟩
  have hvC : overlapClosure π σ ⟨blockOf π v, Or.inl (blockOf_mem_toSet π v)⟩ C :=
    Relation.EqvGen.rel _ _ ⟨v, mem_blockOf_self π v, hv⟩
  exact Relation.EqvGen.trans _ _ _ hBu
    (Relation.EqvGen.trans _ _ _ (overlapClosure_blockOf_of_reachable_meetGraph h) hvC)

/-- Two blocks `B ∈ π.toSet` and `C ∈ σ.toSet` are connected by a chain of overlapping blocks in
`overlapClosure π σ` if and only if every `u ∈ B` and `v ∈ C` lie in the same connected component
of `meetGraph π σ`. -/
theorem overlapClosure_iff_reachable_meetGraph {π σ : Partitions U} {B C : Set U}
    (hB : B ∈ π.toSet) (hC : C ∈ σ.toSet) :
    overlapClosure π σ ⟨B, Or.inl hB⟩ ⟨C, Or.inr hC⟩ ↔
      ∀ u ∈ B, ∀ v ∈ C, (meetGraph π σ).Reachable u v := by
  refine ⟨reachable_meetGraph_of_overlapClosure, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
  obtain ⟨v, hv⟩ := Setoid.nonempty_of_mem_partition σ.isPartition hC
  exact overlapClosure_of_exists_reachable_meetGraph hu hv (h u hu v hv)

/-- Existential variant of `overlapClosure_iff_reachable_meetGraph`: two blocks `B ∈ π.toSet` and
`C ∈ σ.toSet` lie in the same `overlapClosure π σ` class if and only if some `u ∈ B` and `v ∈ C`
are mutually reachable in `meetGraph π σ`. -/
theorem overlapClosure_iff_exists_reachable_meetGraph {π σ : Partitions U} {B C : Set U}
    (hB : B ∈ π.toSet) (hC : C ∈ σ.toSet) :
    overlapClosure π σ ⟨B, Or.inl hB⟩ ⟨C, Or.inr hC⟩ ↔
      ∃ u ∈ B, ∃ v ∈ C, (meetGraph π σ).Reachable u v := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu, v, hv, h⟩ ↦ overlapClosure_of_exists_reachable_meetGraph hu hv h⟩
  obtain ⟨u, hu⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
  obtain ⟨v, hv⟩ := Setoid.nonempty_of_mem_partition σ.isPartition hC
  exact ⟨u, hu, v, hv, reachable_meetGraph_of_overlapClosure h u hu v hv⟩

/-- A pair `(u, v)` belongs to `(blocksMeet π σ).indit` if and only if `u` and `v` are related by
the equivalence closure of `π.indit ∪ σ.indit`. -/
@[simp]
theorem mem_indit_blocksMeet_iff (π σ : Partitions U) {u v : U} :
    (u, v) ∈ indit (blocksMeet π σ) ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ indit π ∨ (a, b) ∈ indit σ) u v := by
  rw [← reachable_meetGraph_iff_eqvGen]
  constructor
  · rintro ⟨S, ⟨B, rfl⟩, huS, hvS⟩
    simp only [Set.mem_iUnion, exists_prop] at huS hvS
    obtain ⟨C₁, hBC₁, huC₁⟩ := huS
    obtain ⟨C₂, hBC₂, hvC₂⟩ := hvS
    have hC₁₂ : overlapClosure π σ C₁ C₂ :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hBC₁) hBC₂
    exact reachable_meetGraph_of_overlapClosure hC₁₂ u huC₁ v hvC₂
  · intro h
    let B₀ : ↥(π.toSet ∪ σ.toSet) := ⟨blockOf π u, Or.inl (blockOf_mem_toSet π u)⟩
    let B₁ : ↥(π.toSet ∪ σ.toSet) := ⟨blockOf π v, Or.inl (blockOf_mem_toSet π v)⟩
    have h₀₁ : overlapClosure π σ B₀ B₁ := overlapClosure_blockOf_of_reachable_meetGraph h
    refine ⟨⋃ (C : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ B₀ C), C.1, ⟨B₀, rfl⟩, ?_, ?_⟩
    · exact Set.mem_iUnion₂.mpr ⟨B₀, Relation.EqvGen.refl B₀, mem_blockOf_self π u⟩
    · exact Set.mem_iUnion₂.mpr ⟨B₁, h₀₁, mem_blockOf_self π v⟩

/-- `blocksMeet π σ` lies below `π` in the refinement order. -/
theorem blocksMeet_refines_left (π σ : Partitions U) : Refines (blocksMeet π σ) π :=
  refines_iff_indit_le.mpr fun h ↦
    (mem_indit_blocksMeet_iff π σ).mpr (Relation.EqvGen.rel _ _ (Or.inl h))

/-- `blocksMeet π σ` lies below `σ` in the refinement order. -/
theorem blocksMeet_refines_right (π σ : Partitions U) : Refines (blocksMeet π σ) σ :=
  refines_iff_indit_le.mpr fun h ↦
    (mem_indit_blocksMeet_iff π σ).mpr (Relation.EqvGen.rel _ _ (Or.inr h))

/-- Greatest-lower-bound property of `blocksMeet` in the refinement order: if `τ` lies below both
`π` and `σ`, then `τ` lies below `blocksMeet π σ`. -/
theorem refines_blocksMeet {π σ τ : Partitions U}
    (hπ : Refines τ π) (hσ : Refines τ σ) : Refines τ (blocksMeet π σ) := by
  rw [refines_iff_indit_le]
  intro u v h
  rw [mem_indit_blocksMeet_iff] at h
  induction h with
  | rel a b hab =>
    rcases hab with ha | hb
    · exact refines_iff_indit_le.mp hπ ha
    · exact refines_iff_indit_le.mp hσ hb
  | refl a => exact refl_mem_indit τ a
  | symm _ _ _ ih => exact mem_indit_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact mem_indit_trans ih₁ ih₂

/-- In Mathlib's unrefinement lattice on `Partitions U`, `blocksMeet π σ` is the supremum `π ⊔ σ`.
-/
theorem blocksMeet_eq_sup (π σ : Partitions U) : blocksMeet π σ = π ⊔ σ := by
  apply le_antisymm
  · exact le_iff_refines.mpr <|
      refines_blocksMeet (le_iff_refines.mp le_sup_left) (le_iff_refines.mp le_sup_right)
  · exact sup_le (le_iff_refines.mpr (blocksMeet_refines_left π σ))
      (le_iff_refines.mpr (blocksMeet_refines_right π σ))

/-- In the dual lattice `(Partitions U)ᵒᵈ` (the refinement order), `blocksMeet` is the infimum. -/
theorem toDual_blocksMeet (π σ : Partitions U) :
    OrderDual.toDual (blocksMeet π σ) = OrderDual.toDual π ⊓ OrderDual.toDual σ := by
  rw [blocksMeet_eq_sup]
  rfl

/-- The connected components of `meetGraph π σ` reproduce the set-of-blocks meet `blocksMeet π σ`.
-/
theorem graphMeet_eq_blocksMeet (π σ : Partitions U) :
    toPartition (meetGraph π σ) = blocksMeet π σ := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_toPartition_iff, mem_indit_blocksMeet_iff, reachable_meetGraph_iff_eqvGen]

end Section3

end Papers.arxiv_1906_04539
