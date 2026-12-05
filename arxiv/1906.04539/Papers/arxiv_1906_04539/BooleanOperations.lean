module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Ellerman, "A Graph-theoretic Method to Define any Boolean Operation on Partitions",
arXiv:1906.04539v1, https://arxiv.org/abs/1906.04539 (DOI: 10.26493/2590-9770.1259.9d5). Original
paper copyright (c) 2019 David Ellerman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Closure
public import Papers.arxiv_1906_04539.PartitionBasics

/-!
# General Graph-Theoretic and Closure-Theoretic Boolean Operations on Partitions

This module formalizes the Section 3 block-containment bridge together with Sections 5 and 6 of
David Ellerman, *A Graph-theoretic Method to Define any Boolean Operation on Partitions*
(`arXiv:1906.04539v1`), working over an arbitrary universe `U : Type*` without finiteness or
decidability assumptions.

## Main declarations

* `Papers.arxiv_1906_04539.exists_mem_blocksMeet_subset_iff_overlapClosure`: Section 3 bridge
  showing that blocks `B ∈ π.toSet` and `C ∈ σ.toSet` lie inside a common block of `blocksMeet π σ`
  if and only if they are connected by a chain of overlaps in `overlapClosure π σ`.
* `Papers.arxiv_1906_04539.truthValue`: the Boolean edge label (`true` on `dit π`, `false` on
  `indit π`) assigned by a partition `π` to an ordered pair `(u, v) : U × U`.
* `Papers.arxiv_1906_04539.boolOpGraph`, `Papers.arxiv_1906_04539.graphBoolOp`,
  `Papers.arxiv_1906_04539.boolOpGraph₂`, `Papers.arxiv_1906_04539.graphBoolOp₂`: the `n`-ary and
  binary graph-theoretic Boolean operations on partitions via connected components of links
  evaluating to `false`, specialized to `or` (recovering `blocksJoin`) and `and` (recovering
  `blocksMeet`).
* `Papers.arxiv_1906_04539.rstClosure`, `Papers.arxiv_1906_04539.rstClosureOp`,
  `Papers.arxiv_1906_04539.IsRstClosed`, `Papers.arxiv_1906_04539.rstInterior`,
  `Papers.arxiv_1906_04539.IsRstOpen`: the reflexive-symmetric-transitive (RST) closure and interior
  operators on `Set (U × U)`, identifying closed sets with indit sets and open sets with dit sets,
  alongside `Papers.arxiv_1906_04539.exists_isRstClosed_not_isRstClosed_union` witnessing that RST
  closure is not topological on `Fin 3`.
* `Papers.arxiv_1906_04539.dnfNegRel`, `Papers.arxiv_1906_04539.rstClosureSetoid`,
  `Papers.arxiv_1906_04539.closureBoolOp`, `Papers.arxiv_1906_04539.closureBoolOp₂`: the `n`-ary
  and binary closure-theoretic Boolean operations formed from the disjunctive normal form of the
  negated truth table.
* `Papers.arxiv_1906_04539.graphBoolOp_eq_closureBoolOp`,
  `Papers.arxiv_1906_04539.graphBoolOp₂_eq_closureBoolOp₂`: equivalence of the graph-theoretic and
  closure-theoretic methods for arbitrary `n`-ary and binary Boolean operations.
* `Papers.arxiv_1906_04539.symmDiff`, `Papers.arxiv_1906_04539.indit_symmDiff_eq_rstClosure`: the
  worked symmetric difference operation `π ⊕ σ` and its algebraic properties.

## Source correspondence

* Section 3 (`PortorozPaper.tex`, lines 227–230): block-containment criterion for the meet via
  overlap chains (`Papers.arxiv_1906_04539.exists_mem_blocksMeet_subset_iff_overlapClosure`).
* Section 5 (`PortorozPaper.tex`, lines 493–509): edge truth-value labelling
  (`Papers.arxiv_1906_04539.truthValue`), `n`-ary graph construction
  (`Papers.arxiv_1906_04539.boolOpGraph`), and `n`-ary partition operation
  (`Papers.arxiv_1906_04539.graphBoolOp`), together with binary specializations recovering
  Sections 2 and 3 (`graphBoolOp₂_or_eq_blocksJoin`, `graphBoolOp₂_and_eq_blocksMeet`).
* Section 6 (`PortorozPaper.tex`, lines 510–609): RST closure (`Papers.arxiv_1906_04539.rstClosure`,
  `Papers.arxiv_1906_04539.rstClosureOp`), non-topological union witness
  (`Papers.arxiv_1906_04539.exists_isRstClosed_not_isRstClosed_union`), RST interior and open sets
  (`Papers.arxiv_1906_04539.rstInterior`, `Papers.arxiv_1906_04539.IsRstOpen`), DNF relation for the
  negated truth table (`Papers.arxiv_1906_04539.dnfNegRel`), closure-theoretic Boolean operations
  (`Papers.arxiv_1906_04539.closureBoolOp`), the general equivalence theorem
  (`Papers.arxiv_1906_04539.graphBoolOp_eq_closureBoolOp`), and the worked symmetric difference
  example (`Papers.arxiv_1906_04539.symmDiff`, `Papers.arxiv_1906_04539.dnfNegRel_xor_eq`,
  `Papers.arxiv_1906_04539.indit_symmDiff_eq_rstClosure`).
-/

@[expose] public section

namespace Papers.arxiv_1906_04539

open Setoid (Partitions)

section Section3Bridge

variable {U : Type*}

/-- Two blocks `B ∈ π.toSet` and `C ∈ σ.toSet` are contained in a common block of `blocksMeet π σ`
if and only if they are connected by a chain of overlapping blocks under `overlapClosure π σ`. -/
theorem exists_mem_blocksMeet_subset_iff_overlapClosure {π σ : Partitions U}
    {B C : Set U} (hB : B ∈ π.toSet) (hC : C ∈ σ.toSet) :
    (∃ S ∈ (blocksMeet π σ).toSet, B ⊆ S ∧ C ⊆ S) ↔
      overlapClosure π σ ⟨B, Or.inl hB⟩ ⟨C, Or.inr hC⟩ := by
  constructor
  · rintro ⟨S, hS, hBS, hCS⟩
    refine (overlapClosure_iff_reachable_meetGraph hB hC).mpr fun u hu v hv ↦ ?_
    rw [← mem_indit_toPartition_iff, graphMeet_eq_blocksMeet]
    exact ⟨S, hS, hBS hu, hCS hv⟩
  · intro h
    refine ⟨⋃ (D : ↥(π.toSet ∪ σ.toSet)) (_ : overlapClosure π σ ⟨B, Or.inl hB⟩ D), D.1, ?_,
      ?_, ?_⟩
    · exact (mem_toSet_blocksMeet_iff π σ).mpr ⟨⟨B, Or.inl hB⟩, rfl⟩
    · intro x hx
      rw [overlapClosure_def]
      exact Set.mem_iUnion₂.mpr ⟨⟨B, Or.inl hB⟩, Relation.EqvGen.refl _, hx⟩
    · intro x hx
      exact Set.mem_iUnion₂.mpr ⟨⟨C, Or.inr hC⟩, h, hx⟩

end Section3Bridge

section Section5

variable {U : Type*}

/-- The Boolean truth value assigned by a partition `π` to an ordered pair `(u, v) : U × U`:
`true` when `(u, v) ∈ π.dit` and `false` when `(u, v) ∈ π.indit`. -/
noncomputable def truthValue (π : Partitions U) (u v : U) : Bool := by
  classical exact decide ((u, v) ∈ dit π)

/-- Definitional unfolding of `Papers.arxiv_1906_04539.truthValue`. -/
theorem truthValue_def (π : Partitions U) (u v : U) :
    truthValue π u v = by classical exact decide ((u, v) ∈ dit π) :=
  rfl

/-- `π.truthValue u v = true` if and only if `(u, v) ∈ π.dit`. -/
@[simp]
theorem truthValue_eq_true_iff (π : Partitions U) {u v : U} :
    truthValue π u v = true ↔ (u, v) ∈ dit π := by
  rw [truthValue_def]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `π.truthValue u v = false` if and only if `(u, v) ∈ π.indit`. -/
@[simp]
theorem truthValue_eq_false_iff (π : Partitions U) {u v : U} :
    truthValue π u v = false ↔ (u, v) ∈ indit π := by
  rw [truthValue_def]
  have hdec : @decide ((u, v) ∈ dit π) (Classical.propDecidable _) = false ↔ (u, v) ∉ (dit π) :=
    @decide_eq_false_iff_not _ (Classical.propDecidable _)
  rw [hdec, mem_dit_iff, not_not]

/-- Symmetry of `Papers.arxiv_1906_04539.truthValue`: `π.truthValue u v = π.truthValue v u`. -/
theorem truthValue_symm (π : Partitions U) (u v : U) :
    truthValue π u v = truthValue π v u := by
  by_cases h : (u, v) ∈ dit π
  · have h' : (v, u) ∈ dit π := mem_dit_symm h
    rw [(truthValue_eq_true_iff π).mpr h, (truthValue_eq_true_iff π).mpr h']
  · have hu : (u, v) ∈ indit π := by
      rwa [mem_dit_iff, not_not] at h
    have hv : (v, u) ∈ indit π := mem_indit_symm hu
    rw [(truthValue_eq_false_iff π).mpr hu, (truthValue_eq_false_iff π).mpr hv]

/-- Diagonal pairs always receive truth value `false` under any partition. -/
@[simp]
theorem truthValue_self (π : Partitions U) (u : U) :
    truthValue π u u = false :=
  (truthValue_eq_false_iff π).mpr (refl_mem_indit π u)

/-- The simple graph `G(f(π₀, …, πₙ₋₁))` on `U`: two distinct vertices `u ≠ v` are adjacent when
the Boolean function `f` evaluates to `false` on the `n`-tuple of truth values
`fun i ↦ (π i).truthValue u v`. -/
noncomputable def boolOpGraph {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ f (fun i ↦ truthValue (π i) u v) = false
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_⟩
    simpa only [truthValue_symm] using h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `Papers.arxiv_1906_04539.boolOpGraph`. -/
@[simp]
theorem boolOpGraph_adj_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) {u v : U} :
    (boolOpGraph f π).Adj u v ↔ u ≠ v ∧ f (fun i ↦ truthValue (π i) u v) = false :=
  Iff.rfl

/-- The `n`-ary graph-theoretic Boolean operation on partitions: the partition of `U` into the
connected components of `boolOpGraph f π`. -/
noncomputable def graphBoolOp {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) : Partitions U :=
  toPartition (boolOpGraph f π)

/-- Definitional unfolding of `Papers.arxiv_1906_04539.graphBoolOp`. -/
theorem graphBoolOp_def {n : ℕ} (f : (Fin n → Bool) → Bool) (π : Fin n → Partitions U) :
    graphBoolOp f π = toPartition (boolOpGraph f π) :=
  rfl

/-- Two elements lie in the indit set of `graphBoolOp f π` if and only if they are reachable from
each other in `boolOpGraph f π`. -/
@[simp]
theorem mem_indit_graphBoolOp_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) {u v : U} :
    (u, v) ∈ indit (graphBoolOp f π) ↔ (boolOpGraph f π).Reachable u v := by
  rw [graphBoolOp_def, mem_indit_toPartition_iff]

/-- Binary specialization of `Papers.arxiv_1906_04539.boolOpGraph` to a Boolean connective
`f : Bool → Bool → Bool` and two partitions `π, σ : Partitions U`. -/
noncomputable def boolOpGraph₂ (f : Bool → Bool → Bool) (π σ : Partitions U) : SimpleGraph U :=
  boolOpGraph (fun v ↦ f (v 0) (v 1)) ![π, σ]

/-- Definitional unfolding of `Papers.arxiv_1906_04539.boolOpGraph₂`. -/
theorem boolOpGraph₂_def (f : Bool → Bool → Bool) (π σ : Partitions U) :
    boolOpGraph₂ f π σ = boolOpGraph (fun v ↦ f (v 0) (v 1)) ![π, σ] :=
  rfl

/-- Adjacency characterization for `Papers.arxiv_1906_04539.boolOpGraph₂`. -/
@[simp]
theorem boolOpGraph₂_adj_iff (f : Bool → Bool → Bool) (π σ : Partitions U) {u v : U} :
    (boolOpGraph₂ f π σ).Adj u v ↔ u ≠ v ∧ f (truthValue π u v) (truthValue σ u v) = false := by
  rw [boolOpGraph₂_def, boolOpGraph_adj_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Binary specialization of `Papers.arxiv_1906_04539.graphBoolOp` to a Boolean connective
`f : Bool → Bool → Bool` and two partitions `π, σ : Partitions U`. -/
noncomputable def graphBoolOp₂ (f : Bool → Bool → Bool) (π σ : Partitions U) : Partitions U :=
  graphBoolOp (fun v ↦ f (v 0) (v 1)) ![π, σ]

/-- Definitional unfolding of `Papers.arxiv_1906_04539.graphBoolOp₂`. -/
theorem graphBoolOp₂_def (f : Bool → Bool → Bool) (π σ : Partitions U) :
    graphBoolOp₂ f π σ = graphBoolOp (fun v ↦ f (v 0) (v 1)) ![π, σ] :=
  rfl

/-- The binary graph-theoretic Boolean operation applied to `or` produces `joinGraph`. -/
theorem boolOpGraph₂_or_eq_joinGraph (π σ : Partitions U) :
    boolOpGraph₂ or π σ = joinGraph π σ := by
  ext u v
  rw [boolOpGraph₂_adj_iff, joinGraph_adj_iff, Bool.or_eq_false_iff,
    truthValue_eq_false_iff, truthValue_eq_false_iff, Set.mem_inter_iff]

/-- The binary graph-theoretic Boolean operation applied to `or` reproduces `blocksJoin`. -/
theorem graphBoolOp₂_or_eq_blocksJoin (π σ : Partitions U) :
    graphBoolOp₂ or π σ = blocksJoin π σ := by
  rw [graphBoolOp₂_def, graphBoolOp_def, ← boolOpGraph₂_def, boolOpGraph₂_or_eq_joinGraph,
    graphJoin_eq_blocksJoin]

/-- The binary graph-theoretic Boolean operation applied to `and` produces `meetGraph`. -/
theorem boolOpGraph₂_and_eq_meetGraph (π σ : Partitions U) :
    boolOpGraph₂ and π σ = meetGraph π σ := by
  ext u v
  rw [boolOpGraph₂_adj_iff, meetGraph_adj_iff, Bool.and_eq_false_iff,
    truthValue_eq_false_iff, truthValue_eq_false_iff]

/-- The binary graph-theoretic Boolean operation applied to `and` reproduces `blocksMeet`. -/
theorem graphBoolOp₂_and_eq_blocksMeet (π σ : Partitions U) :
    graphBoolOp₂ and π σ = blocksMeet π σ := by
  rw [graphBoolOp₂_def, graphBoolOp_def, ← boolOpGraph₂_def, boolOpGraph₂_and_eq_meetGraph,
    graphMeet_eq_blocksMeet]

end Section5

section Section6

variable {U : Type*}

/-- The reflexive-symmetric-transitive (RST) closure of a relation `S : Set (U × U)`, defined as
the intersection of all equivalence relations on `U` containing `S`. -/
def rstClosure (S : Set (U × U)) : Set (U × U) :=
  ⋂₀ { E : Set (U × U) | S ⊆ E ∧ ∃ r : Setoid U, E = {p | r p.1 p.2} }

/-- Definitional unfolding of `Papers.arxiv_1906_04539.rstClosure`. -/
theorem rstClosure_def (S : Set (U × U)) :
    rstClosure S =
      ⋂₀ { E : Set (U × U) | S ⊆ E ∧ ∃ r : Setoid U, E = {p | r p.1 p.2} } :=
  rfl

/-- A pair `(u, v)` lies in `rstClosure S` if and only if `u` and `v` are related by the
equivalence closure `Relation.EqvGen` of `S`. -/
theorem rstClosure_eq_eqvGen (S : Set (U × U)) {u v : U} :
    (u, v) ∈ rstClosure S ↔ Relation.EqvGen (fun a b ↦ (a, b) ∈ S) u v := by
  constructor
  · intro h
    let r : Setoid U :=
      ⟨Relation.EqvGen (fun a b ↦ (a, b) ∈ S), Relation.EqvGen.is_equivalence _⟩
    have hE : {p : U × U | r p.1 p.2} ∈
        { E : Set (U × U) | S ⊆ E ∧ ∃ r : Setoid U, E = {p | r p.1 p.2} } :=
      ⟨fun ⟨a, b⟩ hab ↦ Relation.EqvGen.rel a b hab, r, rfl⟩
    exact h _ hE
  · intro h E ⟨hSE, r, hE⟩
    subst hE
    induction h with
    | rel a b hab => exact hSE hab
    | refl a => exact r.refl' a
    | symm _ _ _ ih => exact r.symm' ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact r.trans' ih₁ ih₂

/-- The RST closure operator on `Set (U × U)` bundled as a Mathlib `ClosureOperator`. -/
def rstClosureOp (U : Type*) : ClosureOperator (Set (U × U)) where
  toFun := rstClosure
  monotone' := fun _ _ hS _ hE _ ⟨hTE, hr⟩ ↦ hE _ ⟨hS.trans hTE, hr⟩
  le_closure' := fun _ _ hp _ ⟨hSE, _⟩ ↦ hSE hp
  idempotent' := fun S ↦ by
    ext ⟨u, v⟩
    rw [rstClosure_eq_eqvGen]
    refine ⟨fun h ↦ ?_, fun h ↦ Relation.EqvGen.rel u v h⟩
    rw [rstClosure_eq_eqvGen]
    induction h with
    | rel _ _ hxy => exact (rstClosure_eq_eqvGen S).mp hxy
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Evaluation of `rstClosureOp U` on a relation `S : Set (U × U)`. -/
@[simp]
theorem rstClosureOp_apply (S : Set (U × U)) :
    rstClosureOp U S = rstClosure S :=
  rfl

/-- A relation `S : Set (U × U)` is RST-closed when it equals its RST closure `rstClosure S`. -/
def IsRstClosed (S : Set (U × U)) : Prop :=
  rstClosure S = S

/-- Definitional unfolding of `Papers.arxiv_1906_04539.IsRstClosed`. -/
theorem isRstClosed_def (S : Set (U × U)) :
    IsRstClosed S ↔ rstClosure S = S :=
  Iff.rfl

private theorem mem_indit_orderIso_iff (r : Setoid U) {u v : U} :
    (u, v) ∈ indit (Setoid.Partition.orderIso U r) ↔ r u v := by
  rw [mem_indit_iff]
  exact (Setoid.rel_iff_exists_classes r).symm

/-- For any partition `π`, `rstClosure π.indit = π.indit`. -/
@[simp]
theorem rstClosure_indit_eq (π : Partitions U) :
    rstClosure (indit π) = indit π := by
  ext ⟨u, v⟩
  rw [rstClosure_eq_eqvGen]
  refine ⟨fun h ↦ ?_, fun h ↦ Relation.EqvGen.rel u v h⟩
  induction h with
  | rel _ _ hxy => exact hxy
  | refl x => exact refl_mem_indit π x
  | symm _ _ _ ih => exact mem_indit_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact mem_indit_trans ih₁ ih₂

/-- The indit set of every partition is RST-closed. -/
@[simp]
theorem isRstClosed_indit (π : Partitions U) : IsRstClosed (indit π) :=
  rstClosure_indit_eq π

/-- A relation `S : Set (U × U)` is RST-closed if and only if it is the indit set of some
partition `π` on `U`. -/
theorem isRstClosed_iff_exists_indit {S : Set (U × U)} :
    IsRstClosed S ↔ ∃ π : Partitions U, S = indit π := by
  constructor
  · intro hS
    let r : Setoid U :=
      { r := fun a b ↦ (a, b) ∈ rstClosure S
        iseqv := by
          simp only [rstClosure_eq_eqvGen]
          exact Relation.EqvGen.is_equivalence _ }
    refine ⟨Setoid.Partition.orderIso U r, ?_⟩
    ext ⟨u, v⟩
    rw [mem_indit_orderIso_iff, ← hS]
    rfl
  · rintro ⟨π, rfl⟩
    exact isRstClosed_indit π

/-- The RST interior operator on `Set (U × U)`, defined as the complement of the RST closure of
the complement: `rstInterior S = (rstClosure Sᶜ)ᶜ`. -/
def rstInterior (S : Set (U × U)) : Set (U × U) :=
  (rstClosure Sᶜ)ᶜ

/-- Definitional unfolding of `Papers.arxiv_1906_04539.rstInterior`. -/
theorem rstInterior_def (S : Set (U × U)) :
    rstInterior S = (rstClosure Sᶜ)ᶜ :=
  rfl

/-- A relation `S : Set (U × U)` is RST-open when its complement is RST-closed. -/
def IsRstOpen (S : Set (U × U)) : Prop :=
  IsRstClosed Sᶜ

/-- Definitional unfolding of `Papers.arxiv_1906_04539.IsRstOpen`. -/
theorem isRstOpen_def (S : Set (U × U)) :
    IsRstOpen S ↔ IsRstClosed Sᶜ :=
  Iff.rfl

/-- A relation `S` is RST-open if and only if its complement `Sᶜ` is RST-closed. -/
theorem isRstOpen_iff_isRstClosed_compl {S : Set (U × U)} :
    IsRstOpen S ↔ IsRstClosed Sᶜ :=
  Iff.rfl

/-- A relation `S` is RST-open if and only if `rstInterior S = S`. -/
theorem isRstOpen_iff_rstInterior_eq {S : Set (U × U)} :
    IsRstOpen S ↔ rstInterior S = S := by
  rw [isRstOpen_def, isRstClosed_def, rstInterior_def, ← compl_inj_iff, compl_compl]

/-- For any partition `π`, `rstInterior π.dit = π.dit`. -/
@[simp]
theorem rstInterior_dit_eq (π : Partitions U) :
    rstInterior (dit π) = dit π := by
  rw [rstInterior_def, dit_def, compl_compl, rstClosure_indit_eq]

/-- The dit set of every partition is RST-open. -/
@[simp]
theorem isRstOpen_dit (π : Partitions U) : IsRstOpen (dit π) := by
  rw [isRstOpen_def, dit_def, compl_compl]
  exact isRstClosed_indit π

/-- A relation `S : Set (U × U)` is RST-open if and only if it is the dit set of some partition
`π` on `U`. -/
theorem isRstOpen_iff_exists_dit {S : Set (U × U)} :
    IsRstOpen S ↔ ∃ π : Partitions U, S = dit π := by
  rw [isRstOpen_iff_isRstClosed_compl, isRstClosed_iff_exists_indit]
  refine exists_congr fun π ↦ ?_
  rw [dit_def, ← compl_inj_iff, compl_compl]

/-- The RST closure operator is not a topological closure operator: on `Fin 3`, there exist two
RST-closed relations whose union is not RST-closed. -/
theorem exists_isRstClosed_not_isRstClosed_union :
    ∃ S T : Set (Fin 3 × Fin 3), IsRstClosed S ∧ IsRstClosed T ∧ ¬ IsRstClosed (S ∪ T) := by
  let r₁ : Setoid (Fin 3) :=
    ⟨fun a b ↦ a = 2 ↔ b = 2,
      ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let r₂ : Setoid (Fin 3) :=
    ⟨fun a b ↦ a = 0 ↔ b = 0,
      ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let π₁ : Partitions (Fin 3) := Setoid.Partition.orderIso (Fin 3) r₁
  let π₂ : Partitions (Fin 3) := Setoid.Partition.orderIso (Fin 3) r₂
  refine ⟨indit π₁, indit π₂, isRstClosed_indit π₁, isRstClosed_indit π₂, fun hcl ↦ ?_⟩
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ indit π₁ := by
    rw [mem_indit_orderIso_iff]
    change ((0 : Fin 3) = 2 ↔ (1 : Fin 3) = 2)
    decide
  have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ indit π₂ := by
    rw [mem_indit_orderIso_iff]
    change ((1 : Fin 3) = 0 ↔ (2 : Fin 3) = 0)
    decide
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ rstClosure (indit π₁ ∪ indit π₂) := by
    rw [rstClosure_eq_eqvGen]
    exact Relation.EqvGen.trans _ 1 _
      (Relation.EqvGen.rel _ _ (Or.inl h01))
      (Relation.EqvGen.rel _ _ (Or.inr h12))
  rw [hcl] at h02
  rcases h02 with h02₁ | h02₂
  · rw [mem_indit_orderIso_iff] at h02₁
    change ((0 : Fin 3) = 2 ↔ (2 : Fin 3) = 2) at h02₁
    exact absurd (h02₁.mpr rfl) (by decide)
  · rw [mem_indit_orderIso_iff] at h02₂
    change ((0 : Fin 3) = 0 ↔ (2 : Fin 3) = 0) at h02₂
    exact absurd (h02₂.mp rfl) (by decide)

/-- The relation on `U × U` obtained from the disjunctive normal form of the negated Boolean
function `f`: the union over all rows `row : Fin n → Bool` with `f row = false` of the
intersections of `(π i).dit` (when `row i = true`) and `(π i).indit` (when `row i = false`). -/
def dnfNegRel {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) : Set (U × U) :=
  ⋃ (row : Fin n → Bool) (_ : f row = false),
    ⋂ i : Fin n, if row i then dit (π i) else indit (π i)

/-- Definitional unfolding of `Papers.arxiv_1906_04539.dnfNegRel`. -/
theorem dnfNegRel_def {n : ℕ} (f : (Fin n → Bool) → Bool) (π : Fin n → Partitions U) :
    dnfNegRel f π =
      ⋃ (row : Fin n → Bool) (_ : f row = false),
        ⋂ i : Fin n, if row i then dit (π i) else indit (π i) :=
  rfl

/-- A pair `(u, v)` belongs to `dnfNegRel f π` if and only if `f` evaluates to `false` on the
truth-value tuple `fun i ↦ (π i).truthValue u v`. -/
@[simp]
theorem mem_dnfNegRel_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) {u v : U} :
    (u, v) ∈ dnfNegRel f π ↔ f (fun i ↦ truthValue (π i) u v) = false := by
  rw [dnfNegRel_def]
  simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop]
  constructor
  · rintro ⟨row, hrow, hmem⟩
    have hrow_eq : row = fun i ↦ truthValue (π i) u v := by
      ext i
      have hi := hmem i
      by_cases hri : row i = true
      · simp only [hri, ↓reduceIte] at hi
        rw [hri, (truthValue_eq_true_iff (π i)).mpr hi]
      · have hrif : row i = false := Bool.eq_false_iff.mpr hri
        simp only [hrif, Bool.false_eq_true, ↓reduceIte] at hi
        rw [hrif, (truthValue_eq_false_iff (π i)).mpr hi]
    rwa [← hrow_eq]
  · intro hf
    refine ⟨fun i ↦ truthValue (π i) u v, hf, fun i ↦ ?_⟩
    by_cases hti : truthValue (π i) u v = true
    · simp only [hti, ↓reduceIte]
      exact (truthValue_eq_true_iff (π i)).mp hti
    · have htif : truthValue (π i) u v = false := Bool.eq_false_iff.mpr hti
      simp only [htif, Bool.false_eq_true, ↓reduceIte]
      exact (truthValue_eq_false_iff (π i)).mp htif

/-- The `Setoid U` associated to the RST closure of a binary relation `S : Set (U × U)`. -/
@[instance_reducible]
def rstClosureSetoid (S : Set (U × U)) : Setoid U where
  r u v := (u, v) ∈ rstClosure S
  iseqv := by
    simp only [rstClosure_eq_eqvGen]
    exact Relation.EqvGen.is_equivalence _

/-- Characterization of `rstClosureSetoid S` in terms of membership in `rstClosure S`. -/
@[simp]
theorem rstClosureSetoid_iff (S : Set (U × U)) {u v : U} :
    rstClosureSetoid S u v ↔ (u, v) ∈ rstClosure S :=
  Iff.rfl

/-- The `n`-ary closure-theoretic Boolean operation on partitions: the partition of `U` into the
equivalence classes of `rstClosure (dnfNegRel f π)`. -/
def closureBoolOp {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) : Partitions U :=
  Setoid.Partition.orderIso U (rstClosureSetoid (dnfNegRel f π))

/-- Definitional unfolding of `Papers.arxiv_1906_04539.closureBoolOp`. -/
theorem closureBoolOp_def {n : ℕ} (f : (Fin n → Bool) → Bool) (π : Fin n → Partitions U) :
    closureBoolOp f π = Setoid.Partition.orderIso U (rstClosureSetoid (dnfNegRel f π)) :=
  rfl

/-- A pair `(u, v)` belongs to the indit set of `closureBoolOp f π` if and only if it belongs to
`rstClosure (dnfNegRel f π)`. -/
@[simp]
theorem mem_indit_closureBoolOp_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) {u v : U} :
    (u, v) ∈ indit (closureBoolOp f π) ↔ (u, v) ∈ rstClosure (dnfNegRel f π) := by
  rw [closureBoolOp_def, mem_indit_orderIso_iff, rstClosureSetoid_iff]

/-- Equivalence theorem between the graph-theoretic and closure-theoretic methods: for every
`n : ℕ`, `n`-ary Boolean function `f : (Fin n → Bool) → Bool`, and tuple of partitions
`π : Fin n → Partitions U`, `graphBoolOp f π = closureBoolOp f π`. -/
theorem graphBoolOp_eq_closureBoolOp {n : ℕ} (f : (Fin n → Bool) → Bool)
    (π : Fin n → Partitions U) :
    graphBoolOp f π = closureBoolOp f π := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp_iff, mem_indit_closureBoolOp_iff, rstClosure_eq_eqvGen]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | cons hadj _ ih =>
      rw [boolOpGraph_adj_iff] at hadj
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ ((mem_dnfNegRel_iff f π).mpr hadj.2)) ih
  · intro h
    induction h with
    | rel a b hab =>
      obtain rfl | hne := eq_or_ne a b
      · exact SimpleGraph.Reachable.refl a
      · exact SimpleGraph.Adj.reachable
          ((boolOpGraph_adj_iff f π).mpr ⟨hne, (mem_dnfNegRel_iff f π).mp hab⟩)
    | refl a => exact SimpleGraph.Reachable.refl a
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Binary specialization of `Papers.arxiv_1906_04539.closureBoolOp` to a Boolean connective
`f : Bool → Bool → Bool` and two partitions `π, σ : Partitions U`. -/
def closureBoolOp₂ (f : Bool → Bool → Bool) (π σ : Partitions U) : Partitions U :=
  closureBoolOp (fun v ↦ f (v 0) (v 1)) ![π, σ]

/-- Definitional unfolding of `Papers.arxiv_1906_04539.closureBoolOp₂`. -/
theorem closureBoolOp₂_def (f : Bool → Bool → Bool) (π σ : Partitions U) :
    closureBoolOp₂ f π σ = closureBoolOp (fun v ↦ f (v 0) (v 1)) ![π, σ] :=
  rfl

/-- Equivalence of the binary graph-theoretic and closure-theoretic Boolean operations. -/
theorem graphBoolOp₂_eq_closureBoolOp₂ (f : Bool → Bool → Bool) (π σ : Partitions U) :
    graphBoolOp₂ f π σ = closureBoolOp₂ f π σ :=
  graphBoolOp_eq_closureBoolOp (fun v ↦ f (v 0) (v 1)) ![π, σ]

/-- The symmetric difference (inequivalence) `π ⊕ σ` of two partitions on `U`, defined by the
Boolean function `xor`. -/
noncomputable def symmDiff (π σ : Partitions U) : Partitions U :=
  graphBoolOp₂ xor π σ

/-- Definitional unfolding of `Papers.arxiv_1906_04539.symmDiff`. -/
theorem symmDiff_def (π σ : Partitions U) :
    symmDiff π σ = graphBoolOp₂ xor π σ :=
  rfl

/-- The DNF of the negated truth table for `xor` yields
`(π.dit ∩ σ.dit) ∪ (π.indit ∩ σ.indit)`. -/
theorem dnfNegRel_xor_eq (π σ : Partitions U) :
    dnfNegRel (fun v ↦ xor (v 0) (v 1)) ![π, σ] =
      (dit π ∩ dit σ) ∪ (indit π ∩ indit σ) := by
  ext ⟨u, v⟩
  rw [mem_dnfNegRel_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.mem_union, Set.mem_inter_iff, ← truthValue_eq_true_iff, ← truthValue_eq_false_iff]
  cases truthValue π u v <;> cases truthValue σ u v <;> decide

/-- The indit set of `symmDiff π σ` is the RST closure of
`(π.dit ∩ σ.dit) ∪ (π.indit ∩ σ.indit)`. -/
theorem indit_symmDiff_eq_rstClosure (π σ : Partitions U) :
    indit (symmDiff π σ) = rstClosure ((dit π ∩ dit σ) ∪ (indit π ∩ indit σ)) := by
  rw [symmDiff_def, graphBoolOp₂_eq_closureBoolOp₂, closureBoolOp₂_def,
    ← dnfNegRel_xor_eq π σ]
  ext ⟨u, v⟩
  exact mem_indit_closureBoolOp_iff (fun v ↦ xor (v 0) (v 1)) ![π, σ]

/-- Commutativity of symmetric difference on partitions: `symmDiff π σ = symmDiff σ π`. -/
theorem symmDiff_comm (π σ : Partitions U) :
    symmDiff π σ = symmDiff σ π := by
  rw [← indit_inj, indit_symmDiff_eq_rstClosure, indit_symmDiff_eq_rstClosure,
    Set.inter_comm (dit π) (dit σ), Set.inter_comm (indit π) (indit σ)]

/-- The symmetric difference of a partition with itself is the indiscrete partition. -/
theorem symmDiff_self_eq_indiscrete (π : Partitions U) :
    symmDiff π π = indiscrete U := by
  rw [← indit_inj, indit_symmDiff_eq_rstClosure]
  have huniv : (dit π ∩ dit π) ∪ (indit π ∩ indit π) = Set.univ := by
    rw [Set.inter_self, Set.inter_self, Set.union_comm, indit_union_dit]
  rw [huniv]
  ext ⟨u, v⟩
  rw [rstClosure_eq_eqvGen]
  exact ⟨fun _ ↦ mem_indit_indiscrete u v, fun _ ↦ Relation.EqvGen.rel u v trivial⟩

/-- The indiscrete partition is a right identity for symmetric difference on partitions. -/
theorem symmDiff_indiscrete (π : Partitions U) :
    symmDiff π (indiscrete U) = π := by
  rw [← indit_inj, indit_symmDiff_eq_rstClosure]
  have hdit : dit π ∩ dit (indiscrete U) = ∅ := by
    ext ⟨u, v⟩
    exact ⟨fun h ↦ not_mem_dit_indiscrete u v h.2, False.elim⟩
  have hind : indit π ∩ indit (indiscrete U) = indit π := by
    ext ⟨u, v⟩
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_indit_indiscrete u v⟩⟩
  rw [hdit, hind, Set.empty_union, rstClosure_indit_eq]

/-- Adjacency in the graph of `π ⊕ discrete U` coincides with the distinction relation `π.dit`.
-/
theorem symmDiff_discrete_adj_iff (π : Partitions U) {u v : U} :
    (boolOpGraph₂ xor π (discrete U)).Adj u v ↔ (u, v) ∈ dit π := by
  rw [boolOpGraph₂_adj_iff]
  constructor
  · rintro ⟨hne, hxor⟩
    have hdis : truthValue (discrete U) u v = true :=
      (truthValue_eq_true_iff (discrete U)).mpr (mem_dit_discrete_iff.mpr hne)
    rw [hdis, Bool.xor_true] at hxor
    exact (truthValue_eq_true_iff π).mp (by cases h : truthValue π u v <;> simp_all)
  · intro hdit
    have hne : u ≠ v := fun h ↦ not_refl_mem_dit π u (h ▸ hdit)
    have hdis : truthValue (discrete U) u v = true :=
      (truthValue_eq_true_iff (discrete U)).mpr (mem_dit_discrete_iff.mpr hne)
    refine ⟨hne, ?_⟩
    rw [hdis, Bool.xor_true, (truthValue_eq_true_iff π).mpr hdit]
    rfl

end Section6

end Papers.arxiv_1906_04539
