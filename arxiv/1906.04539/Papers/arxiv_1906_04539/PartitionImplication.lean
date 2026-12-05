module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Ellerman, "A Graph-theoretic Method to Define any Boolean Operation on Partitions",
arXiv:1906.04539v1, https://arxiv.org/abs/1906.04539 (DOI: 10.26493/2590-9770.1259.9d5). Original
paper copyright (c) 2019 David Ellerman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1906_04539.PartitionBasics

/-!
# The Implication Operation on Partitions

This module formalizes Section 4 of David Ellerman, *A Graph-theoretic Method to Define any Boolean
Operation on Partitions* (`arXiv:1906.04539v1`), defining partition implication both
set-theoretically via blocks and graph-theoretically via connected components over an arbitrary
`U : Type*` without finiteness or decidability assumptions.

## Main declarations

* `Papers.arxiv_1906_04539.blocksImpSet`, `Papers.arxiv_1906_04539.isPartition_blocksImpSet`,
  `Papers.arxiv_1906_04539.blocksImp`, `Papers.arxiv_1906_04539.blocksImp_def`: the set-of-blocks
  partition implication `σ ⇒ π`, discretizing each block `B ∈ π.toSet` contained in some block of
  `σ` and leaving all other blocks of `π` whole.
* `Papers.arxiv_1906_04539.compl_union_eq_univ_iff`,
  `Papers.arxiv_1906_04539.blocksImp_eq_discrete_iff`: the tautology equivalences for subset
  implication (`Sᶜ ∪ T = Set.univ ↔ S ⊆ T`) and partition implication
  (`blocksImp σ π = discrete U ↔ Refines σ π`).
* `Papers.arxiv_1906_04539.LogicFormula`, `Papers.arxiv_1906_04539.evalSubset`,
  `Papers.arxiv_1906_04539.evalPartition`, `Papers.arxiv_1906_04539.IsSubsetTautology`,
  `Papers.arxiv_1906_04539.evalSubset_eq_univ_of_isSubsetTautology`,
  `Papers.arxiv_1906_04539.IsPartitionTautology`,
  `Papers.arxiv_1906_04539.isSubsetTautology_of_isPartitionTautology`: syntax and semantics of
  join-meet-implication formulas in subset logic and partition logic, together with the implication
  from partition tautologies to subset tautologies.
* `Papers.arxiv_1906_04539.modusPonensFormula`,
  `Papers.arxiv_1906_04539.isPartitionTautology_modusPonens`,
  `Papers.arxiv_1906_04539.isSubsetTautology_modusPonens`: modus ponens as both a partition and
  subset tautology.
* `Papers.arxiv_1906_04539.peirceFormula`, `Papers.arxiv_1906_04539.accumulationFormula`,
  `Papers.arxiv_1906_04539.distributivityFormula`: Peirce's law, accumulation, and distributivity as
  subset tautologies that fail to be partition tautologies on `Fin 3` (including the `M_3` diamond).
* `Papers.arxiv_1906_04539.blocksJoin_discrete`: the lattice-theoretic identity
  `blocksJoin π 1 = 1`.
* `Papers.arxiv_1906_04539.impGraph`,
  `Papers.arxiv_1906_04539.reachable_impGraph_of_mem_of_not_exists_subset`,
  `Papers.arxiv_1906_04539.not_adj_impGraph_of_mem_of_exists_subset`,
  `Papers.arxiv_1906_04539.graphImp_eq_blocksImp`: the simple graph of the implication truth table,
  its component structure, and equality of its connected-component partition with `blocksImp σ π`.
* `Papers.arxiv_1906_04539.exampleSigma`, `Papers.arxiv_1906_04539.examplePi`,
  `Papers.arxiv_1906_04539.toSet_blocksImp_exampleSigma_examplePi`,
  `Papers.arxiv_1906_04539.impGraph_exampleSigma_examplePi_adj_iff`,
  `Papers.arxiv_1906_04539.graphImp_exampleSigma_examplePi`: explicit `Fin 4` illustration on
  `{{0}, {1, 2, 3}}` and `{{0, 1}, {2, 3}}`.

## Source correspondence

* Section 4 (`PortorozPaper.tex`, lines 256–296, `arXiv:1906.04539v1`): set-of-blocks definition of
  partition implication (`Papers.arxiv_1906_04539.blocksImp`), its basic API
  (`refines_blocksImp_right`, `blocksImp_self`, `discrete_blocksImp`), subset conditional
  equivalence (`Papers.arxiv_1906_04539.compl_union_eq_univ_iff`), and partition conditional
  equivalence (`Papers.arxiv_1906_04539.blocksImp_eq_discrete_iff`).
* Section 4 (`PortorozPaper.tex`, lines 297–319, `arXiv:1906.04539v1`): subset tautologies and
  partition tautologies (`Papers.arxiv_1906_04539.LogicFormula`,
  `Papers.arxiv_1906_04539.IsSubsetTautology`, `Papers.arxiv_1906_04539.IsPartitionTautology`),
  inclusion of partition tautologies in subset tautologies
  (`Papers.arxiv_1906_04539.isSubsetTautology_of_isPartitionTautology`), modus ponens
  (`Papers.arxiv_1906_04539.isPartitionTautology_modusPonens`), counterexamples for Peirce's law,
  accumulation, and distributivity (`not_isPartitionTautology_peirceFormula`,
  `not_isPartitionTautology_accumulationFormula`,
  `not_isPartitionTautology_distributivityFormula`), and
  `Papers.arxiv_1906_04539.blocksJoin_discrete`.
* Section 4 (`PortorozPaper.tex`, lines 320–420, `arXiv:1906.04539v1`): implication graph
  (`Papers.arxiv_1906_04539.impGraph`), component lemmas
  (`Papers.arxiv_1906_04539.reachable_impGraph_of_mem_of_not_exists_subset`,
  `Papers.arxiv_1906_04539.not_adj_impGraph_of_mem_of_exists_subset`), and equivalence with the
  set-of-blocks construction (`Papers.arxiv_1906_04539.graphImp_eq_blocksImp`).
* Section 4 (`PortorozPaper.tex`, lines 444–459, `arXiv:1906.04539v1`): concrete four-element
  computation (`Papers.arxiv_1906_04539.exampleSigma`, `Papers.arxiv_1906_04539.examplePi`,
  `Papers.arxiv_1906_04539.toSet_blocksImp_exampleSigma_examplePi`,
  `Papers.arxiv_1906_04539.impGraph_exampleSigma_examplePi_adj_iff`,
  `Papers.arxiv_1906_04539.graphImp_exampleSigma_examplePi`).
-/

@[expose] public section

namespace Papers.arxiv_1906_04539

open Setoid (Partitions)

section BlocksImplication

variable {U : Type*}

/-- The family of blocks of the partition implication `σ ⇒ π`: for each block `B ∈ π.toSet`,
include all singletons `{u}` (`u ∈ B`) when `B ⊆ C` for some `C ∈ σ.toSet`, and include `B`
itself otherwise. -/
def blocksImpSet (σ π : Partitions U) : Set (Set U) :=
  { S | ∃ B ∈ π.toSet,
    ((∃ C ∈ σ.toSet, B ⊆ C) ∧ ∃ u ∈ B, S = {u}) ∨
      (¬ (∃ C ∈ σ.toSet, B ⊆ C) ∧ S = B) }

/-- The family `blocksImpSet σ π` forms a partition of `U`. -/
theorem isPartition_blocksImpSet (σ π : Partitions U) :
    Setoid.IsPartition (blocksImpSet σ π) := by
  refine ⟨?_, fun u ↦ ?_⟩
  · rintro ⟨B, hB, ⟨_, u, _, hu⟩ | ⟨_, hBemp⟩⟩
    · exact Set.singleton_ne_empty u hu.symm
    · exact π.isPartition.1 (hBemp ▸ hB)
  · have hBu : blockOf π u ∈ π.toSet := blockOf_mem_toSet π u
    have huB : u ∈ blockOf π u := mem_blockOf_self π u
    by_cases hsub : ∃ C ∈ σ.toSet, blockOf π u ⊆ C
    · refine ⟨{u}, ⟨⟨blockOf π u, hBu, Or.inl ⟨hsub, u, huB, rfl⟩⟩, rfl⟩, ?_⟩
      rintro S ⟨⟨B', hB', ⟨_, v, _, rfl⟩ | ⟨hnsub, rfl⟩⟩, huS⟩
      · obtain rfl : u = v := huS
        rfl
      · exfalso
        have hEq : blockOf π u = S := blockOf_eq_of_mem hB' huS
        exact hnsub (hEq ▸ hsub)
    · refine ⟨blockOf π u, ⟨⟨blockOf π u, hBu, Or.inr ⟨hsub, rfl⟩⟩, huB⟩, ?_⟩
      rintro S ⟨⟨B', hB', ⟨hsub', v, hvB', rfl⟩ | ⟨_, rfl⟩⟩, huS⟩
      · exfalso
        obtain rfl : u = v := huS
        have hEq : blockOf π u = B' := blockOf_eq_of_mem hB' hvB'
        exact hsub (hEq ▸ hsub')
      · exact (blockOf_eq_of_mem hB' huS).symm

/-- The set-of-blocks partition implication `σ ⇒ π`: each block `B` of `π` is discretized if it
lies inside some block of `σ`, and remains whole otherwise. -/
def blocksImp (σ π : Partitions U) : Partitions U :=
  ⟨blocksImpSet σ π, isPartition_blocksImpSet σ π⟩

/-- Definitional unfolding of `Papers.arxiv_1906_04539.blocksImp`. -/
theorem blocksImp_def (σ π : Partitions U) :
    blocksImp σ π = ⟨blocksImpSet σ π, isPartition_blocksImpSet σ π⟩ :=
  rfl

/-- A subset `S` is a block of `blocksImp σ π` if and only if it is either a singleton `{u}` of a
`π`-block contained in some `σ`-block, or a `π`-block not contained in any `σ`-block. -/
@[simp]
theorem mem_toSet_blocksImp_iff (σ π : Partitions U) {S : Set U} :
    S ∈ (blocksImp σ π).toSet ↔
      ∃ B ∈ π.toSet,
        ((∃ C ∈ σ.toSet, B ⊆ C) ∧ ∃ u ∈ B, S = {u}) ∨
          (¬ (∃ C ∈ σ.toSet, B ⊆ C) ∧ S = B) :=
  Iff.rfl

/-- Two elements `u` and `v` are indistinguished by `blocksImp σ π` if and only if `u = v` or they
share a block `B` of `π` not contained in any block of `σ`. -/
@[simp]
theorem mem_indit_blocksImp_iff (σ π : Partitions U) {u v : U} :
    (u, v) ∈ indit (blocksImp σ π) ↔
      u = v ∨ ∃ B ∈ π.toSet, u ∈ B ∧ v ∈ B ∧ ¬ ∃ C ∈ σ.toSet, B ⊆ C := by
  constructor
  · rintro ⟨S, hS, huS, hvS⟩
    rw [mem_toSet_blocksImp_iff] at hS
    rcases hS with ⟨B, hB, ⟨_, w, _, rfl⟩ | ⟨hnsub, rfl⟩⟩
    · obtain rfl : u = w := huS
      obtain rfl : v = u := hvS
      exact Or.inl rfl
    · exact Or.inr ⟨S, hB, huS, hvS, hnsub⟩
  · rintro (rfl | ⟨B, hB, huB, hvB, hnsub⟩)
    · exact refl_mem_indit (blocksImp σ π) u
    · exact ⟨B, (mem_toSet_blocksImp_iff σ π).mpr ⟨B, hB, Or.inr ⟨hnsub, rfl⟩⟩, huB, hvB⟩

/-- Two elements `u` and `v` are distinguished by `blocksImp σ π` if and only if `u ≠ v` and
every block of `π` containing both `u` and `v` is contained in some block of `σ`. -/
@[simp]
theorem mem_dit_blocksImp_iff (σ π : Partitions U) {u v : U} :
    (u, v) ∈ dit (blocksImp σ π) ↔
      u ≠ v ∧ ∀ B ∈ π.toSet, u ∈ B → v ∈ B → ∃ C ∈ σ.toSet, B ⊆ C := by
  rw [mem_dit_iff, mem_indit_blocksImp_iff]
  constructor
  · intro h
    refine ⟨fun heq ↦ h (Or.inl heq), fun B hB hu hv ↦ ?_⟩
    by_contra hnsub
    exact h (Or.inr ⟨B, hB, hu, hv, hnsub⟩)
  · rintro ⟨hne, h⟩ (rfl | ⟨B, hB, hu, hv, hnsub⟩)
    · exact hne rfl
    · exact hnsub (h B hB hu hv)

/-- Every partition `π` lies below `blocksImp σ π` in the refinement order (`π ≼ σ ⇒ π`). -/
theorem refines_blocksImp_right (σ π : Partitions U) : Refines π (blocksImp σ π) := by
  rw [refines_iff_indit_le]
  intro u v huv
  rw [mem_indit_blocksImp_iff] at huv
  rcases huv with rfl | ⟨B, hB, hu, hv, _⟩
  · exact refl_mem_indit π u
  · exact ⟨B, hB, hu, hv⟩

/-- For subsets `S, T ⊆ U`, the Boolean conditional `Sᶜ ∪ T` equals `Set.univ` if and only if
`S ⊆ T`. -/
theorem compl_union_eq_univ_iff {S T : Set U} : Sᶜ ∪ T = Set.univ ↔ S ⊆ T := by
  rw [← Set.compl_subset_iff_union, compl_compl]

/-- The partition implication `blocksImp σ π` equals the discrete partition if and only if
`σ.Refines π`. -/
theorem blocksImp_eq_discrete_iff {σ π : Partitions U} :
    blocksImp σ π = discrete U ↔ Refines σ π := by
  constructor
  · intro h B hB
    by_cases hsub : ∃ C ∈ σ.toSet, B ⊆ C
    · exact hsub
    · exfalso
      have hB_imp : B ∈ (blocksImp σ π).toSet :=
        (mem_toSet_blocksImp_iff σ π).mpr ⟨B, hB, Or.inr ⟨hsub, rfl⟩⟩
      rw [h, toSet_discrete] at hB_imp
      obtain ⟨u, hu⟩ := hB_imp
      refine hsub ⟨blockOf σ u, blockOf_mem_toSet σ u, ?_⟩
      intro x hx
      rw [← hu] at hx
      obtain rfl : x = u := hx
      exact mem_blockOf_self σ x
  · intro href
    rw [← indit_inj]
    ext ⟨u, v⟩
    rw [mem_indit_blocksImp_iff, mem_indit_discrete_iff]
    constructor
    · rintro (rfl | ⟨B, hB, _, _, hnsub⟩)
      · rfl
      · exact absurd (href B hB) hnsub
    · rintro rfl
      exact Or.inl rfl

/-- Self-implication `blocksImp π π` is always the discrete partition. -/
@[simp]
theorem blocksImp_self (π : Partitions U) : blocksImp π π = discrete U :=
  blocksImp_eq_discrete_iff.mpr (refines_refl π)

/-- Implication from the discrete partition recovers the consequent: `blocksImp (discrete U) π = π`.
-/
@[simp]
theorem discrete_blocksImp (π : Partitions U) : blocksImp (discrete U) π = π := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_blocksImp_iff]
  constructor
  · rintro (rfl | ⟨B, hB, hu, hv, _⟩)
    · exact refl_mem_indit π u
    · exact ⟨B, hB, hu, hv⟩
  · intro huv
    obtain rfl | hne := eq_or_ne u v
    · exact Or.inl rfl
    · obtain ⟨B, hB, hu, hv⟩ := huv
      refine Or.inr ⟨B, hB, hu, hv, ?_⟩
      rintro ⟨C, hC, hBC⟩
      rw [toSet_discrete] at hC
      obtain ⟨w, rfl⟩ := hC
      exact hne ((hBC hu).trans (hBC hv).symm)

/-- Joining any partition `π` with `discrete U` yields `discrete U`. -/
@[simp]
theorem blocksJoin_discrete (π : Partitions U) : blocksJoin π (discrete U) = discrete U :=
  refines_antisymm (refines_discrete _) (refines_blocksJoin_right π (discrete U))

private theorem blocksJoin_indiscrete (π : Partitions U) :
    blocksJoin π (indiscrete U) = π :=
  refines_antisymm
    (blocksJoin_refines (refines_refl π) (indiscrete_refines π))
    (refines_blocksJoin_left π (indiscrete U))

private theorem indiscrete_blocksJoin (π : Partitions U) :
    blocksJoin (indiscrete U) π = π :=
  refines_antisymm
    (blocksJoin_refines (indiscrete_refines π) (refines_refl π))
    (refines_blocksJoin_right (indiscrete U) π)

private theorem blocksMeet_self (π : Partitions U) : blocksMeet π π = π :=
  refines_antisymm
    (blocksMeet_refines_left π π)
    (refines_blocksMeet (refines_refl π) (refines_refl π))

private theorem blocksMeet_indiscrete (π : Partitions U) :
    blocksMeet π (indiscrete U) = indiscrete U :=
  refines_antisymm (blocksMeet_refines_right π (indiscrete U)) (indiscrete_refines _)

private theorem indiscrete_blocksMeet (π : Partitions U) :
    blocksMeet (indiscrete U) π = indiscrete U :=
  refines_antisymm (blocksMeet_refines_left (indiscrete U) π) (indiscrete_refines _)

end BlocksImplication

section PartitionLogic

/-- Formulas in the language of join, meet, and implication over a variable type `α`. -/
inductive LogicFormula (α : Type*) : Type _
  | var : α → LogicFormula α
  | sup : LogicFormula α → LogicFormula α → LogicFormula α
  | inf : LogicFormula α → LogicFormula α → LogicFormula α
  | imp : LogicFormula α → LogicFormula α → LogicFormula α
  deriving DecidableEq

/-- Valuation of a formula in the Boolean algebra of subsets of `U`, interpreting `sup`, `inf`, and
`imp` as `∪`, `∩`, and `ᶜ ∪`. -/
def evalSubset {α U : Type*} (v : α → Set U) : LogicFormula α → Set U
  | .var x => v x
  | .sup φ ψ => evalSubset v φ ∪ evalSubset v ψ
  | .inf φ ψ => evalSubset v φ ∩ evalSubset v ψ
  | .imp φ ψ => (evalSubset v φ)ᶜ ∪ evalSubset v ψ

@[simp]
theorem evalSubset_var {α U : Type*} (v : α → Set U) (x : α) :
    evalSubset v (.var x) = v x :=
  rfl

@[simp]
theorem evalSubset_sup {α U : Type*} (v : α → Set U) (φ ψ : LogicFormula α) :
    evalSubset v (.sup φ ψ) = evalSubset v φ ∪ evalSubset v ψ :=
  rfl

@[simp]
theorem evalSubset_inf {α U : Type*} (v : α → Set U) (φ ψ : LogicFormula α) :
    evalSubset v (.inf φ ψ) = evalSubset v φ ∩ evalSubset v ψ :=
  rfl

@[simp]
theorem evalSubset_imp {α U : Type*} (v : α → Set U) (φ ψ : LogicFormula α) :
    evalSubset v (.imp φ ψ) = (evalSubset v φ)ᶜ ∪ evalSubset v ψ :=
  rfl

/-- Valuation of a formula in the algebra of partitions of `U`, interpreting `sup`, `inf`, and `imp`
as `blocksJoin`, `blocksMeet`, and `blocksImp`. -/
def evalPartition {α U : Type*} (v : α → Partitions U) : LogicFormula α → Partitions U
  | .var x => v x
  | .sup φ ψ => blocksJoin (evalPartition v φ) (evalPartition v ψ)
  | .inf φ ψ => blocksMeet (evalPartition v φ) (evalPartition v ψ)
  | .imp φ ψ => blocksImp (evalPartition v φ) (evalPartition v ψ)

@[simp]
theorem evalPartition_var {α U : Type*} (v : α → Partitions U) (x : α) :
    evalPartition v (.var x) = v x :=
  rfl

@[simp]
theorem evalPartition_sup {α U : Type*} (v : α → Partitions U) (φ ψ : LogicFormula α) :
    evalPartition v (.sup φ ψ) = blocksJoin (evalPartition v φ) (evalPartition v ψ) :=
  rfl

@[simp]
theorem evalPartition_inf {α U : Type*} (v : α → Partitions U) (φ ψ : LogicFormula α) :
    evalPartition v (.inf φ ψ) = blocksMeet (evalPartition v φ) (evalPartition v ψ) :=
  rfl

@[simp]
theorem evalPartition_imp {α U : Type*} (v : α → Partitions U) (φ ψ : LogicFormula α) :
    evalPartition v (.imp φ ψ) = blocksImp (evalPartition v φ) (evalPartition v ψ) :=
  rfl

/-- A formula `φ` is a subset tautology if it evaluates to `Set.univ` under every valuation on
every nonempty universe `U : Type`. -/
def IsSubsetTautology {α : Type*} (φ : LogicFormula α) : Prop :=
  ∀ (U : Type) [Nonempty U] (v : α → Set U), evalSubset v φ = Set.univ

private theorem mem_evalSubset_iff_unit {α W : Type*} (v : α → Set W) (w : W) :
    ∀ φ : LogicFormula α,
      () ∈ evalSubset (fun x ↦ Set.ofPred (fun _ : Unit ↦ w ∈ v x)) φ ↔
        w ∈ evalSubset v φ
  | .var _ => Iff.rfl
  | .sup φ ψ => by
    simp [mem_evalSubset_iff_unit v w φ, mem_evalSubset_iff_unit v w ψ]
  | .inf φ ψ => by
    simp [mem_evalSubset_iff_unit v w φ, mem_evalSubset_iff_unit v w ψ]
  | .imp φ ψ => by
    simp [mem_evalSubset_iff_unit v w φ, mem_evalSubset_iff_unit v w ψ]

/-- Every subset tautology evaluates to `Set.univ` over an arbitrary universe `W : Type*`,
proved by pointwise reduction to `Unit`. -/
theorem evalSubset_eq_univ_of_isSubsetTautology {α W : Type*}
    {φ : LogicFormula α} (hφ : IsSubsetTautology φ) (v : α → Set W) :
    evalSubset v φ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro w
  rw [← mem_evalSubset_iff_unit v w φ,
    hφ Unit (fun x ↦ Set.ofPred (fun _ : Unit ↦ w ∈ v x))]
  exact Set.mem_univ ()

/-- A formula `φ` is a partition tautology if it evaluates to `discrete U` under every valuation on
every nontrivial universe `U : Type`. -/
def IsPartitionTautology {α : Type*} (φ : LogicFormula α) : Prop :=
  ∀ (U : Type) [Nontrivial U] (v : α → Partitions U), evalPartition v φ = discrete U

private def evalBool {α : Type*} (b : α → Bool) : LogicFormula α → Bool
  | .var x => b x
  | .sup φ ψ => evalBool b φ || evalBool b ψ
  | .inf φ ψ => evalBool b φ && evalBool b ψ
  | .imp φ ψ => !(evalBool b φ) || evalBool b ψ

private theorem evalPartition_bool_cond {α : Type*} (b : α → Bool) :
    ∀ φ : LogicFormula α,
      evalPartition (fun x ↦ cond (b x) (discrete Bool) (indiscrete Bool)) φ =
        cond (evalBool b φ) (discrete Bool) (indiscrete Bool)
  | .var _ => rfl
  | .sup φ ψ => by
    simp only [evalPartition_sup, evalBool, evalPartition_bool_cond b φ,
      evalPartition_bool_cond b ψ]
    cases evalBool b φ <;> cases evalBool b ψ
    · exact indiscrete_blocksJoin (indiscrete Bool)
    · exact indiscrete_blocksJoin (discrete Bool)
    · exact blocksJoin_indiscrete (discrete Bool)
    · exact blocksJoin_discrete (discrete Bool)
  | .inf φ ψ => by
    simp only [evalPartition_inf, evalBool, evalPartition_bool_cond b φ,
      evalPartition_bool_cond b ψ]
    cases evalBool b φ <;> cases evalBool b ψ
    · exact blocksMeet_indiscrete (indiscrete Bool)
    · exact indiscrete_blocksMeet (discrete Bool)
    · exact blocksMeet_indiscrete (discrete Bool)
    · exact blocksMeet_self (discrete Bool)
  | .imp φ ψ => by
    simp only [evalPartition_imp, evalBool, evalPartition_bool_cond b φ,
      evalPartition_bool_cond b ψ]
    cases evalBool b φ <;> cases evalBool b ψ
    · exact blocksImp_eq_discrete_iff.mpr (indiscrete_refines _)
    · exact blocksImp_eq_discrete_iff.mpr (indiscrete_refines _)
    · exact discrete_blocksImp (indiscrete Bool)
    · exact blocksImp_self (discrete Bool)

private theorem evalBool_eq_true_iff_mem_evalSubset {α W : Type*} (v : α → Set W) (w : W)
    [∀ x, Decidable (w ∈ v x)] :
    ∀ φ : LogicFormula α,
      evalBool (fun x ↦ decide (w ∈ v x)) φ = true ↔ w ∈ evalSubset v φ
  | .var x => by simp [evalBool]
  | .sup φ ψ => by
    simp [evalBool, evalBool_eq_true_iff_mem_evalSubset v w φ,
      evalBool_eq_true_iff_mem_evalSubset v w ψ]
  | .inf φ ψ => by
    simp [evalBool, evalBool_eq_true_iff_mem_evalSubset v w φ,
      evalBool_eq_true_iff_mem_evalSubset v w ψ]
  | .imp φ ψ => by
    rw [evalBool, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      evalBool_eq_true_iff_mem_evalSubset v w φ,
      evalBool_eq_true_iff_mem_evalSubset v w ψ]
    rfl

/-- Every partition tautology is a subset tautology, witnessed by the two-element partition
subalgebra `{indiscrete Bool, discrete Bool}` on `Bool`. -/
theorem isSubsetTautology_of_isPartitionTautology {α : Type*} {φ : LogicFormula α}
    (hφ : IsPartitionTautology φ) : IsSubsetTautology φ := by
  classical
  intro U _ v
  rw [Set.eq_univ_iff_forall]
  intro w
  let b : α → Bool := fun x ↦ decide (w ∈ v x)
  have heval := hφ Bool (fun x ↦ cond (b x) (discrete Bool) (indiscrete Bool))
  rw [evalPartition_bool_cond b φ] at heval
  by_contra hnot
  have hfalse : evalBool b φ = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    exact hnot ((evalBool_eq_true_iff_mem_evalSubset v w φ).mp htrue)
  rw [hfalse] at heval
  exact discrete_ne_indiscrete heval.symm

/-- Modus ponens formula `(σ ∧ (σ ⇒ π)) ⇒ π`. -/
def modusPonensFormula : LogicFormula (Fin 2) :=
  .imp (.inf (.var 0) (.imp (.var 0) (.var 1))) (.var 1)

/-- Partition-algebra modus ponens holds over every universe `U : Type*`:
`blocksMeet σ (blocksImp σ π)` refines `π`, so `(σ ∧ (σ ⇒ π)) ⇒ π = discrete U`. -/
theorem blocksImp_blocksMeet_blocksImp {U : Type*} (σ π : Partitions U) :
    blocksImp (blocksMeet σ (blocksImp σ π)) π = discrete U := by
  rw [blocksImp_eq_discrete_iff]
  intro B hB
  by_cases hsub : ∃ C ∈ σ.toSet, B ⊆ C
  · obtain ⟨C, hC, hBC⟩ := hsub
    obtain ⟨M, hM, hCM⟩ := blocksMeet_refines_left σ (blocksImp σ π) C hC
    exact ⟨M, hM, hBC.trans hCM⟩
  · have hB_imp : B ∈ (blocksImp σ π).toSet :=
      (mem_toSet_blocksImp_iff σ π).mpr ⟨B, hB, Or.inr ⟨hsub, rfl⟩⟩
    exact blocksMeet_refines_right σ (blocksImp σ π) B hB_imp

/-- Modus ponens is a partition tautology. -/
theorem isPartitionTautology_modusPonens : IsPartitionTautology modusPonensFormula := by
  intro U _ v
  exact blocksImp_blocksMeet_blocksImp (v 0) (v 1)

/-- Modus ponens is a subset tautology. -/
theorem isSubsetTautology_modusPonens : IsSubsetTautology modusPonensFormula :=
  isSubsetTautology_of_isPartitionTautology isPartitionTautology_modusPonens

/-- Peirce's law `(((σ ⇒ π) ⇒ σ) ⇒ σ)`. -/
def peirceFormula : LogicFormula (Fin 2) :=
  .imp (.imp (.imp (.var 0) (.var 1)) (.var 0)) (.var 0)

/-- Peirce's law is a subset tautology. -/
theorem isSubsetTautology_peirceFormula : IsSubsetTautology peirceFormula := by
  intro U _ v
  ext u
  simp only [peirceFormula, evalSubset_imp, evalSubset_var, Set.mem_union, Set.mem_compl_iff,
    Set.mem_univ, iff_true]
  by_cases h0 : u ∈ v 0 <;> simp [h0]

/-- Accumulation formula `σ ⇒ (π ⇒ (σ ∧ π))`. -/
def accumulationFormula : LogicFormula (Fin 2) :=
  .imp (.var 0) (.imp (.var 1) (.inf (.var 0) (.var 1)))

/-- Accumulation is a subset tautology. -/
theorem isSubsetTautology_accumulationFormula : IsSubsetTautology accumulationFormula := by
  intro U _ v
  ext u
  simp only [accumulationFormula, evalSubset_imp, evalSubset_inf, evalSubset_var, Set.mem_union,
    Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_univ, iff_true]
  by_cases h0 : u ∈ v 0 <;> by_cases h1 : u ∈ v 1 <;> simp [h0, h1]

/-- Distributivity formula `((π ∨ σ) ∧ (π ∨ τ)) ⇒ (π ∨ (σ ∧ τ))`. -/
def distributivityFormula : LogicFormula (Fin 3) :=
  .imp (.inf (.sup (.var 0) (.var 1)) (.sup (.var 0) (.var 2)))
    (.sup (.var 0) (.inf (.var 1) (.var 2)))

/-- Distributivity is a subset tautology. -/
theorem isSubsetTautology_distributivityFormula : IsSubsetTautology distributivityFormula := by
  intro U _ v
  ext u
  simp only [distributivityFormula, evalSubset_imp, evalSubset_inf, evalSubset_sup, evalSubset_var,
    Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_univ, iff_true]
  by_cases h0 : u ∈ v 0 <;> by_cases h1 : u ∈ v 1 <;> by_cases h2 : u ∈ v 2 <;> simp [h0, h1, h2]

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ => absurd h (by omega)

private def kerBoolPartition {U : Type*} (p : U → Bool) : Partitions U :=
  Setoid.Partition.orderIso U (Setoid.ker p)

private theorem mem_indit_kerBoolPartition_iff {U : Type*} (p : U → Bool) {u v : U} :
    (u, v) ∈ indit (kerBoolPartition p) ↔ p u = p v := by
  change (∃ B ∈ (Setoid.ker p).classes, u ∈ B ∧ v ∈ B) ↔ p u = p v
  exact (Setoid.rel_iff_exists_classes (Setoid.ker p)).symm

private theorem blocksImp_indiscrete_of_ne {U : Type*} [Nonempty U] {τ : Partitions U}
    (hne : τ ≠ indiscrete U) : blocksImp τ (indiscrete U) = indiscrete U := by
  rw [Partitions.ext_iff]
  ext S
  rw [mem_toSet_blocksImp_iff, toSet_indiscrete]
  constructor
  · rintro ⟨B, rfl, ⟨hsub, _⟩ | ⟨_, rfl⟩⟩
    · exfalso
      have href : Refines τ (indiscrete U) := by
        intro A hA
        rw [toSet_indiscrete] at hA
        obtain rfl : A = Set.univ := hA
        exact hsub
      exact hne (refines_indiscrete_iff.mp href)
    · rfl
  · rintro rfl
    refine ⟨Set.univ, rfl, Or.inr ⟨fun hsub ↦ ?_, rfl⟩⟩
    have href : Refines τ (indiscrete U) := by
      intro A hA
      rw [toSet_indiscrete] at hA
      obtain rfl : A = Set.univ := hA
      exact hsub
    exact hne (refines_indiscrete_iff.mp href)

private theorem eq_indiscrete_fin3_of_indit {τ : Partitions (Fin 3)}
    (h01 : (0, 1) ∈ indit τ) (h12 : (1, 2) ∈ indit τ) :
    τ = indiscrete (Fin 3) := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  have h0u : ∀ x : Fin 3, (0, x) ∈ indit τ :=
    fin3_cases (refl_mem_indit τ 0) h01 (mem_indit_trans h01 h12)
  have huv : (u, v) ∈ indit τ := mem_indit_trans (mem_indit_symm (h0u u)) (h0u v)
  simp only [mem_indit_indiscrete, iff_true]
  exact huv

/-- Peirce's law is not a partition tautology, witnessed on `Fin 3` by `σ = {{0, 1}, {2}}` and
`π = indiscrete (Fin 3)`. -/
theorem not_isPartitionTautology_peirceFormula : ¬ IsPartitionTautology peirceFormula := by
  intro h
  let σ : Partitions (Fin 3) := kerBoolPartition (fun x ↦ decide (x = 2))
  let v : Fin 2 → Partitions (Fin 3)
    | ⟨0, _⟩ => σ
    | ⟨1, _⟩ => indiscrete (Fin 3)
  have hσ_ne_indiscrete : σ ≠ indiscrete (Fin 3) := by
    intro heq
    have h02 : (0, 2) ∈ indit σ := heq ▸ mem_indit_indiscrete 0 2
    rw [mem_indit_kerBoolPartition_iff] at h02
    exact absurd h02 (by decide)
  have hσ_ne_discrete : σ ≠ discrete (Fin 3) := by
    intro heq
    have h01 : (0, 1) ∈ indit σ :=
      (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 2))).mpr (by decide)
    rw [heq, mem_indit_discrete_iff] at h01
    exact absurd h01 (by decide)
  have heval := h (Fin 3) v
  simp only [peirceFormula, evalPartition_imp, evalPartition_var, v,
    blocksImp_indiscrete_of_ne hσ_ne_indiscrete,
    blocksImp_eq_discrete_iff.mpr (indiscrete_refines σ), discrete_blocksImp] at heval
  exact hσ_ne_discrete heval

/-- Accumulation is not a partition tautology, witnessed on `Fin 3` by `σ = {{0, 1}, {2}}` and
`π = {{0}, {1, 2}}`. -/
theorem not_isPartitionTautology_accumulationFormula :
    ¬ IsPartitionTautology accumulationFormula := by
  intro h
  let σ : Partitions (Fin 3) := kerBoolPartition (fun x ↦ decide (x = 2))
  let π : Partitions (Fin 3) := kerBoolPartition (fun x ↦ decide (x = 0))
  let v : Fin 2 → Partitions (Fin 3)
    | ⟨0, _⟩ => σ
    | ⟨1, _⟩ => π
  have hσ_ne_indiscrete : σ ≠ indiscrete (Fin 3) := by
    intro heq
    have h02 : (0, 2) ∈ indit σ := heq ▸ mem_indit_indiscrete 0 2
    rw [mem_indit_kerBoolPartition_iff] at h02
    exact absurd h02 (by decide)
  have hπ_ne_indiscrete : π ≠ indiscrete (Fin 3) := by
    intro heq
    have h01 : (0, 1) ∈ indit π := heq ▸ mem_indit_indiscrete 0 1
    rw [mem_indit_kerBoolPartition_iff] at h01
    exact absurd h01 (by decide)
  have hmeet : blocksMeet σ π = indiscrete (Fin 3) := by
    refine eq_indiscrete_fin3_of_indit ?_ ?_
    · exact refines_iff_indit_le.mp (blocksMeet_refines_left σ π) <|
        (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 2))).mpr (by decide)
    · exact refines_iff_indit_le.mp (blocksMeet_refines_right σ π) <|
        (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 0))).mpr (by decide)
  have heval := h (Fin 3) v
  simp only [accumulationFormula, evalPartition_imp, evalPartition_inf, evalPartition_var, v,
    hmeet, blocksImp_indiscrete_of_ne hπ_ne_indiscrete,
    blocksImp_indiscrete_of_ne hσ_ne_indiscrete] at heval
  exact discrete_ne_indiscrete heval.symm

/-- Distributivity is not a partition tautology, witnessed on `Fin 3` by the three-atom diamond
`π = {{0, 1}, {2}}`, `σ = {{0, 2}, {1}}`, and `τ = {{1, 2}, {0}}`. -/
theorem not_isPartitionTautology_distributivityFormula :
    ¬ IsPartitionTautology distributivityFormula := by
  intro h
  let π : Partitions (Fin 3) := kerBoolPartition (fun x ↦ decide (x = 2))
  let σ : Partitions (Fin 3) := kerBoolPartition (fun x ↦ decide (x = 1))
  let τ : Partitions (Fin 3) := kerBoolPartition (fun x ↦ decide (x = 0))
  let v : Fin 3 → Partitions (Fin 3)
    | ⟨0, _⟩ => π
    | ⟨1, _⟩ => σ
    | ⟨2, _⟩ => τ
  have hπ_ne_discrete : π ≠ discrete (Fin 3) := by
    intro heq
    have h01 : (0, 1) ∈ indit π :=
      (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 2))).mpr (by decide)
    rw [heq, mem_indit_discrete_iff] at h01
    exact absurd h01 (by decide)
  have hjoin_πσ : blocksJoin π σ = discrete (Fin 3) := by
    rw [← indit_inj]
    ext ⟨u, v'⟩
    rw [mem_indit_blocksJoin_iff, mem_indit_discrete_iff]
    simp only [π, σ, mem_indit_kerBoolPartition_iff]
    revert u v'
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> decide
  have hjoin_πτ : blocksJoin π τ = discrete (Fin 3) := by
    rw [← indit_inj]
    ext ⟨u, v'⟩
    rw [mem_indit_blocksJoin_iff, mem_indit_discrete_iff]
    simp only [π, τ, mem_indit_kerBoolPartition_iff]
    revert u v'
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> decide
  have hmeet_στ : blocksMeet σ τ = indiscrete (Fin 3) := by
    refine eq_indiscrete_fin3_of_indit ?_ ?_
    · have h02 : (0, 2) ∈ indit (blocksMeet σ τ) :=
        refines_iff_indit_le.mp (blocksMeet_refines_left σ τ) <|
          (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 1))).mpr (by decide)
      have h21 : (2, 1) ∈ indit (blocksMeet σ τ) :=
        refines_iff_indit_le.mp (blocksMeet_refines_right σ τ) <|
          (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 0))).mpr (by decide)
      exact mem_indit_trans h02 h21
    · exact mem_indit_symm <| refines_iff_indit_le.mp (blocksMeet_refines_right σ τ) <|
        (mem_indit_kerBoolPartition_iff (fun x : Fin 3 ↦ decide (x = 0))).mpr (by decide)
  have heval := h (Fin 3) v
  simp only [distributivityFormula, evalPartition_imp, evalPartition_inf, evalPartition_sup,
    evalPartition_var, v, hjoin_πσ, hjoin_πτ, blocksMeet_self, hmeet_στ,
    blocksJoin_indiscrete, discrete_blocksImp] at heval
  exact hπ_ne_discrete heval

end PartitionLogic

section GraphImplication

variable {U : Type*}

/-- The implication graph `G(σ ⇒ π)` on `U`: distinct vertices `u` and `v` are adjacent when
`(u, v) ∈ σ.dit` and `(u, v) ∈ π.indit` (corresponding to truth value `F` in the implication truth
table). -/
def impGraph (σ π : Partitions U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (u, v) ∈ dit σ ∧ (u, v) ∈ indit π
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, mem_dit_symm h.2.1, mem_indit_symm h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `Papers.arxiv_1906_04539.impGraph`. -/
@[simp]
theorem impGraph_adj_iff (σ π : Partitions U) {u v : U} :
    (impGraph σ π).Adj u v ↔ u ≠ v ∧ (u, v) ∈ dit σ ∧ (u, v) ∈ indit π :=
  Iff.rfl

/-- If a block `B ∈ π.toSet` is not contained in any block of `σ`, then any two elements of `B` lie
in the same connected component of `impGraph σ π`. -/
theorem reachable_impGraph_of_mem_of_not_exists_subset {σ π : Partitions U} {B : Set U}
    (hB : B ∈ π.toSet) (hnsub : ¬ ∃ C ∈ σ.toSet, B ⊆ C) {u v : U}
    (hu : u ∈ B) (hv : v ∈ B) :
    (impGraph σ π).Reachable u v := by
  obtain rfl | huv := eq_or_ne u v
  · exact SimpleGraph.Reachable.refl u
  · by_cases hdit : (u, v) ∈ dit σ
    · exact SimpleGraph.Adj.reachable ⟨huv, hdit, ⟨B, hB, hu, hv⟩⟩
    · rw [mem_dit_iff, not_not] at hdit
      have hCsub : ¬ (B ⊆ blockOf σ u) :=
        fun hsub ↦ hnsub ⟨blockOf σ u, blockOf_mem_toSet σ u, hsub⟩
      rw [Set.not_subset] at hCsub
      obtain ⟨w, hwB, hwC⟩ := hCsub
      have hw_indit : (u, w) ∉ (indit σ) := by
        simpa [mem_blockOf_iff] using hwC
      have hwu_ne : u ≠ w := by
        rintro rfl
        exact hw_indit (refl_mem_indit σ u)
      have hwv_dit : (w, v) ∈ dit σ := by
        intro hwv
        exact hw_indit (mem_indit_trans hdit (mem_indit_symm hwv))
      have hwv_ne : w ≠ v := by
        rintro rfl
        exact hwv_dit (refl_mem_indit σ w)
      have hadj1 : (impGraph σ π).Adj u w :=
        ⟨hwu_ne, hw_indit, ⟨B, hB, hu, hwB⟩⟩
      have hadj2 : (impGraph σ π).Adj w v :=
        ⟨hwv_ne, hwv_dit, ⟨B, hB, hwB, hv⟩⟩
      exact hadj1.reachable.trans hadj2.reachable

/-- If a block `B ∈ π.toSet` is contained in some block of `σ`, then no element `u ∈ B` is
adjacent to any vertex in `impGraph σ π`. -/
theorem not_adj_impGraph_of_mem_of_exists_subset {σ π : Partitions U} {B : Set U}
    (hB : B ∈ π.toSet) (hsub : ∃ C ∈ σ.toSet, B ⊆ C) {u : U} (hu : u ∈ B) (v : U) :
    ¬ (impGraph σ π).Adj u v := by
  rintro ⟨_, hdit, B', hB', hu', hv'⟩
  obtain ⟨C, hC, hBC⟩ := hsub
  have hEq : B' = B := by
    rw [← blockOf_eq_of_mem hB' hu', ← blockOf_eq_of_mem hB hu]
  subst hEq
  exact hdit ⟨C, hC, hBC hu, hBC hv'⟩

/-- The connected components of `impGraph σ π` reproduce the set-of-blocks implication
`blocksImp σ π`. -/
theorem graphImp_eq_blocksImp (σ π : Partitions U) :
    toPartition (impGraph σ π) = blocksImp σ π := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_toPartition_iff, mem_indit_blocksImp_iff]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons x y z hadj _ ih =>
      have hxy : (x, y) ∈ indit (blocksImp σ π) := by
        rw [mem_indit_blocksImp_iff]
        obtain ⟨B, hB, hxB, hyB⟩ := (impGraph_adj_iff σ π).mp hadj |>.2.2
        refine Or.inr ⟨B, hB, hxB, hyB, fun hsub ↦ ?_⟩
        exact not_adj_impGraph_of_mem_of_exists_subset hB hsub hxB y hadj
      exact (mem_indit_blocksImp_iff σ π).mp <|
        mem_indit_trans hxy ((mem_indit_blocksImp_iff σ π).mpr ih)
  · rintro (rfl | ⟨B, hB, huB, hvB, hnsub⟩)
    · exact SimpleGraph.Reachable.refl u
    · exact reachable_impGraph_of_mem_of_not_exists_subset hB hnsub huB hvB

end GraphImplication

section Example1

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => absurd h (by omega)

/-- The partition `{{0}, {1, 2, 3}}` on `Fin 4`. -/
def exampleSigma : Partitions (Fin 4) :=
  Setoid.Partition.orderIso (Fin 4) (Setoid.ker (fun x : Fin 4 ↦ decide (x = 0)))

/-- The partition `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def examplePi : Partitions (Fin 4) :=
  Setoid.Partition.orderIso (Fin 4) (Setoid.ker (fun x : Fin 4 ↦ decide (x.val < 2)))

private theorem exampleSigma_toSet :
    exampleSigma.toSet = { ({0} : Set (Fin 4)), {1, 2, 3} } := by
  ext B
  change B ∈ (Setoid.ker (fun x : Fin 4 ↦ decide (x = 0))).classes ↔
    B = {0} ∨ B = {1, 2, 3}
  constructor
  · rintro ⟨y, rfl⟩
    revert y
    refine fin4_cases (Or.inl ?_) (Or.inr ?_) (Or.inr ?_) (Or.inr ?_) <;>
      · ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        change (decide (x = 0) = decide (_ = 0)) ↔ _
        revert x
        refine fin4_cases (by decide) (by decide) (by decide) (by decide)
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      change _ ↔ decide (x = 0) = decide ((0 : Fin 4) = 0)
      revert x
      refine fin4_cases (by decide) (by decide) (by decide) (by decide)
    · refine ⟨1, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      change _ ↔ decide (x = 0) = decide ((1 : Fin 4) = 0)
      revert x
      refine fin4_cases (by decide) (by decide) (by decide) (by decide)

private theorem examplePi_toSet :
    examplePi.toSet = { ({0, 1} : Set (Fin 4)), {2, 3} } := by
  ext B
  change B ∈ (Setoid.ker (fun x : Fin 4 ↦ decide (x.val < 2))).classes ↔
    B = {0, 1} ∨ B = {2, 3}
  constructor
  · rintro ⟨y, rfl⟩
    revert y
    refine fin4_cases (Or.inl ?_) (Or.inl ?_) (Or.inr ?_) (Or.inr ?_) <;>
      · ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        change (decide (x.val < 2) = decide ((_ : Fin 4).val < 2)) ↔ _
        revert x
        refine fin4_cases (by decide) (by decide) (by decide) (by decide)
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      change _ ↔ decide (x.val < 2) = decide ((0 : Fin 4).val < 2)
      revert x
      refine fin4_cases (by decide) (by decide) (by decide) (by decide)
    · refine ⟨2, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      change _ ↔ decide (x.val < 2) = decide ((2 : Fin 4).val < 2)
      revert x
      refine fin4_cases (by decide) (by decide) (by decide) (by decide)

/-- The set-of-blocks implication `blocksImp exampleSigma examplePi` on `Fin 4` has blocks
`{{0, 1}, {2}, {3}}`. -/
theorem toSet_blocksImp_exampleSigma_examplePi :
    (blocksImp exampleSigma examplePi).toSet = { ({0, 1} : Set (Fin 4)), {2}, {3} } := by
  have h01_nsub : ¬ ∃ C ∈ exampleSigma.toSet, ({0, 1} : Set (Fin 4)) ⊆ C := by
    rw [exampleSigma_toSet]
    rintro ⟨C, rfl | rfl, hsub⟩
    · have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := hsub (by decide)
      exact absurd h1 (by decide)
    · have h0 : (0 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4)) := hsub (by decide)
      exact absurd h0 (by decide)
  have h23_sub : ∃ C ∈ exampleSigma.toSet, ({2, 3} : Set (Fin 4)) ⊆ C := by
    rw [exampleSigma_toSet]
    refine ⟨{1, 2, 3}, Or.inr rfl, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  ext S
  rw [mem_toSet_blocksImp_iff, examplePi_toSet]
  constructor
  · rintro ⟨B, rfl | rfl, ⟨hsub, _⟩ | ⟨hnsub, rfl⟩⟩
    · exact absurd hsub h01_nsub
    · simp
    · obtain ⟨u, hu, rfl⟩ := ‹∃ u ∈ ({2, 3} : Set (Fin 4)), S = {u}›
      rcases hu with rfl | rfl
      · simp
      · simp
    · exact absurd h23_sub hnsub
  · rintro (rfl | rfl | rfl)
    · exact ⟨{0, 1}, Or.inl rfl, Or.inr ⟨h01_nsub, rfl⟩⟩
    · exact ⟨{2, 3}, Or.inr rfl, Or.inl ⟨h23_sub, 2, by simp, rfl⟩⟩
    · exact ⟨{2, 3}, Or.inr rfl, Or.inl ⟨h23_sub, 3, by simp, rfl⟩⟩

private theorem mem_indit_exampleSigma_iff {u v : Fin 4} :
    (u, v) ∈ indit exampleSigma ↔ decide (u = 0) = decide (v = 0) :=
  (Setoid.rel_iff_exists_classes (Setoid.ker (fun x : Fin 4 ↦ decide (x = 0)))).symm

private theorem mem_indit_examplePi_iff {u v : Fin 4} :
    (u, v) ∈ indit examplePi ↔ decide (u.val < 2) = decide (v.val < 2) :=
  (Setoid.rel_iff_exists_classes (Setoid.ker (fun x : Fin 4 ↦ decide (x.val < 2)))).symm

/-- In the implication graph `impGraph exampleSigma examplePi` on `Fin 4`, the sole undirected edge
connects `0` and `1`. -/
theorem impGraph_exampleSigma_examplePi_adj_iff (u v : Fin 4) :
    (impGraph exampleSigma examplePi).Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [impGraph_adj_iff, mem_dit_iff, mem_indit_exampleSigma_iff, mem_indit_examplePi_iff]
  revert u v
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> decide

/-- On the four-element example (`exampleSigma`, `examplePi`), the connected-component partition of
`impGraph` coincides with `blocksImp`. -/
theorem graphImp_exampleSigma_examplePi :
    toPartition (impGraph exampleSigma examplePi) = blocksImp exampleSigma examplePi :=
  graphImp_eq_blocksImp exampleSigma examplePi

end Example1

end Papers.arxiv_1906_04539
