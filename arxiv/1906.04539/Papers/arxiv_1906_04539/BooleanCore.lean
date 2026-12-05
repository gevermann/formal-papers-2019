module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Ellerman, "A Graph-theoretic Method to Define any Boolean Operation on Partitions",
arXiv:1906.04539v1, https://arxiv.org/abs/1906.04539 (DOI: 10.26493/2590-9770.1259.9d5). Original
paper copyright (c) 2019 David Ellerman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Order.Heyting.Hom
public import Papers.arxiv_1906_04539.PartitionImplication

/-!
# The Boolean Core of `[π, 1]` and Corelation Representation of Powersets

This module formalizes the Boolean core of an upper segment `[π, 1]` and the corelation
representation of powerset Boolean algebras from Section 4 of David Ellerman, *A Graph-theoretic
Method to Define any Boolean Operation on Partitions* (`arXiv:1906.04539v1`), working over an
arbitrary universe `U : Type*` without finiteness or decidability assumptions.

## Main declarations

* `Papers.arxiv_1906_04539.BooleanCore`: the set `{τ | ∃ σ, blocksImp σ π = τ}` of partitions of the
  form `σ ⇒ π` in the upper segment `[π, 1]`.
* `Papers.arxiv_1906_04539.BooleanCoreElem`: the subtype `↥(BooleanCore π)` equipped with the
  refinement order (`le_booleanCoreElem_iff`) and canonical `BooleanAlgebra` instance
  (`instBooleanAlgebraBooleanCoreElem`), with `sup := blocksJoin`, `inf := blocksMeet`,
  `top := discrete U`, `bot := π`, `compl := (blocksImp · π)`, and `himp := blocksImp`.
* `Papers.arxiv_1906_04539.mem_booleanCore_iff`: structural characterization showing that
  `τ ∈ BooleanCore π` if and only if `π.Refines τ` and every block of `π` either remains whole in
  `τ` or is discretized into singletons in `τ`.
* `Papers.arxiv_1906_04539.booleanCoreOrderIso`: the canonical order isomorphism between
  `BooleanCoreElem π` and `Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }`, preserving all
  Boolean algebra operations.
* `Papers.arxiv_1906_04539.corelationPartitionSet`,
  `Papers.arxiv_1906_04539.corelationPartition`: the corelation partition on `U ⊕ U` representing a
  subset `S : Set U`, whose nonsingleton blocks are `{Sum.inl u, Sum.inr u}` for `u ∉ S`.
* `Papers.arxiv_1906_04539.range_corelationPartition_eq_booleanCore`,
  `Papers.arxiv_1906_04539.corelationOrderIso`: the canonical representation of `℘(U)` as the
  Boolean core of `[corelationPartition ∅, 1]` on `U ⊕ U`, preserving `∪`, `∩`, `ᶜ`, `⇨`,
  `Set.univ`, and `∅`.
* `Papers.arxiv_1906_04539.evalPartition_corelationPartition`,
  `Papers.arxiv_1906_04539.isSubsetTautology_of_isPartitionTautology_via_corelation`: Ellerman's
  corelation proof that every partition tautology is a subset tautology.

## Source correspondence

* Section 4 (`PortorozPaper.tex`, lines 461–470, `arXiv:1906.04539v1`): the Boolean core
  `Papers.arxiv_1906_04539.BooleanCore` of `[π, 1]`, closure under `blocksJoin`, `blocksMeet`, and
  `blocksImp`, the `BooleanAlgebra (BooleanCoreElem π)` structure, double-negation identity
  `blocksImp_blocksImp_blocksImp`, and `Papers.arxiv_1906_04539.booleanCoreOrderIso`.
* Section 4 (`PortorozPaper.tex`, lines 472–492, `arXiv:1906.04539v1`): corelations
  `Papers.arxiv_1906_04539.corelationPartition`, preservation of Boolean operations
  (`corelationPartition_union`, `corelationPartition_inter`, `corelationPartition_imp`,
  `corelationPartition_compl`, `corelationPartition_univ`, `corelationPartition_empty`), the
  boundary identities `blocksImp_discrete_corelationPartition_empty` and
  `blocksImp_corelationPartition_empty_self`, and the powerset representation theorem
  `Papers.arxiv_1906_04539.corelationOrderIso`.
* Section 4 (`PortorozPaper.tex`, lines 305–306, `arXiv:1906.04539v1`): Ellerman's corelation proof
  that every partition tautology is a subset tautology
  (`Papers.arxiv_1906_04539.evalPartition_corelationPartition`,
  `Papers.arxiv_1906_04539.isSubsetTautology_of_isPartitionTautology_via_corelation`).
-/

@[expose] public section

namespace Papers.arxiv_1906_04539

open Setoid (Partitions)

section BooleanCore

variable {U : Type*}

/-- The Boolean core of the upper segment `[π, 1]`: the set of all partitions of the form
`blocksImp σ π` for `σ : Partitions U`. -/
def BooleanCore (π : Partitions U) : Set (Partitions U) :=
  Set.range (fun σ ↦ blocksImp σ π)

/-- Definitional unfolding of `Papers.arxiv_1906_04539.BooleanCore`. -/
theorem booleanCore_def (π : Partitions U) :
    BooleanCore π = Set.range (fun σ ↦ blocksImp σ π) :=
  rfl

/-- A partition `τ` belongs to `BooleanCore π` if and only if `τ = blocksImp σ π` for some
`σ : Partitions U`. -/
theorem mem_booleanCore_iff_exists {π τ : Partitions U} :
    τ ∈ BooleanCore π ↔ ∃ σ : Partitions U, blocksImp σ π = τ :=
  Iff.rfl

private theorem blocksImp_blocksImp_eq_of_structure {π τ : Partitions U}
    (href : Refines π τ)
    (hstruct : ∀ B ∈ π.toSet, B ∈ τ.toSet ∨ ∀ u ∈ B, {u} ∈ τ.toSet) :
    blocksImp (blocksImp τ π) π = τ := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_blocksImp_iff]
  constructor
  · rintro (rfl | ⟨B, hB, huB, hvB, hnsub⟩)
    · exact refl_mem_indit τ u
    · obtain rfl | hne := eq_or_ne u v
      · exact refl_mem_indit τ u
      · rcases hstruct B hB with hBτ | hsing
        · exact ⟨B, hBτ, huB, hvB⟩
        · exfalso
          apply hnsub
          refine ⟨B, (mem_toSet_blocksImp_iff τ π).mpr ⟨B, hB, Or.inr ⟨?_, rfl⟩⟩, le_rfl⟩
          rintro ⟨D, hDτ, hBD⟩
          have hDeq : D = {u} := Setoid.eq_of_mem_eqv_class τ.isPartition.2 hDτ (hBD huB)
            (hsing u huB) rfl
          have hvu : v = u := by simpa [hDeq] using hBD hvB
          exact hne hvu.symm
  · intro huv
    obtain rfl | hne := eq_or_ne u v
    · exact Or.inl rfl
    · obtain ⟨D, hDτ, huD, hvD⟩ := huv
      obtain ⟨B, hB, hDB⟩ := href D hDτ
      refine Or.inr ⟨B, hB, hDB huD, hDB hvD, ?_⟩
      rcases hstruct B hB with hBτ | hsing
      · rintro ⟨C, hC, hBC⟩
        rw [mem_toSet_blocksImp_iff] at hC
        rcases hC with ⟨B', hB', ⟨_, w, _, rfl⟩ | ⟨hnsub', rfl⟩⟩
        · exact hne ((hBC (hDB huD)).trans (hBC (hDB hvD)).symm)
        · have hBeq : B = C := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB (hDB huD)
            hB' (hBC (hDB huD))
          exact hnsub' ⟨B, hBτ, hBeq ▸ le_rfl⟩
      · exfalso
        have hDeq : D = {u} := Setoid.eq_of_mem_eqv_class τ.isPartition.2 hDτ huD
          (hsing u (hDB huD)) rfl
        rw [hDeq] at hvD
        exact hne hvD.symm

/-- Structural characterization of `BooleanCore π`: a partition `τ` belongs to `BooleanCore π` if
and only if `π.Refines τ` and every block `B ∈ π.toSet` either remains a block of `τ` or is
completely discretized into singletons in `τ`. -/
theorem mem_booleanCore_iff {π τ : Partitions U} :
    τ ∈ BooleanCore π ↔
      Refines π τ ∧ ∀ B ∈ π.toSet, B ∈ τ.toSet ∨ ∀ u ∈ B, {u} ∈ τ.toSet := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨refines_blocksImp_right σ π, fun B hB ↦ ?_⟩
    by_cases hsub : ∃ C ∈ σ.toSet, B ⊆ C
    · right
      intro u huB
      exact (mem_toSet_blocksImp_iff σ π).mpr ⟨B, hB, Or.inl ⟨hsub, u, huB, rfl⟩⟩
    · left
      exact (mem_toSet_blocksImp_iff σ π).mpr ⟨B, hB, Or.inr ⟨hsub, rfl⟩⟩
  · rintro ⟨href, hstruct⟩
    exact ⟨blocksImp τ π, blocksImp_blocksImp_eq_of_structure href hstruct⟩

/-- The base partition `π` belongs to its own Boolean core `BooleanCore π`. -/
@[simp]
theorem self_mem_booleanCore (π : Partitions U) : π ∈ BooleanCore π :=
  ⟨discrete U, discrete_blocksImp π⟩

/-- The discrete partition `discrete U` belongs to `BooleanCore π` for every `π`. -/
@[simp]
theorem discrete_mem_booleanCore (π : Partitions U) : discrete U ∈ BooleanCore π :=
  ⟨π, blocksImp_self π⟩

/-- `BooleanCore π` is closed under `blocksJoin`. -/
theorem blocksJoin_mem_booleanCore {π a b : Partitions U}
    (ha : a ∈ BooleanCore π) (hb : b ∈ BooleanCore π) :
    blocksJoin a b ∈ BooleanCore π := by
  rw [mem_booleanCore_iff] at ha hb ⊢
  refine ⟨refines_trans ha.1 (refines_blocksJoin_left a b), fun B hB ↦ ?_⟩
  by_cases hBa : B ∈ a.toSet
  · by_cases hBb : B ∈ b.toSet
    · left
      exact (mem_toSet_blocksJoin_iff a b).mpr
        ⟨B, hBa, B, hBb, (Set.inter_self B).symm, Setoid.nonempty_of_mem_partition π.isPartition hB⟩
    · right
      rcases hb.2 B hB with hB' | hsing
      · exact absurd hB' hBb
      · intro u huB
        have hinter : ({u} : Set U) = B ∩ {u} := by
          ext x
          exact ⟨fun hxu ↦ ⟨hxu ▸ huB, hxu⟩, fun h ↦ h.2⟩
        exact (mem_toSet_blocksJoin_iff a b).mpr
          ⟨B, hBa, {u}, hsing u huB, hinter, ⟨u, rfl⟩⟩
  · right
    rcases ha.2 B hB with hB' | hsing
    · exact absurd hB' hBa
    · intro u huB
      have hinter : ({u} : Set U) = {u} ∩ blockOf b u := by
        ext x
        exact ⟨fun hxu ↦ ⟨hxu, hxu ▸ mem_blockOf_self b u⟩, fun h ↦ h.1⟩
      exact (mem_toSet_blocksJoin_iff a b).mpr
        ⟨{u}, hsing u huB, blockOf b u, blockOf_mem_toSet b u, hinter, ⟨u, rfl⟩⟩

private theorem eq_of_eqvGen_singletons {a b : Partitions U} {u x y : U}
    (hua : {u} ∈ a.toSet) (hub : {u} ∈ b.toSet)
    (h : Relation.EqvGen (fun p q ↦ (p, q) ∈ indit a ∨ (p, q) ∈ indit b) x y) :
    x = u ↔ y = u := by
  induction h with
  | rel p q hpq =>
    rcases hpq with ⟨C, hC, hp, hq⟩ | ⟨C, hC, hp, hq⟩
    · constructor
      · rintro rfl
        have hCeq := Setoid.eq_of_mem_eqv_class a.isPartition.2 hC hp hua rfl
        rw [hCeq] at hq
        exact hq
      · rintro rfl
        have hCeq := Setoid.eq_of_mem_eqv_class a.isPartition.2 hC hq hua rfl
        rw [hCeq] at hp
        exact hp
    · constructor
      · rintro rfl
        have hCeq := Setoid.eq_of_mem_eqv_class b.isPartition.2 hC hp hub rfl
        rw [hCeq] at hq
        exact hq
      · rintro rfl
        have hCeq := Setoid.eq_of_mem_eqv_class b.isPartition.2 hC hq hub rfl
        rw [hCeq] at hp
        exact hp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `BooleanCore π` is closed under `blocksMeet`. -/
theorem blocksMeet_mem_booleanCore {π a b : Partitions U}
    (ha : a ∈ BooleanCore π) (hb : b ∈ BooleanCore π) :
    blocksMeet a b ∈ BooleanCore π := by
  rw [mem_booleanCore_iff] at ha hb ⊢
  refine ⟨refines_blocksMeet ha.1 hb.1, fun B hB ↦ ?_⟩
  by_cases hBa : B ∈ a.toSet
  · left
    obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    obtain ⟨S, hS, hBS⟩ := blocksMeet_refines_left a b B hBa
    obtain ⟨B', hB', hSB'⟩ := refines_blocksMeet ha.1 hb.1 S hS
    have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' (hSB' (hBS huB))
    have hSeq : S = B := Set.Subset.antisymm (hBeq ▸ hSB') hBS
    exact hSeq ▸ hS
  · by_cases hBb : B ∈ b.toSet
    · left
      obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
      obtain ⟨S, hS, hBS⟩ := blocksMeet_refines_right a b B hBb
      obtain ⟨B', hB', hSB'⟩ := refines_blocksMeet ha.1 hb.1 S hS
      have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' (hSB' (hBS huB))
      have hSeq : S = B := Set.Subset.antisymm (hBeq ▸ hSB') hBS
      exact hSeq ▸ hS
    · right
      rcases ha.2 B hB with hB' | hsingA
      · exact absurd hB' hBa
      rcases hb.2 B hB with hB'' | hsingB
      · exact absurd hB'' hBb
      intro u huB
      have heq : blockOf (blocksMeet a b) u = {u} := by
        ext v
        rw [mem_blockOf_iff, mem_indit_blocksMeet_iff]
        constructor
        · intro h
          have hv : v = u := (eq_of_eqvGen_singletons (hsingA u huB) (hsingB u huB) h).mp rfl
          exact Set.mem_singleton_iff.mpr hv
        · intro hvu
          rw [Set.mem_singleton_iff.mp hvu]
          exact Relation.EqvGen.refl u
      rw [← heq]
      exact blockOf_mem_toSet (blocksMeet a b) u

theorem blocksImp_eq_blocksJoin_blocksImp {π : Partitions U} (a : Partitions U)
    {b : Partitions U} (hb : b ∈ BooleanCore π) :
    blocksImp a b = blocksJoin b (blocksImp a π) := by
  rw [mem_booleanCore_iff] at hb
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_blocksImp_iff, mem_indit_blocksJoin_iff, mem_indit_blocksImp_iff]
  constructor
  · rintro (rfl | ⟨D, hDb, huD, hvD, hnsub⟩)
    · exact ⟨refl_mem_indit b u, Or.inl rfl⟩
    · obtain rfl | hne := eq_or_ne u v
      · exact ⟨refl_mem_indit b u, Or.inl rfl⟩
      · obtain ⟨B, hB, hDB⟩ := hb.1 D hDb
        rcases hb.2 B hB with hBb | hsing
        · have hDeq : D = B := Setoid.eq_of_mem_eqv_class b.isPartition.2 hDb huD hBb (hDB huD)
          subst hDeq
          exact ⟨⟨D, hDb, huD, hvD⟩, Or.inr ⟨D, hB, huD, hvD, hnsub⟩⟩
        · exfalso
          have hDeq : D = {u} := Setoid.eq_of_mem_eqv_class b.isPartition.2 hDb huD
            (hsing u (hDB huD)) rfl
          rw [hDeq] at hvD
          exact hne hvD.symm
  · rintro ⟨⟨D, hDb, huD, hvD⟩, rfl | ⟨B, hB, huB, hvB, hnsub⟩⟩
    · exact Or.inl rfl
    · obtain rfl | hne := eq_or_ne u v
      · exact Or.inl rfl
      · obtain ⟨B', hB', hDB'⟩ := hb.1 D hDb
        have hBeq : B' = B := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB' (hDB' huD) hB huB
        subst hBeq
        rcases hb.2 B' hB' with hBb | hsing
        · have hDeq : D = B' := Setoid.eq_of_mem_eqv_class b.isPartition.2 hDb huD hBb (hDB' huD)
          subst hDeq
          exact Or.inr ⟨D, hDb, huD, hvD, hnsub⟩
        · exfalso
          have hDeq : D = {u} :=
            Setoid.eq_of_mem_eqv_class b.isPartition.2 hDb huD (hsing u huB) rfl
          rw [hDeq] at hvD
          exact hne hvD.symm

/-- `BooleanCore π` is closed under `blocksImp`. -/
theorem blocksImp_mem_booleanCore {π a b : Partitions U}
    (_ha : a ∈ BooleanCore π) (hb : b ∈ BooleanCore π) :
    blocksImp a b ∈ BooleanCore π := by
  rw [blocksImp_eq_blocksJoin_blocksImp a hb]
  exact blocksJoin_mem_booleanCore hb ⟨a, rfl⟩

/-- Triple-implication identity in `BooleanCore π`: `((σ ⇒ π) ⇒ π) ⇒ π = σ ⇒ π`. -/
theorem blocksImp_blocksImp_blocksImp (σ π : Partitions U) :
    blocksImp (blocksImp (blocksImp σ π) π) π = blocksImp σ π := by
  have hmem : blocksImp σ π ∈ BooleanCore π := ⟨σ, rfl⟩
  rw [mem_booleanCore_iff] at hmem
  exact blocksImp_blocksImp_eq_of_structure hmem.1 hmem.2

/-- A partition in the Boolean core `BooleanCore π`, equipped with the refinement order and
Boolean algebra structure (`instBooleanAlgebraBooleanCoreElem`). -/
@[ext]
structure BooleanCoreElem (π : Partitions U) where
  /-- The underlying partition in `BooleanCore π`. -/
  val : Partitions U
  /-- Membership witness in `BooleanCore π`. -/
  property : val ∈ BooleanCore π

private def coreToSet (π : Partitions U) (a : BooleanCoreElem π) :
    Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial } :=
  { B | B.1 ∉ a.val.toSet }

/-- Equivalence relation on `U` obtained from `π` by discretizing every block in `X` and
keeping all remaining blocks of `π` intact. -/
def coreFromSetRel (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) (u v : U) : Prop :=
  u = v ∨ ∃ (B : Set U) (hB : B ∈ π.toSet), u ∈ B ∧ v ∈ B ∧
    ∀ hnt : B.Nontrivial, (⟨B, hB, hnt⟩ : { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) ∉ X

theorem coreFromSetRel_equivalence (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) :
    Equivalence (coreFromSetRel π X) where
  refl _ := Or.inl rfl
  symm := by
    rintro u v (rfl | ⟨B, hB, hu, hv, hX⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨B, hB, hv, hu, hX⟩
  trans := by
    rintro u v w (rfl | ⟨B₁, hB₁, hu₁, hv₁, hX₁⟩) (rfl | ⟨B₂, hB₂, hv₂, hw₂, hX₂⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨B₂, hB₂, hv₂, hw₂, hX₂⟩
    · exact Or.inr ⟨B₁, hB₁, hu₁, hv₁, hX₁⟩
    · have hBeq : B₁ = B₂ := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB₁ hv₁ hB₂ hv₂
      subst hBeq
      exact Or.inr ⟨B₁, hB₁, hu₁, hw₂, hX₁⟩

/-- Given a set `X` of nontrivial blocks of `π`, the partition in `BooleanCore π` obtained by
discretizing the blocks in `X` and keeping all other blocks of `π` whole. -/
def coreFromSet (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) : Partitions U :=
  Setoid.Partition.orderIso U ⟨coreFromSetRel π X, coreFromSetRel_equivalence π X⟩

private theorem mem_indit_coreFromSet_iff (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) {u v : U} :
    (u, v) ∈ indit (coreFromSet π X) ↔ coreFromSetRel π X u v := by
  change (∃ B ∈ (⟨coreFromSetRel π X, coreFromSetRel_equivalence π X⟩ : Setoid U).classes,
    u ∈ B ∧ v ∈ B) ↔ coreFromSetRel π X u v
  exact (Setoid.rel_iff_exists_classes
    ⟨coreFromSetRel π X, coreFromSetRel_equivalence π X⟩).symm

private theorem coreFromSet_blockOf_whole (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) {B : Set U}
    (hB : B ∈ π.toSet) (hnot : ∀ hnt : B.Nontrivial,
      (⟨B, hB, hnt⟩ : { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) ∉ X) :
    B ∈ (coreFromSet π X).toSet := by
  obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
  have heq : blockOf (coreFromSet π X) u = B := by
    ext v
    rw [mem_blockOf_iff, mem_indit_coreFromSet_iff]
    constructor
    · rintro (rfl | ⟨B', hB', hu', hv', _⟩)
      · exact huB
      · have hBeq : B' = B := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB' hu' hB huB
        exact hBeq ▸ hv'
    · intro hvB
      exact Or.inr ⟨B, hB, huB, hvB, hnot⟩
  rw [← heq]
  exact blockOf_mem_toSet (coreFromSet π X) u

theorem coreFromSet_mem_booleanCore (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) :
    coreFromSet π X ∈ BooleanCore π := by
  rw [mem_booleanCore_iff]
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rw [refines_iff_indit_le]
    intro u v huv
    rw [mem_indit_coreFromSet_iff] at huv
    rcases huv with rfl | ⟨B, hB, hu, hv, _⟩
    · exact refl_mem_indit π u
    · exact ⟨B, hB, hu, hv⟩
  · by_cases hnt : B.Nontrivial
    · by_cases hX : (⟨B, hB, hnt⟩ : { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) ∈ X
      · right
        intro u huB
        have heq : blockOf (coreFromSet π X) u = {u} := by
          ext v
          rw [mem_blockOf_iff, mem_indit_coreFromSet_iff]
          constructor
          · rintro (rfl | ⟨B', hB', hu', hv', hX'⟩)
            · rfl
            · exfalso
              have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' hu'
              subst hBeq
              exact hX' hnt hX
          · rintro rfl
            exact Or.inl rfl
        rw [← heq]
        exact blockOf_mem_toSet (coreFromSet π X) u
      · left
        exact coreFromSet_blockOf_whole π X hB fun _ ↦ hX
    · left
      exact coreFromSet_blockOf_whole π X hB fun hnt' ↦ absurd hnt' hnt

private theorem coreFromSet_coreToSet (π : Partitions U) (a : BooleanCoreElem π) :
    coreFromSet π (coreToSet π a) = a.val := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_coreFromSet_iff]
  have ha := mem_booleanCore_iff.mp a.property
  constructor
  · rintro (rfl | ⟨B, hB, huB, hvB, hX⟩)
    · exact refl_mem_indit a.val u
    · by_cases hnt : B.Nontrivial
      · have hBa : B ∈ a.val.toSet := by
          by_contra hna
          exact hX hnt hna
        exact ⟨B, hBa, huB, hvB⟩
      · rw [Set.not_nontrivial_iff] at hnt
        obtain rfl := hnt huB hvB
        exact refl_mem_indit a.val u
  · intro huv
    obtain rfl | hne := eq_or_ne u v
    · exact Or.inl rfl
    · obtain ⟨S, hSa, huS, hvS⟩ := huv
      obtain ⟨B, hB, hSB⟩ := ha.1 S hSa
      rcases ha.2 B hB with hBa | hsing
      · refine Or.inr ⟨B, hB, hSB huS, hSB hvS, fun _ hna ↦ hna hBa⟩
      · exfalso
        have hSeq : S = {u} := Setoid.eq_of_mem_eqv_class a.val.isPartition.2 hSa huS
          (hsing u (hSB huS)) rfl
        rw [hSeq] at hvS
        exact hne hvS.symm

private theorem coreToSet_coreFromSet (π : Partitions U)
    (X : Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) :
    coreToSet π ⟨coreFromSet π X, coreFromSet_mem_booleanCore π X⟩ = X := by
  ext ⟨B, hB, hnt⟩
  change B ∉ (coreFromSet π X).toSet ↔ (⟨B, hB, hnt⟩ :
    { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) ∈ X
  rw [mem_toSet_iff_exists_blockOf]
  constructor
  · intro hnot
    by_contra hnX
    apply hnot
    obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    refine ⟨u, ?_⟩
    ext v
    rw [mem_blockOf_iff, mem_indit_coreFromSet_iff]
    constructor
    · rintro (rfl | ⟨B', hB', hu', hv', _⟩)
      · exact huB
      · have hBeq : B' = B := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB' hu' hB huB
        exact hBeq ▸ hv'
    · intro hvB
      exact Or.inr ⟨B, hB, huB, hvB, fun _ ↦ hnX⟩
  · rintro hX ⟨u, hu⟩
    obtain ⟨x, hxB, y, hyB, hne⟩ := hnt
    have hx_blk : (u, x) ∈ indit (coreFromSet π X) := by
      rw [← mem_blockOf_iff, hu]
      exact hxB
    have hy_blk : (u, y) ∈ indit (coreFromSet π X) := by
      rw [← mem_blockOf_iff, hu]
      exact hyB
    have hxy : (x, y) ∈ indit (coreFromSet π X) :=
      mem_indit_trans (mem_indit_symm hx_blk) hy_blk
    rw [mem_indit_coreFromSet_iff] at hxy
    rcases hxy with rfl | ⟨B', hB', hxB', _, hX'⟩
    · exact hne rfl
    · have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB hxB hB' hxB'
      subst hBeq
      exact hX' ⟨x, hxB, y, hyB, hne⟩ hX

private theorem refines_iff_coreToSet_subset (π : Partitions U) (a b : BooleanCoreElem π) :
    Refines a.val b.val ↔ coreToSet π a ⊆ coreToSet π b := by
  have ha := mem_booleanCore_iff.mp a.property
  have hb := mem_booleanCore_iff.mp b.property
  constructor
  · intro href ⟨B, hB, _⟩ hBa
    change B ∉ b.val.toSet
    intro hBb
    obtain ⟨C, hC, hBC⟩ := href B hBb
    obtain ⟨B', hB', hCB'⟩ := ha.1 C hC
    obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' (hCB' (hBC huB))
    have hCeq : C = B := Set.Subset.antisymm (hBeq ▸ hCB') hBC
    exact hBa (hCeq ▸ hC)
  · intro hsub
    rw [refines_iff_indit_le]
    intro u v huv
    obtain rfl | hne := eq_or_ne u v
    · exact refl_mem_indit a.val u
    · obtain ⟨S, hSb, huS, hvS⟩ := huv
      obtain ⟨B, hB, hSB⟩ := hb.1 S hSb
      rcases hb.2 B hB with hBb | hsing
      · have hnt : B.Nontrivial := ⟨u, hSB huS, v, hSB hvS, hne⟩
        have hBna : (⟨B, hB, hnt⟩ : { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }) ∉
            coreToSet π a :=
          fun ha_mem ↦ hsub ha_mem hBb
        have hBa : B ∈ a.val.toSet := not_not.mp hBna
        exact ⟨B, hBa, hSB huS, hSB hvS⟩
      · exfalso
        have hSeq : S = {u} := Setoid.eq_of_mem_eqv_class b.val.isPartition.2 hSb huS
          (hsing u (hSB huS)) rfl
        rw [hSeq] at hvS
        exact hne hvS.symm

private theorem coreToSet_blocksJoin (π : Partitions U) (a b : BooleanCoreElem π) :
    coreToSet π ⟨blocksJoin a.val b.val, blocksJoin_mem_booleanCore a.property b.property⟩ =
      coreToSet π a ∪ coreToSet π b := by
  ext ⟨B, hB, _⟩
  change B ∉ (blocksJoin a.val b.val).toSet ↔ B ∉ a.val.toSet ∨ B ∉ b.val.toSet
  rw [← not_and_or, not_iff_not]
  constructor
  · intro hmem
    obtain ⟨C₁, hC₁, C₂, hC₂, hEq, _⟩ := (mem_toSet_blocksJoin_iff a.val b.val).mp hmem
    obtain ⟨B₁, hB₁, hC₁B₁⟩ := (mem_booleanCore_iff.mp a.property).1 C₁ hC₁
    obtain ⟨B₂, hB₂, hC₂B₂⟩ := (mem_booleanCore_iff.mp b.property).1 C₂ hC₂
    obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    have hu12 : u ∈ C₁ ∩ C₂ := hEq ▸ huB
    have hBeq1 : B = B₁ := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB₁ (hC₁B₁ hu12.1)
    have hBeq2 : B = B₂ := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB₂ (hC₂B₂ hu12.2)
    have hBC1 : B = C₁ := Set.Subset.antisymm (hEq ▸ Set.inter_subset_left) (hBeq1 ▸ hC₁B₁)
    have hBC2 : B = C₂ := Set.Subset.antisymm (hEq ▸ Set.inter_subset_right) (hBeq2 ▸ hC₂B₂)
    exact ⟨hBC1 ▸ hC₁, hBC2 ▸ hC₂⟩
  · rintro ⟨hBa, hBb⟩
    exact (mem_toSet_blocksJoin_iff a.val b.val).mpr
      ⟨B, hBa, B, hBb, (Set.inter_self B).symm, Setoid.nonempty_of_mem_partition π.isPartition hB⟩

private theorem coreToSet_blocksMeet (π : Partitions U) (a b : BooleanCoreElem π) :
    coreToSet π ⟨blocksMeet a.val b.val, blocksMeet_mem_booleanCore a.property b.property⟩ =
      coreToSet π a ∩ coreToSet π b := by
  ext ⟨B, hB, hnt⟩
  change B ∉ (blocksMeet a.val b.val).toSet ↔ B ∉ a.val.toSet ∧ B ∉ b.val.toSet
  rw [← not_or, not_iff_not]
  constructor
  · intro hmem
    have ha := mem_booleanCore_iff.mp a.property
    have hb := mem_booleanCore_iff.mp b.property
    by_contra hnor
    rw [not_or] at hnor
    rcases ha.2 B hB with hBa | hsingA
    · exact hnor.1 hBa
    rcases hb.2 B hB with hBb | hsingB
    · exact hnor.2 hBb
    obtain ⟨x, hxB, y, hyB, hne⟩ := hnt
    have hxy : (x, y) ∈ indit (blocksMeet a.val b.val) := ⟨B, hmem, hxB, hyB⟩
    rw [mem_indit_blocksMeet_iff] at hxy
    exact hne ((eq_of_eqvGen_singletons (hsingA x hxB) (hsingB x hxB) hxy).mp rfl).symm
  · rintro (hBa | hBb)
    · obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
      obtain ⟨S, hS, hBS⟩ := blocksMeet_refines_left a.val b.val B hBa
      obtain ⟨B', hB', hSB'⟩ := refines_blocksMeet (mem_booleanCore_iff.mp a.property).1
        (mem_booleanCore_iff.mp b.property).1 S hS
      have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' (hSB' (hBS huB))
      have hSeq : S = B := Set.Subset.antisymm (hBeq ▸ hSB') hBS
      exact hSeq ▸ hS
    · obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
      obtain ⟨S, hS, hBS⟩ := blocksMeet_refines_right a.val b.val B hBb
      obtain ⟨B', hB', hSB'⟩ := refines_blocksMeet (mem_booleanCore_iff.mp a.property).1
        (mem_booleanCore_iff.mp b.property).1 S hS
      have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' (hSB' (hBS huB))
      have hSeq : S = B := Set.Subset.antisymm (hBeq ▸ hSB') hBS
      exact hSeq ▸ hS

private theorem coreToSet_blocksImp_bot (π : Partitions U) (a : BooleanCoreElem π) :
    coreToSet π ⟨blocksImp a.val π, ⟨a.val, rfl⟩⟩ = (coreToSet π a)ᶜ := by
  ext ⟨B, hB, hnt⟩
  change B ∉ (blocksImp a.val π).toSet ↔ ¬ (B ∉ a.val.toSet)
  rw [mem_toSet_blocksImp_iff, not_not]
  constructor
  · intro hnot
    by_contra hna
    apply hnot
    refine ⟨B, hB, Or.inr ⟨?_, rfl⟩⟩
    rintro ⟨C, hC, hBC⟩
    obtain ⟨B', hB', hCB'⟩ := (mem_booleanCore_iff.mp a.property).1 C hC
    obtain ⟨u, huB⟩ := Setoid.nonempty_of_mem_partition π.isPartition hB
    have hBeq : B = B' := Setoid.eq_of_mem_eqv_class π.isPartition.2 hB huB hB' (hCB' (hBC huB))
    have hCeq : C = B := Set.Subset.antisymm (hBeq ▸ hCB') hBC
    exact hna (hCeq ▸ hC)
  · rintro hBa ⟨B', hB', ⟨_, u, _, rfl⟩ | ⟨hnsub, rfl⟩⟩
    · obtain ⟨x, hxB, y, hyB, hne⟩ := hnt
      have hxu : x = u := hxB
      have hyu : y = u := hyB
      exact hne (hxu.trans hyu.symm)
    · exact hnsub ⟨B, hBa, le_rfl⟩

/-- The refinement partial order on `BooleanCoreElem π`. -/
instance instPartialOrderBooleanCoreElem (π : Partitions U) :
    PartialOrder (BooleanCoreElem π) where
  le a b := Refines a.val b.val
  lt a b := Refines a.val b.val ∧ ¬ Refines b.val a.val
  le_refl a := refines_refl a.val
  le_trans _ _ _ := refines_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := BooleanCoreElem.ext (refines_antisymm h₁ h₂)

/-- Order characterization in `BooleanCoreElem π`: `a ≤ b` if and only if `a.val.Refines b.val`.
-/
@[simp]
theorem le_booleanCoreElem_iff {π : Partitions U} {a b : BooleanCoreElem π} :
    a ≤ b ↔ Refines a.val b.val :=
  Iff.rfl

private theorem coreToSet_le_iff (π : Partitions U) {a b : BooleanCoreElem π} :
    coreToSet π a ≤ coreToSet π b ↔ a ≤ b :=
  (refines_iff_coreToSet_subset π a b).symm

/-- The canonical Boolean algebra structure on `BooleanCoreElem π` under the refinement order,
with `sup := blocksJoin`, `inf := blocksMeet`, `top := discrete U`, `bot := π`,
`compl := (blocksImp · π)`, and `himp := blocksImp`. -/
instance instBooleanAlgebraBooleanCoreElem (π : Partitions U) :
    BooleanAlgebra (BooleanCoreElem π) where
  __ := instPartialOrderBooleanCoreElem π
  sup a b := ⟨blocksJoin a.val b.val, blocksJoin_mem_booleanCore a.property b.property⟩
  inf a b := ⟨blocksMeet a.val b.val, blocksMeet_mem_booleanCore a.property b.property⟩
  top := ⟨discrete U, discrete_mem_booleanCore π⟩
  bot := ⟨π, self_mem_booleanCore π⟩
  compl a := ⟨blocksImp a.val π, ⟨a.val, rfl⟩⟩
  sdiff a b := ⟨blocksMeet a.val (blocksImp b.val π),
    blocksMeet_mem_booleanCore a.property ⟨b.val, rfl⟩⟩
  himp a b := ⟨blocksImp a.val b.val, blocksImp_mem_booleanCore a.property b.property⟩
  le_sup_left a b := refines_blocksJoin_left a.val b.val
  le_sup_right a b := refines_blocksJoin_right a.val b.val
  sup_le _ _ _ h₁ h₂ := blocksJoin_refines h₁ h₂
  inf_le_left a b := blocksMeet_refines_left a.val b.val
  inf_le_right a b := blocksMeet_refines_right a.val b.val
  le_inf _ _ _ h₁ h₂ := refines_blocksMeet h₁ h₂
  le_sup_inf a b c := by
    change Refines (blocksMeet (blocksJoin a.val b.val) (blocksJoin a.val c.val))
      (blocksJoin a.val (blocksMeet b.val c.val))
    rw [refines_iff_coreToSet_subset π
        ⟨blocksMeet (blocksJoin a.val b.val) (blocksJoin a.val c.val),
          blocksMeet_mem_booleanCore (blocksJoin_mem_booleanCore a.property b.property)
            (blocksJoin_mem_booleanCore a.property c.property)⟩
        ⟨blocksJoin a.val (blocksMeet b.val c.val),
          blocksJoin_mem_booleanCore a.property (blocksMeet_mem_booleanCore b.property c.property)⟩]
    rw [coreToSet_blocksMeet π
        ⟨blocksJoin a.val b.val, blocksJoin_mem_booleanCore a.property b.property⟩
        ⟨blocksJoin a.val c.val, blocksJoin_mem_booleanCore a.property c.property⟩,
      coreToSet_blocksJoin π a b, coreToSet_blocksJoin π a c,
      coreToSet_blocksJoin π a
        ⟨blocksMeet b.val c.val, blocksMeet_mem_booleanCore b.property c.property⟩,
      coreToSet_blocksMeet π b c]
    exact le_sup_inf
  le_top a := refines_discrete a.val
  bot_le a := (mem_booleanCore_iff.mp a.property).1
  inf_compl_le_bot a := by
    change Refines (blocksMeet a.val (blocksImp a.val π)) π
    rw [refines_iff_coreToSet_subset π
        ⟨blocksMeet a.val (blocksImp a.val π), blocksMeet_mem_booleanCore a.property ⟨a.val, rfl⟩⟩
        ⟨π, self_mem_booleanCore π⟩,
      coreToSet_blocksMeet π a ⟨blocksImp a.val π, ⟨a.val, rfl⟩⟩,
      coreToSet_blocksImp_bot π a]
    intro B hB
    exact absurd hB.1 hB.2
  top_le_sup_compl a := by
    change Refines (discrete U) (blocksJoin a.val (blocksImp a.val π))
    rw [refines_iff_coreToSet_subset π
        ⟨discrete U, discrete_mem_booleanCore π⟩
        ⟨blocksJoin a.val (blocksImp a.val π), blocksJoin_mem_booleanCore a.property ⟨a.val, rfl⟩⟩,
      coreToSet_blocksJoin π a ⟨blocksImp a.val π, ⟨a.val, rfl⟩⟩,
      coreToSet_blocksImp_bot π a]
    intro B _
    change B ∈ coreToSet π a ∨ B ∈ (coreToSet π a)ᶜ
    exact em (B ∈ coreToSet π a)
  sdiff_eq _ _ := rfl
  himp_eq a b := BooleanCoreElem.ext (blocksImp_eq_blocksJoin_blocksImp a.val b.property)

@[simp]
theorem val_sup_booleanCoreElem {π : Partitions U} (a b : BooleanCoreElem π) :
    (a ⊔ b).val = blocksJoin a.val b.val :=
  rfl

@[simp]
theorem val_inf_booleanCoreElem {π : Partitions U} (a b : BooleanCoreElem π) :
    (a ⊓ b).val = blocksMeet a.val b.val :=
  rfl

@[simp]
theorem val_top_booleanCoreElem (π : Partitions U) :
    (⊤ : BooleanCoreElem π).val = discrete U :=
  rfl

@[simp]
theorem val_bot_booleanCoreElem (π : Partitions U) :
    (⊥ : BooleanCoreElem π).val = π :=
  rfl

@[simp]
theorem val_compl_booleanCoreElem {π : Partitions U} (a : BooleanCoreElem π) :
    aᶜ.val = blocksImp a.val π :=
  rfl

@[simp]
theorem val_himp_booleanCoreElem {π : Partitions U} (a b : BooleanCoreElem π) :
    (a ⇨ b).val = blocksImp a.val b.val :=
  rfl

/-- The canonical order isomorphism from `BooleanCoreElem π` to the powerset
`Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial }`, sending `τ` to the set of nontrivial blocks of
`π` that are discretized in `τ`. -/
noncomputable def booleanCoreOrderIso (π : Partitions U) :
    BooleanCoreElem π ≃o Set { B : Set U // B ∈ π.toSet ∧ B.Nontrivial } where
  toFun a := { B | B.1 ∉ a.val.toSet }
  invFun X := ⟨coreFromSet π X, coreFromSet_mem_booleanCore π X⟩
  left_inv a := by exact BooleanCoreElem.ext (coreFromSet_coreToSet π a)
  right_inv X := by exact coreToSet_coreFromSet π X
  map_rel_iff' := by exact coreToSet_le_iff π

@[simp]
theorem booleanCoreOrderIso_apply {π : Partitions U} (a : BooleanCoreElem π) :
    booleanCoreOrderIso π a = { B | B.1 ∉ a.val.toSet } :=
  rfl

theorem booleanCoreOrderIso_map_sup {π : Partitions U} (a b : BooleanCoreElem π) :
    booleanCoreOrderIso π (a ⊔ b) = booleanCoreOrderIso π a ∪ booleanCoreOrderIso π b :=
  map_sup (booleanCoreOrderIso π) a b

theorem booleanCoreOrderIso_map_inf {π : Partitions U} (a b : BooleanCoreElem π) :
    booleanCoreOrderIso π (a ⊓ b) = booleanCoreOrderIso π a ∩ booleanCoreOrderIso π b :=
  map_inf (booleanCoreOrderIso π) a b

theorem booleanCoreOrderIso_map_top (π : Partitions U) :
    booleanCoreOrderIso π ⊤ = Set.univ :=
  map_top (booleanCoreOrderIso π)

theorem booleanCoreOrderIso_map_bot (π : Partitions U) :
    booleanCoreOrderIso π ⊥ = ∅ :=
  map_bot (booleanCoreOrderIso π)

theorem booleanCoreOrderIso_map_compl {π : Partitions U} (a : BooleanCoreElem π) :
    booleanCoreOrderIso π aᶜ = (booleanCoreOrderIso π a)ᶜ :=
  map_compl (booleanCoreOrderIso π) a

theorem booleanCoreOrderIso_map_himp {π : Partitions U} (a b : BooleanCoreElem π) :
    booleanCoreOrderIso π (a ⇨ b) = booleanCoreOrderIso π a ⇨ booleanCoreOrderIso π b :=
  map_himp (booleanCoreOrderIso π) a b

end BooleanCore

section Corelation

variable {U : Type*}

/-- The family of blocks of the corelation partition `π(S)` on `U ⊕ U` associated with a subset
`S : Set U`: each `u ∉ S` contributes the pair block `{Sum.inl u, Sum.inr u}`, and each `u ∈ S`
contributes the two singleton blocks `{Sum.inl u}` and `{Sum.inr u}`. -/
def corelationPartitionSet (S : Set U) : Set (Set (U ⊕ U)) :=
  { B | (∃ u, u ∉ S ∧ B = {Sum.inl u, Sum.inr u}) ∨
    (∃ u ∈ S, B = {Sum.inl u} ∨ B = {Sum.inr u}) }

/-- The family `corelationPartitionSet S` forms a partition of `U ⊕ U`. -/
theorem isPartition_corelationPartitionSet (S : Set U) :
    Setoid.IsPartition (corelationPartitionSet S) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro (⟨u, _, h⟩ | ⟨u, _, h | h⟩)
    · have hmem : Sum.inl u ∈ (∅ : Set (U ⊕ U)) := by
        rw [h]
        exact Set.mem_insert _ _
      exact Set.notMem_empty _ hmem
    · exact Set.singleton_ne_empty (Sum.inl u) h.symm
    · exact Set.singleton_ne_empty (Sum.inr u) h.symm
  · rcases x with u | u
    · by_cases hu : u ∈ S
      · refine ⟨{Sum.inl u}, ⟨Or.inr ⟨u, hu, Or.inl rfl⟩, rfl⟩, ?_⟩
        rintro B ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl | rfl⟩, hxB⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
            or_false] at hxB
          subst hxB
          exact absurd hu hv
        · simp only [Set.mem_singleton_iff, Sum.inl.injEq] at hxB
          subst hxB
          rfl
        · simp only [Set.mem_singleton_iff, reduceCtorEq] at hxB
      · refine ⟨{Sum.inl u, Sum.inr u}, ⟨Or.inl ⟨u, hu, rfl⟩, Set.mem_insert _ _⟩, ?_⟩
        rintro B ⟨⟨v, _, rfl⟩ | ⟨v, hv, rfl | rfl⟩, hxB⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
            or_false] at hxB
          subst hxB
          rfl
        · simp only [Set.mem_singleton_iff, Sum.inl.injEq] at hxB
          subst hxB
          exact absurd hv hu
        · simp only [Set.mem_singleton_iff, reduceCtorEq] at hxB
    · by_cases hu : u ∈ S
      · refine ⟨{Sum.inr u}, ⟨Or.inr ⟨u, hu, Or.inr rfl⟩, rfl⟩, ?_⟩
        rintro B ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl | rfl⟩, hxB⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq,
            false_or] at hxB
          subst hxB
          exact absurd hu hv
        · simp only [Set.mem_singleton_iff, reduceCtorEq] at hxB
        · simp only [Set.mem_singleton_iff, Sum.inr.injEq] at hxB
          subst hxB
          rfl
      · refine ⟨{Sum.inl u, Sum.inr u},
          ⟨Or.inl ⟨u, hu, rfl⟩, Set.mem_insert_of_mem _ rfl⟩, ?_⟩
        rintro B ⟨⟨v, _, rfl⟩ | ⟨v, hv, rfl | rfl⟩, hxB⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq,
            false_or] at hxB
          subst hxB
          rfl
        · simp only [Set.mem_singleton_iff, reduceCtorEq] at hxB
        · simp only [Set.mem_singleton_iff, Sum.inr.injEq] at hxB
          subst hxB
          exact absurd hv hu

/-- The corelation partition `π(S)` on `U ⊕ U` representing a subset `S : Set U`. -/
def corelationPartition (S : Set U) : Partitions (U ⊕ U) :=
  ⟨corelationPartitionSet S, isPartition_corelationPartitionSet S⟩

/-- Definitional unfolding of `Papers.arxiv_1906_04539.corelationPartition`. -/
theorem corelationPartition_def (S : Set U) :
    corelationPartition S = ⟨corelationPartitionSet S, isPartition_corelationPartitionSet S⟩ :=
  rfl

@[simp]
theorem mem_toSet_corelationPartition_iff (S : Set U) {B : Set (U ⊕ U)} :
    B ∈ (corelationPartition S).toSet ↔
      (∃ u, u ∉ S ∧ B = {Sum.inl u, Sum.inr u}) ∨
      (∃ u ∈ S, B = {Sum.inl u} ∨ B = {Sum.inr u}) :=
  Iff.rfl

@[simp]
theorem mem_indit_corelationPartition_iff (S : Set U) {x y : U ⊕ U} :
    (x, y) ∈ indit (corelationPartition S) ↔
      x = y ∨ ∃ u, u ∉ S ∧
        ((x = Sum.inl u ∧ y = Sum.inr u) ∨ (x = Sum.inr u ∧ y = Sum.inl u)) := by
  constructor
  · rintro ⟨B, hB, hxB, hyB⟩
    rw [mem_toSet_corelationPartition_iff] at hB
    rcases hB with ⟨u, hu, rfl⟩ | ⟨u, _, rfl | rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxB hyB
      rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
    · simp only [Set.mem_singleton_iff] at hxB hyB
      exact Or.inl (hxB.trans hyB.symm)
    · simp only [Set.mem_singleton_iff] at hxB hyB
      exact Or.inl (hxB.trans hyB.symm)
  · rintro (rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact refl_mem_indit (corelationPartition S) x
    · exact ⟨{Sum.inl u, Sum.inr u},
        (mem_toSet_corelationPartition_iff S).mpr (Or.inl ⟨u, hu, rfl⟩),
        Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
    · exact ⟨{Sum.inl u, Sum.inr u},
        (mem_toSet_corelationPartition_iff S).mpr (Or.inl ⟨u, hu, rfl⟩),
        Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩

@[simp]
theorem mem_dit_corelationPartition_iff (S : Set U) {x y : U ⊕ U} :
    (x, y) ∈ dit (corelationPartition S) ↔
      x ≠ y ∧ ∀ u, u ∉ S →
        ¬ ((x = Sum.inl u ∧ y = Sum.inr u) ∨ (x = Sum.inr u ∧ y = Sum.inl u)) := by
  rw [mem_dit_iff, mem_indit_corelationPartition_iff, not_or, not_exists]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ not_and

/-- The corelation map `S ↦ corelationPartition S` is injective. -/
@[simp]
theorem corelationPartition_inj {S T : Set U} :
    corelationPartition S = corelationPartition T ↔ S = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext u
  have heq : (Sum.inl u, Sum.inr u) ∈ indit (corelationPartition S) ↔
      (Sum.inl u, Sum.inr u) ∈ indit (corelationPartition T) := by
    rw [h]
  simp only [mem_indit_corelationPartition_iff, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    false_or] at heq
  constructor <;> intro hu
  · by_contra hnt
    obtain ⟨v, hv, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := heq.mpr ⟨u, hnt, Or.inl ⟨rfl, rfl⟩⟩
    · exact hv (h1 ▸ hu)
    · exact absurd h2 (by simp)
  · by_contra hns
    obtain ⟨v, hv, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := heq.mp ⟨u, hns, Or.inl ⟨rfl, rfl⟩⟩
    · exact hv (h1 ▸ hu)
    · exact absurd h2 (by simp)

/-- The corelation partition of `Set.univ : Set U` is the discrete partition on `U ⊕ U`. -/
@[simp]
theorem corelationPartition_univ :
    corelationPartition (Set.univ : Set U) = discrete (U ⊕ U) := by
  rw [← indit_inj]
  ext ⟨x, y⟩
  simp

/-- The blocks of `corelationPartition (∅ : Set U)` are precisely the pair blocks
`{Sum.inl u, Sum.inr u}` for `u : U`. -/
theorem corelationPartition_empty :
    (corelationPartition (∅ : Set U)).toSet =
      Set.range (fun u : U ↦ ({Sum.inl u, Sum.inr u} : Set (U ⊕ U))) := by
  ext B
  rw [mem_toSet_corelationPartition_iff]
  simp [eq_comm]

/-- Joining corelation partitions corresponds to set union:
`corelationPartition (S ∪ T) = blocksJoin (corelationPartition S) (corelationPartition T)`. -/
theorem corelationPartition_union (S T : Set U) :
    corelationPartition (S ∪ T) =
      blocksJoin (corelationPartition S) (corelationPartition T) := by
  rw [← indit_inj]
  ext ⟨x, y⟩
  rw [mem_indit_blocksJoin_iff, mem_indit_corelationPartition_iff,
    mem_indit_corelationPartition_iff, mem_indit_corelationPartition_iff]
  constructor
  · rintro (rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr ⟨u, fun h ↦ hu (Or.inl h), Or.inl ⟨rfl, rfl⟩⟩,
        Or.inr ⟨u, fun h ↦ hu (Or.inr h), Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨Or.inr ⟨u, fun h ↦ hu (Or.inl h), Or.inr ⟨rfl, rfl⟩⟩,
        Or.inr ⟨u, fun h ↦ hu (Or.inr h), Or.inr ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨hS, hT⟩
    rcases hS with rfl | ⟨u, huS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · rcases hT with hEq | ⟨v, hvT, ⟨h1, _⟩ | ⟨h2, _⟩⟩
      · exact absurd hEq (by simp)
      · obtain rfl : u = v := Sum.inl.inj h1
        exact Or.inr ⟨u, fun h ↦ h.elim huS hvT, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd h2 (by simp)
    · rcases hT with hEq | ⟨v, hvT, ⟨h1, _⟩ | ⟨h2, _⟩⟩
      · exact absurd hEq (by simp)
      · exact absurd h1 (by simp)
      · obtain rfl : u = v := Sum.inr.inj h2
        exact Or.inr ⟨u, fun h ↦ h.elim huS hvT, Or.inr ⟨rfl, rfl⟩⟩

/-- Meeting corelation partitions corresponds to set intersection:
`corelationPartition (S ∩ T) = blocksMeet (corelationPartition S) (corelationPartition T)`. -/
theorem corelationPartition_inter (S T : Set U) :
    corelationPartition (S ∩ T) =
      blocksMeet (corelationPartition S) (corelationPartition T) := by
  rw [← indit_inj]
  ext ⟨x, y⟩
  rw [mem_indit_blocksMeet_iff, mem_indit_corelationPartition_iff]
  constructor
  · rintro (rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Relation.EqvGen.refl x
    · refine Relation.EqvGen.rel _ _ ?_
      by_cases huS : u ∈ S
      · right
        rw [mem_indit_corelationPartition_iff]
        exact Or.inr ⟨u, fun huT ↦ hu ⟨huS, huT⟩, Or.inl ⟨rfl, rfl⟩⟩
      · left
        rw [mem_indit_corelationPartition_iff]
        exact Or.inr ⟨u, huS, Or.inl ⟨rfl, rfl⟩⟩
    · refine Relation.EqvGen.rel _ _ ?_
      by_cases huS : u ∈ S
      · right
        rw [mem_indit_corelationPartition_iff]
        exact Or.inr ⟨u, fun huT ↦ hu ⟨huS, huT⟩, Or.inr ⟨rfl, rfl⟩⟩
      · left
        rw [mem_indit_corelationPartition_iff]
        exact Or.inr ⟨u, huS, Or.inr ⟨rfl, rfl⟩⟩
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with hS | hT
      · rw [mem_indit_corelationPartition_iff] at hS
        rcases hS with rfl | ⟨u, huS, hpair⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, fun hST ↦ huS hST.1, hpair⟩
      · rw [mem_indit_corelationPartition_iff] at hT
        rcases hT with rfl | ⟨u, huT, hpair⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, fun hST ↦ huT hST.2, hpair⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨v, _, ⟨h1, _⟩ | ⟨h2, rfl⟩⟩
        · exact Or.inr ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
        · exact absurd h1 (by simp)
        · obtain rfl : u = v := Sum.inr.inj h2
          exact Or.inl rfl
      · rcases ih₂ with rfl | ⟨v, _, ⟨h1, rfl⟩ | ⟨h2, _⟩⟩
        · exact Or.inr ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
        · obtain rfl : u = v := Sum.inl.inj h1
          exact Or.inl rfl
        · exact absurd h2 (by simp)

/-- Partition implication on corelation partitions corresponds to Boolean implication `Sᶜ ∪ T`:
`corelationPartition (Sᶜ ∪ T) = blocksImp (corelationPartition S) (corelationPartition T)`. -/
theorem corelationPartition_imp (S T : Set U) :
    corelationPartition (Sᶜ ∪ T) =
      blocksImp (corelationPartition S) (corelationPartition T) := by
  rw [← indit_inj]
  ext ⟨x, y⟩
  rw [mem_indit_blocksImp_iff, mem_indit_corelationPartition_iff]
  constructor
  · rintro (rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · have huS : u ∈ S := not_not.mp fun h ↦ hu (Or.inl h)
      have huT : u ∉ T := fun h ↦ hu (Or.inr h)
      refine Or.inr ⟨{Sum.inl u, Sum.inr u},
        (mem_toSet_corelationPartition_iff T).mpr (Or.inl ⟨u, huT, rfl⟩),
        Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl, ?_⟩
      rintro ⟨C, hCS, hsub⟩
      rw [mem_toSet_corelationPartition_iff] at hCS
      rcases hCS with ⟨v, hvS, rfl⟩ | ⟨v, _, rfl | rfl⟩
      · have hinl : Sum.inl u ∈ ({Sum.inl v, Sum.inr v} : Set (U ⊕ U)) :=
          hsub (Set.mem_insert _ _)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
          or_false] at hinl
        exact hvS (hinl ▸ huS)
      · have hinr : Sum.inr u ∈ ({Sum.inl v} : Set (U ⊕ U)) :=
          hsub (Set.mem_insert_of_mem _ rfl)
        simp only [Set.mem_singleton_iff, reduceCtorEq] at hinr
      · have hinl : Sum.inl u ∈ ({Sum.inr v} : Set (U ⊕ U)) :=
          hsub (Set.mem_insert _ _)
        simp only [Set.mem_singleton_iff, reduceCtorEq] at hinl
    · have huS : u ∈ S := not_not.mp fun h ↦ hu (Or.inl h)
      have huT : u ∉ T := fun h ↦ hu (Or.inr h)
      refine Or.inr ⟨{Sum.inl u, Sum.inr u},
        (mem_toSet_corelationPartition_iff T).mpr (Or.inl ⟨u, huT, rfl⟩),
        Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _, ?_⟩
      rintro ⟨C, hCS, hsub⟩
      rw [mem_toSet_corelationPartition_iff] at hCS
      rcases hCS with ⟨v, hvS, rfl⟩ | ⟨v, _, rfl | rfl⟩
      · have hinr : Sum.inr u ∈ ({Sum.inl v, Sum.inr v} : Set (U ⊕ U)) :=
          hsub (Set.mem_insert_of_mem _ rfl)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq,
          false_or] at hinr
        exact hvS (hinr ▸ huS)
      · have hinr : Sum.inr u ∈ ({Sum.inl v} : Set (U ⊕ U)) :=
          hsub (Set.mem_insert_of_mem _ rfl)
        simp only [Set.mem_singleton_iff, reduceCtorEq] at hinr
      · have hinl : Sum.inl u ∈ ({Sum.inr v} : Set (U ⊕ U)) :=
          hsub (Set.mem_insert _ _)
        simp only [Set.mem_singleton_iff, reduceCtorEq] at hinl
  · rintro (rfl | ⟨B, hBT, hxB, hyB, hnsub⟩)
    · exact Or.inl rfl
    · rw [mem_toSet_corelationPartition_iff] at hBT
      rcases hBT with ⟨u, huT, rfl⟩ | ⟨u, _, rfl | rfl⟩
      · have huS : u ∈ S := by
          by_contra hnS
          exact hnsub ⟨{Sum.inl u, Sum.inr u},
            (mem_toSet_corelationPartition_iff S).mpr (Or.inl ⟨u, hnS, rfl⟩), le_rfl⟩
        have hnot : u ∉ Sᶜ ∪ T := by
          rintro (hnS | hT)
          · exact hnS huS
          · exact huT hT
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxB hyB
        rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hnot, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨u, hnot, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl rfl
      · simp only [Set.mem_singleton_iff] at hxB hyB
        exact Or.inl (hxB.trans hyB.symm)
      · simp only [Set.mem_singleton_iff] at hxB hyB
        exact Or.inl (hxB.trans hyB.symm)

/-- Complement of a subset corresponds to partition implication into `corelationPartition ∅`:
`corelationPartition Sᶜ = blocksImp (corelationPartition S) (corelationPartition ∅)`. -/
theorem corelationPartition_compl (S : Set U) :
    corelationPartition Sᶜ = blocksImp (corelationPartition S) (corelationPartition ∅) := by
  simpa using corelationPartition_imp S (∅ : Set U)

/-- `blocksImp (discrete (U ⊕ U)) (corelationPartition ∅) = corelationPartition ∅` (representing
`1 ⇒ π = π(∅)` playing the role of `∅`). -/
theorem blocksImp_discrete_corelationPartition_empty :
    blocksImp (discrete (U ⊕ U)) (corelationPartition (∅ : Set U)) =
      corelationPartition (∅ : Set U) :=
  discrete_blocksImp (corelationPartition (∅ : Set U))

/-- `blocksImp (corelationPartition ∅) (corelationPartition ∅) = discrete (U ⊕ U)` (representing
`π ⇒ π = 1_{U ⊕ U}` playing the role of `U`). -/
theorem blocksImp_corelationPartition_empty_self :
    blocksImp (corelationPartition (∅ : Set U)) (corelationPartition (∅ : Set U)) =
      discrete (U ⊕ U) :=
  blocksImp_self (corelationPartition (∅ : Set U))

/-- The image of `corelationPartition` is precisely `BooleanCore (corelationPartition ∅)`. -/
theorem range_corelationPartition_eq_booleanCore :
    Set.range (corelationPartition (U := U)) = BooleanCore (corelationPartition (∅ : Set U)) := by
  ext τ
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨corelationPartition Sᶜ, (corelationPartition_compl Sᶜ).symm.trans (by simp)⟩
  · intro hτ
    rw [mem_booleanCore_iff] at hτ
    refine ⟨{ u : U | {Sum.inl u} ∈ τ.toSet }, ?_⟩
    rw [← indit_inj]
    ext ⟨x, y⟩
    rw [mem_indit_corelationPartition_iff]
    constructor
    · rintro (rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact refl_mem_indit τ _
      · have hB : ({Sum.inl u, Sum.inr u} : Set (U ⊕ U)) ∈
            (corelationPartition (∅ : Set U)).toSet :=
          (mem_toSet_corelationPartition_iff ∅).mpr (Or.inl ⟨u, Set.notMem_empty u, rfl⟩)
        rcases hτ.2 _ hB with hBτ | hsing
        · exact ⟨{Sum.inl u, Sum.inr u}, hBτ, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
        · exact absurd (hsing (Sum.inl u) (Set.mem_insert _ _)) hu
      · have hB : ({Sum.inl u, Sum.inr u} : Set (U ⊕ U)) ∈
            (corelationPartition (∅ : Set U)).toSet :=
          (mem_toSet_corelationPartition_iff ∅).mpr (Or.inl ⟨u, Set.notMem_empty u, rfl⟩)
        rcases hτ.2 _ hB with hBτ | hsing
        · exact ⟨{Sum.inl u, Sum.inr u}, hBτ, Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩
        · exact absurd (hsing (Sum.inl u) (Set.mem_insert _ _)) hu
    · intro hxy
      obtain rfl | hne := eq_or_ne x y
      · exact Or.inl rfl
      · obtain ⟨D, hDτ, hxD, hyD⟩ := hxy
        obtain ⟨B, hB, hDB⟩ := hτ.1 D hDτ
        rw [corelationPartition_empty] at hB
        obtain ⟨u, rfl⟩ := hB
        have hnot : u ∉ { u : U | {Sum.inl u} ∈ τ.toSet } := by
          intro hsing
          have hx_cases := hDB hxD
          have hy_cases := hDB hyD
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_cases hy_cases
          rcases hx_cases with hx_l | hx_r
          · have hDeq := Setoid.eq_of_mem_eqv_class τ.isPartition.2 hDτ (hx_l ▸ hxD) hsing rfl
            rw [hDeq] at hyD
            exact hne (hx_l.trans (Set.mem_singleton_iff.mp hyD).symm)
          · rcases hy_cases with hy_l | hy_r
            · have hDeq := Setoid.eq_of_mem_eqv_class τ.isPartition.2 hDτ (hy_l ▸ hyD) hsing rfl
              rw [hDeq] at hxD
              exact absurd (hx_r.symm.trans (Set.mem_singleton_iff.mp hxD)) (by simp)
            · exact hne (hx_r.trans hy_r.symm)
        have hx_cases := hDB hxD
        have hy_cases := hDB hyD
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_cases hy_cases
        rcases hx_cases with rfl | rfl <;> rcases hy_cases with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inr ⟨u, hnot, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨u, hnot, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd rfl hne

private theorem mem_corelation_left_inv (S : Set U) (u : U) :
    {Sum.inl u} ∈ (corelationPartition S).toSet ↔ u ∈ S := by
  rw [mem_toSet_corelationPartition_iff]
  constructor
  · rintro (⟨v, _, h⟩ | ⟨v, hv, h | h⟩)
    · exfalso
      have hmem : Sum.inr v ∈ ({Sum.inl u} : Set (U ⊕ U)) := by
        rw [h]
        exact Set.mem_insert_of_mem _ rfl
      exact absurd hmem (by simp)
    · have hmem : Sum.inl v ∈ ({Sum.inl u} : Set (U ⊕ U)) := by
        rw [h]
        exact Set.mem_singleton _
      obtain rfl := Sum.inl.inj (Set.mem_singleton_iff.mp hmem)
      exact hv
    · have hmem : Sum.inr v ∈ ({Sum.inl u} : Set (U ⊕ U)) := by
        rw [h]
        exact Set.mem_singleton _
      exact absurd hmem (by simp)
  · intro hu
    exact Or.inr ⟨u, hu, Or.inl rfl⟩

/-- The canonical order isomorphism from `Set U` onto `BooleanCoreElem (corelationPartition ∅)`
on `U ⊕ U`. -/
noncomputable def corelationOrderIso (U : Type*) :
    Set U ≃o BooleanCoreElem (corelationPartition (∅ : Set U)) where
  toFun S := ⟨corelationPartition S,
    range_corelationPartition_eq_booleanCore.subset ⟨S, rfl⟩⟩
  invFun τ := { u : U | {Sum.inl u} ∈ τ.val.toSet }
  left_inv S := by
    ext u
    exact mem_corelation_left_inv S u
  right_inv τ := by
    obtain ⟨S, hS⟩ := range_corelationPartition_eq_booleanCore.superset τ.property
    apply BooleanCoreElem.ext
    change corelationPartition { u : U | {Sum.inl u} ∈ τ.val.toSet } = τ.val
    rw [← hS]
    congr 1
    ext u
    exact mem_corelation_left_inv S u
  map_rel_iff' {S T} := by
    change (⟨corelationPartition S, _⟩ : BooleanCoreElem (corelationPartition (∅ : Set U))) ≤
      ⟨corelationPartition T, _⟩ ↔ S ⊆ T
    rw [le_booleanCoreElem_iff]
    constructor
    · intro href u huS
      by_contra hnT
      have hB : ({Sum.inl u, Sum.inr u} : Set (U ⊕ U)) ∈ (corelationPartition T).toSet :=
        (mem_toSet_corelationPartition_iff T).mpr (Or.inl ⟨u, hnT, rfl⟩)
      obtain ⟨C, hCS, hBC⟩ := href _ hB
      rw [mem_toSet_corelationPartition_iff] at hCS
      rcases hCS with ⟨v, hvS, rfl⟩ | ⟨v, _, rfl | rfl⟩
      · have hinl : Sum.inl u ∈ ({Sum.inl v, Sum.inr v} : Set (U ⊕ U)) :=
          hBC (Set.mem_insert _ _)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
          or_false] at hinl
        exact hvS (hinl ▸ huS)
      · have hinr : Sum.inr u ∈ ({Sum.inl v} : Set (U ⊕ U)) :=
          hBC (Set.mem_insert_of_mem _ rfl)
        simp only [Set.mem_singleton_iff, reduceCtorEq] at hinr
      · have hinl : Sum.inl u ∈ ({Sum.inr v} : Set (U ⊕ U)) :=
          hBC (Set.mem_insert _ _)
        simp only [Set.mem_singleton_iff, reduceCtorEq] at hinl
    · intro hsub
      rw [refines_iff_indit_le]
      intro x y hxy
      rw [mem_indit_corelationPartition_iff] at hxy ⊢
      rcases hxy with rfl | ⟨u, huT, hpair⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, fun huS ↦ huT (hsub huS), hpair⟩

@[simp]
theorem corelationOrderIso_apply (S : Set U) :
    (corelationOrderIso U S).val = corelationPartition S :=
  rfl

theorem corelationOrderIso_map_sup (S T : Set U) :
    corelationOrderIso U (S ∪ T) = corelationOrderIso U S ⊔ corelationOrderIso U T :=
  map_sup (corelationOrderIso U) S T

theorem corelationOrderIso_map_inf (S T : Set U) :
    corelationOrderIso U (S ∩ T) = corelationOrderIso U S ⊓ corelationOrderIso U T :=
  map_inf (corelationOrderIso U) S T

@[simp]
theorem corelationOrderIso_map_top :
    corelationOrderIso U Set.univ = ⊤ :=
  map_top (corelationOrderIso U)

@[simp]
theorem corelationOrderIso_map_bot :
    corelationOrderIso U ∅ = ⊥ :=
  map_bot (corelationOrderIso U)

theorem corelationOrderIso_map_compl (S : Set U) :
    corelationOrderIso U Sᶜ = (corelationOrderIso U S)ᶜ :=
  map_compl (corelationOrderIso U) S

theorem corelationOrderIso_map_himp (S T : Set U) :
    corelationOrderIso U (Sᶜ ∪ T) = corelationOrderIso U S ⇨ corelationOrderIso U T := by
  have h : corelationOrderIso U (S ⇨ T) = corelationOrderIso U S ⇨ corelationOrderIso U T :=
    map_himp (corelationOrderIso U) S T
  rw [← h]
  congr 1
  ext x
  simp [Set.himp_def, or_comm]

/-- Evaluating any `LogicFormula α` in the partition algebra on `U ⊕ U` under the corelation
valuation `fun x ↦ corelationPartition (v x)` yields `corelationPartition (evalSubset v φ)`. -/
theorem evalPartition_corelationPartition {α : Type*} (v : α → Set U) :
    ∀ φ : LogicFormula α,
      evalPartition (fun x ↦ corelationPartition (v x)) φ =
        corelationPartition (evalSubset v φ)
  | .var _ => rfl
  | .sup φ ψ => by
    rw [evalPartition_sup, evalSubset_sup, corelationPartition_union,
      evalPartition_corelationPartition v φ, evalPartition_corelationPartition v ψ]
  | .inf φ ψ => by
    rw [evalPartition_inf, evalSubset_inf, corelationPartition_inter,
      evalPartition_corelationPartition v φ, evalPartition_corelationPartition v ψ]
  | .imp φ ψ => by
    rw [evalPartition_imp, evalSubset_imp, corelationPartition_imp,
      evalPartition_corelationPartition v φ, evalPartition_corelationPartition v ψ]

/-- Ellerman's corelation proof that every partition tautology is a subset tautology: on any
nonempty universe `U`, `U ⊕ U` is nontrivial, and `corelationPartition` embeds `℘(U)` into the
partition algebra on `U ⊕ U`, sending `Set.univ` to `discrete (U ⊕ U)`. -/
theorem isSubsetTautology_of_isPartitionTautology_via_corelation {α : Type*}
    {φ : LogicFormula α} (hφ : IsPartitionTautology φ) : IsSubsetTautology φ := by
  intro U hne v
  have _inst : Nontrivial (U ⊕ U) := by
    obtain ⟨u⟩ := hne
    exact ⟨⟨Sum.inl u, Sum.inr u, by simp⟩⟩
  have heval := hφ (U ⊕ U) (fun x ↦ corelationPartition (v x))
  rw [evalPartition_corelationPartition v φ, ← corelationPartition_univ,
    corelationPartition_inj] at heval
  exact heval

end Corelation

end Papers.arxiv_1906_04539
