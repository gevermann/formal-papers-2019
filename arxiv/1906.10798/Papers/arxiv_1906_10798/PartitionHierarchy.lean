module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Sublattice
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.YoungStretchability

import PaperLib.Order.Partition.Coarsening
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# Three-Level Set and Integer Partition Hierarchies and Permutation Invariance

Formalization under standard Lean axioms of the three-level set-partition and integer-partition
hierarchies, symmetric-group action, level-wise quotient and embedding maps, and
permutation-invariant ideal sublattice characterization from Szilárd Szalay,
*"k-stretchability of entanglement, and the duality of k-separability and k-producibility"*
(*Quantum* 3, 204 (2019); `arXiv:1906.10798`, Sections 2.2–2.4, 3.1–3.4, 4, and Appendix A.4).

## Main declarations

- `SetPart`, `SetPartIdeal`, `SetPartFilter`, `IntPart`, `IntPartIdeal`, `IntPartFilter`,
  `strictUncorrFilter`, `strictUncorrFilterOrderEmbedding`, `strictUncorrFilterOrderIso`:
  three-level partition hierarchies and the order-dual embedding
  $(P_{\mathrm{I}})^\partial \hookrightarrow P_{\mathrm{III}}$ for strict partial correlation
  classes.
- `permSetPart`, `instMulActionPermSetPart`, `setPartType_permSetPart`, `permSetPart_le_iff`,
  `exists_permSetPart_of_setPartType_eq`: symmetric group action on `SetPart L` preserving
  `setPartType` and acting transitively on fibers.
- `setPartType_surjective_general`, `setPartType_le_iff_coarsenRel`, `setPartType_densD_general`,
  `setPartType_densU_general`, `setPartType_sol_general`: general finite-type coarsening
  properties of `setPartType`.
- `typeII`, `typeII_surjective`, `coarsenRel_typeII_iff`, `typeII_densD`, `typeII_densU`,
  `typeII_sol`, `typeIII`, `typeIII_surjective`, `coarsenRel_typeIII_iff`, `typeIII_densD`,
  `typeIII_densU`, `typeIII_sol`, `typeII_principalLower`, `typeII_lowerClosureSet`,
  `typeIII_principalUpper`, `typeIII_upperClosureSet`, `threeLevel_diagram_commutes`:
  Level II and Level III quotient maps and commutativity of the three-level diagram.
- `embedII`, `mem_embedII_iff`, `typeII_embedII`, `embedII_eq_sSup_preimage`, `labelsPpIpr`,
  `labelsPpII`, `embedPpIPII`, `embedPpIIPII`, `principalLowerOrderEmbedding`, `embedItoII`,
  `P_II_pinv`, `P_II_pinvSublattice`, `mem_range_embedII_iff`,
  `mem_range_embedII_iff_permInvariant`, `typeIII_pinvOrderIso`: canonical embeddings,
  principal-ideal identities, fixed-point and permutation-invariance characterization of
  `P_II_pinv`, and the Level III order isomorphism.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Sections 2.2–2.4: `SetPart`, `SetPartIdeal`, `SetPartFilter`, `strictUncorrFilterOrderIso`
  - Sections 3.1–3.4 & Appendix A.4: `typeII`, `typeIII`, `threeLevel_diagram_commutes`,
    Lemma 16, Corollary 17, Eq. (73a)–Eq. (74b)
  - Section 4: `principalLowerOrderEmbedding`, `embedItoII`, `P_II_pinv`,
    `mem_range_embedII_iff`, `mem_range_embedII_iff_permInvariant`, `typeIII_pinvOrderIso`

-/

@[expose] public section

namespace Papers.arxiv_1906_10798

open scoped Papers.arxiv_1906_10798

open Finset Multiset

/-! ### Section 1: Three-level partition hierarchies and strict-correlation embedding -/

section Hierarchies

/-- Level I of the general hierarchy: finite set partitions of `Finset.univ : Finset L`. -/
abbrev SetPart (L : Type*) [Fintype L] [DecidableEq L] : Type _ :=
  Finpartition (Finset.univ : Finset L)

/-- Level II of the general hierarchy: nonempty order ideals of `SetPart L`. -/
abbrev SetPartIdeal (L : Type*) [Fintype L] [DecidableEq L] : Type _ :=
  NonemptyLowerSet (SetPart L)

/-- Level III of the general hierarchy: nonempty order filters of `SetPartIdeal L`. -/
abbrev SetPartFilter (L : Type*) [Fintype L] [DecidableEq L] : Type _ :=
  NonemptyUpperSet (SetPartIdeal L)

/-- Level I of the permutation-invariant hierarchy: integer partitions of `n`. -/
abbrev IntPart (n : ℕ) : Type _ := Nat.Partition n

/-- Level II of the permutation-invariant hierarchy: nonempty order ideals of `IntPart n`. -/
abbrev IntPartIdeal (n : ℕ) : Type _ := NonemptyLowerSet (IntPart n)

/-- Level III of the permutation-invariant hierarchy: nonempty order filters of `IntPartIdeal n`. -/
abbrev IntPartFilter (n : ℕ) : Type _ := NonemptyUpperSet (IntPartIdeal n)

/-- Equivalence between `NonemptyLowerSet P` and nonempty downward-closed `Finset P`s. -/
noncomputable def nonemptyLowerSetFinsetEquiv (P : Type*) [Fintype P] [Preorder P] :
    NonemptyLowerSet P ≃
      { A : Finset P // (∀ a ∈ A, ∀ b : P, b ≤ a → b ∈ A) ∧ A.Nonempty } := by
  classical
  exact
    { toFun := fun s => ⟨Finset.univ.filter (· ∈ s),
        ⟨fun _ ha b hba => by
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨Finset.mem_univ b, s.lower hba ha.2⟩,
        by
          obtain ⟨x, hx⟩ := s.nonempty
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩⟩⟩
      invFun := fun A => ⟨⟨(A.1 : Set P), fun _ _ hba ha => A.2.1 _ ha _ hba⟩, A.2.2⟩
      left_inv := fun s => NonemptyLowerSet.ext_set (by
        ext x
        simp only [coe_filter, mem_univ, true_and, SetLike.setOfPred_mem_eq, SetLike.mem_coe]
        rfl)
      right_inv := fun A => Subtype.ext (by
        ext x
        simp only [Finset.mem_filter, mem_univ, true_and]
        rfl) }

/-- Equivalence between `NonemptyUpperSet P` and nonempty upward-closed `Finset P`s. -/
noncomputable def nonemptyUpperSetFinsetEquiv (P : Type*) [Fintype P] [Preorder P] :
    NonemptyUpperSet P ≃
      { A : Finset P // (∀ a ∈ A, ∀ b : P, a ≤ b → b ∈ A) ∧ A.Nonempty } := by
  classical
  exact
    { toFun := fun s => ⟨Finset.univ.filter (· ∈ s),
        ⟨fun _ ha b hab => by
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨Finset.mem_univ b, s.upper hab ha.2⟩,
        by
          obtain ⟨x, hx⟩ := s.nonempty
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩⟩⟩
      invFun := fun A => ⟨⟨(A.1 : Set P), fun _ _ hab ha => A.2.1 _ ha _ hab⟩, A.2.2⟩
      left_inv := fun s => NonemptyUpperSet.ext_set (by
        ext x
        simp only [coe_filter, mem_univ, true_and, SetLike.setOfPred_mem_eq, SetLike.mem_coe]
        rfl)
      right_inv := fun A => Subtype.ext (by
        ext x
        simp only [Finset.mem_filter, mem_univ, true_and]
        rfl) }

/-- Decidable equality on `NonemptyLowerSet P` for finite `P`. -/
noncomputable scoped instance instDecidableEqNonemptyLowerSet (P : Type*) [Fintype P]
    [DecidableEq P] [Preorder P] :
    DecidableEq (NonemptyLowerSet P) :=
  Equiv.decidableEq (nonemptyLowerSetFinsetEquiv P)

/-- Fintype instance on `NonemptyLowerSet P` for finite `P`. -/
noncomputable scoped instance instFintypeNonemptyLowerSet (P : Type*) [Fintype P]
    [DecidableEq P] [Preorder P] [DecidableRel (· ≤ · : P → P → Prop)] :
    Fintype (NonemptyLowerSet P) :=
  Fintype.ofEquiv _ (nonemptyLowerSetFinsetEquiv P).symm

/-- Decidable equality on `NonemptyUpperSet P` for finite `P`. -/
noncomputable scoped instance instDecidableEqNonemptyUpperSet (P : Type*) [Fintype P]
    [DecidableEq P] [Preorder P] :
    DecidableEq (NonemptyUpperSet P) :=
  Equiv.decidableEq (nonemptyUpperSetFinsetEquiv P)

/-- Fintype instance on `NonemptyUpperSet P` for finite `P`. -/
noncomputable scoped instance instFintypeNonemptyUpperSet (P : Type*) [Fintype P]
    [DecidableEq P] [Preorder P] [DecidableRel (· ≤ · : P → P → Prop)] :
    Fintype (NonemptyUpperSet P) :=
  Fintype.ofEquiv _ (nonemptyUpperSetFinsetEquiv P).symm

/-- Decidable `≤` relation on `NonemptyLowerSet P` for finite `P`. -/
noncomputable scoped instance instDecidableLENonemptyLowerSet (P : Type*) [Fintype P]
    [Preorder P] :
    DecidableRel (· ≤ · : NonemptyLowerSet P → NonemptyLowerSet P → Prop) := by
  classical
  exact fun s t => decidable_of_iff (∀ x : P, x ∈ s → x ∈ t) Iff.rfl

/-- Decidable `≤` relation on `NonemptyUpperSet P` for finite `P`. -/
noncomputable scoped instance instDecidableLENonemptyUpperSet (P : Type*) [Fintype P]
    [Preorder P] :
    DecidableRel (· ≤ · : NonemptyUpperSet P → NonemptyUpperSet P → Prop) := by
  classical
  exact fun s t => decidable_of_iff (∀ x : P, x ∈ s → x ∈ t) Iff.rfl

/-- Decidable `≤` relation on `IntPart n`. -/
noncomputable scoped instance instDecidableLEIntPart (n : ℕ) :
    DecidableRel (· ≤ · : IntPart n → IntPart n → Prop) :=
  fun p q => decidable_of_iff
    (∃ (υ ξ : Finpartition (Finset.univ : Finset (Fin n))),
      castPartition (Fintype.card_fin n) (setPartType υ) = p ∧
      castPartition (Fintype.card_fin n) (setPartType ξ) = q ∧ υ ≤ ξ)
    (intPartRefines_def p q).symm

/-- Principal Level III filter $\uparrow\{\downarrow\{\xi\}\}$ labeling strictly
$\xi$-uncorrelated states for $\xi \in P_{\mathrm{I}}$. -/
def strictUncorrFilter {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) :
    SetPartFilter L :=
  principalUpper (principalLower ξ)

/-- Membership in `strictUncorrFilter ξ`. -/
@[simp, grind =]
theorem mem_strictUncorrFilter_iff {L : Type*} [Fintype L] [DecidableEq L]
    {ξ : SetPart L} {ξI : SetPartIdeal L} :
    ξI ∈ strictUncorrFilter ξ ↔ principalLower ξ ≤ ξI :=
  Iff.rfl

/-- Inclusion of strict partial correlation filters reverses set-partition refinement. -/
theorem strictUncorrFilter_le_iff {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} :
    strictUncorrFilter ξ ≤ strictUncorrFilter υ ↔ υ ≤ ξ := by
  refine ⟨fun h => ?_, fun h ξI hξ => ?_⟩
  · exact (h (NonemptyUpperSet.mem_principalUpper_iff.mpr le_rfl))
      (NonemptyLowerSet.mem_principalLower_iff.mpr le_rfl)
  · exact NonemptyUpperSet.mem_principalUpper_iff.mpr
      (fun ζ hζ => (NonemptyUpperSet.mem_principalUpper_iff.mp hξ) (hζ.trans h))

/-- Order embedding $(P_{\mathrm{I}})^\partial \hookrightarrow P_{\mathrm{III}}$ sending a set
partition $\xi$ to $\uparrow\{\downarrow\{\xi\}\}$. -/
def strictUncorrFilterOrderEmbedding (L : Type*) [Fintype L] [DecidableEq L] :
    (SetPart L)ᵒᵈ ↪o SetPartFilter L where
  toFun x := strictUncorrFilter (OrderDual.ofDual x)
  inj' x y h := by
    have hxy : OrderDual.ofDual x ≤ OrderDual.ofDual y :=
      strictUncorrFilter_le_iff.mp h.symm.le
    have hyx : OrderDual.ofDual y ≤ OrderDual.ofDual x :=
      strictUncorrFilter_le_iff.mp h.le
    exact OrderDual.ofDual.injective (le_antisymm hxy hyx)
  map_rel_iff' {x y} := by
    change strictUncorrFilter (OrderDual.ofDual x) ≤ strictUncorrFilter (OrderDual.ofDual y) ↔
      OrderDual.ofDual y ≤ OrderDual.ofDual x
    exact strictUncorrFilter_le_iff

/-- Order isomorphism $(P_{\mathrm{I}})^\partial \simeq P_{\mathrm{III}*}$ onto the range of
strict partial correlation filters. -/
noncomputable def strictUncorrFilterOrderIso (L : Type*) [Fintype L] [DecidableEq L] :
    (SetPart L)ᵒᵈ ≃o Set.range (strictUncorrFilter (L := L)) where
  toEquiv := Equiv.ofInjective _ (strictUncorrFilterOrderEmbedding L).injective
  map_rel_iff' := (strictUncorrFilterOrderEmbedding L).map_rel_iff

end Hierarchies

/-! ### Section 2: Symmetric group action, general coarsening, and Level II/III maps -/

section PermAndQuotients

private def finsetOrderIso {α β : Type*} (e : α ≃ β) : Finset α ≃o Finset β where
  toEquiv := Equiv.finsetCongr e
  map_rel_iff' := Finset.map_subset_map

private def mapSetPart {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ξ : SetPart α) : SetPart β :=
  (ξ.map (finsetOrderIso e)).copy (by
    ext x
    change x ∈ (Finset.univ : Finset α).map e.toEmbedding ↔ x ∈ (Finset.univ : Finset β)
    simp)

private lemma parts_mapSetPart {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (ξ : SetPart α) :
    (mapSetPart e ξ).parts = ξ.parts.map (finsetOrderIso e).toEquiv.toEmbedding :=
  rfl

private lemma mapSetPart_le_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (υ ξ : SetPart α) :
    mapSetPart e υ ≤ mapSetPart e ξ ↔ υ ≤ ξ := by
  constructor
  · intro h B hB
    obtain ⟨C, hC, hBC⟩ := h (Finset.mem_map_of_mem _ hB)
    rw [parts_mapSetPart, Finset.mem_map] at hC
    obtain ⟨A, hA, rfl⟩ := hC
    exact ⟨A, hA, (finsetOrderIso e).map_rel_iff.mp hBC⟩
  · intro h B hB
    rw [parts_mapSetPart, Finset.mem_map] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    obtain ⟨C, hC, hAC⟩ := h hA
    exact ⟨(finsetOrderIso e) C, Finset.mem_map_of_mem _ hC,
      (finsetOrderIso e).map_rel_iff.mpr hAC⟩

private lemma setPartType_mapSetPart_parts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (ξ : SetPart α) :
    (setPartType (mapSetPart e ξ)).parts = (setPartType ξ).parts := by
  simp only [setPartType_parts, parts_mapSetPart, Finset.map_val, Multiset.map_map,
    Function.comp_def]
  change Multiset.map (fun x => #(x.map e.toEmbedding)) ξ.parts.val =
    Multiset.map Finset.card ξ.parts.val
  simp [Finset.card_map]

private lemma parts_castPartition {m n : ℕ} (h : m = n) (p : Nat.Partition m) :
    (castPartition h p).parts = p.parts :=
  rfl

private lemma castPartition_inj' {m n : ℕ} (h : m = n) {p q : Nat.Partition m}
    (hpq : castPartition h p = castPartition h q) : p = q :=
  Nat.Partition.ext (congrArg (@Nat.Partition.parts n) hpq)

/-- Action of a subsystem permutation $\sigma \in \mathfrak{S}(L)$ on a set partition
$\xi \in P_{\mathrm{I}}$. -/
def permSetPart {L : Type*} [Fintype L] [DecidableEq L] (σ : Equiv.Perm L) (ξ : SetPart L) :
    SetPart L :=
  (ξ.map ⟨Equiv.finsetCongr σ, Finset.map_subset_map⟩).copy (by
    ext x
    change x ∈ (Finset.univ : Finset L).map σ.toEmbedding ↔ x ∈ (Finset.univ : Finset L)
    simp)

/-- Blocks of `permSetPart σ ξ` are images of blocks of `ξ` under `σ`. -/
@[simp]
theorem parts_permSetPart {L : Type*} [Fintype L] [DecidableEq L]
    (σ : Equiv.Perm L) (ξ : SetPart L) :
    (permSetPart σ ξ).parts = ξ.parts.map (Equiv.finsetCongr σ).toEmbedding :=
  rfl

/-- Membership characterization for blocks of `permSetPart σ ξ`. -/
theorem mem_parts_permSetPart_iff {L : Type*} [Fintype L] [DecidableEq L]
    (σ : Equiv.Perm L) (ξ : SetPart L) {B : Finset L} :
    B ∈ (permSetPart σ ξ).parts ↔ ∃ A ∈ ξ.parts, A.map σ.toEmbedding = B := by
  rw [parts_permSetPart, Finset.mem_map]
  rfl

/-- Identity permutation acts trivially on `SetPart L`. -/
@[simp]
theorem permSetPart_one {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) :
    permSetPart (1 : Equiv.Perm L) ξ = ξ := by
  ext B
  rw [mem_parts_permSetPart_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    convert hA
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_def, Equiv.refl_apply,
      exists_eq_right]
  · intro hB
    refine ⟨B, hB, ?_⟩
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_def, Equiv.refl_apply,
      exists_eq_right]

/-- Composition law for `permSetPart`. -/
@[simp]
theorem permSetPart_mul {L : Type*} [Fintype L] [DecidableEq L]
    (σ τ : Equiv.Perm L) (ξ : SetPart L) :
    permSetPart (σ * τ) ξ = permSetPart σ (permSetPart τ ξ) := by
  ext B
  simp only [mem_parts_permSetPart_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map τ.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    rw [Finset.map_map]
    rfl
  · rintro ⟨C, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨A, hA, ?_⟩
    rw [Finset.map_map]
    rfl

/-- `MulAction` of `Equiv.Perm L` on `SetPart L` via `permSetPart`. -/
scoped instance instMulActionPermSetPart (L : Type*) [Fintype L] [DecidableEq L] :
    MulAction (Equiv.Perm L) (SetPart L) where
  smul := permSetPart
  one_smul := permSetPart_one
  mul_smul := permSetPart_mul

/-- Unfolding of scalar multiplication `σ • ξ` as `permSetPart σ ξ`. -/
@[simp, grind =]
theorem permSetPart_smul_def {L : Type*} [Fintype L] [DecidableEq L]
    (σ : Equiv.Perm L) (ξ : SetPart L) :
    σ • ξ = permSetPart σ ξ :=
  rfl

/-- Permuting subsystems preserves the integer partition type: `setPartType (permSetPart σ ξ) =
setPartType ξ`. -/
@[simp]
theorem setPartType_permSetPart {L : Type*} [Fintype L] [DecidableEq L]
    (σ : Equiv.Perm L) (ξ : SetPart L) :
    setPartType (permSetPart σ ξ) = setPartType ξ :=
  Nat.Partition.ext (setPartType_mapSetPart_parts σ ξ)

/-- Permuting subsystems preserves and reflects set-partition refinement. -/
@[simp]
theorem permSetPart_le_iff {L : Type*} [Fintype L] [DecidableEq L]
    (σ : Equiv.Perm L) (υ ξ : SetPart L) :
    permSetPart σ υ ≤ permSetPart σ ξ ↔ υ ≤ ξ :=
  mapSetPart_le_iff σ υ ξ

/-- Order automorphism of `SetPart L` induced by `σ : Equiv.Perm L`. -/
def permSetPartOrderIso {L : Type*} [Fintype L] [DecidableEq L] (σ : Equiv.Perm L) :
    SetPart L ≃o SetPart L where
  toFun := permSetPart σ
  invFun := permSetPart σ⁻¹
  left_inv ξ := by simp [← permSetPart_mul]
  right_inv ξ := by simp [← permSetPart_mul]
  map_rel_iff' {υ ξ} := permSetPart_le_iff σ υ ξ

private lemma exists_equiv_of_map_card_eq {α : Type*} :
    ∀ (k : ℕ) {s t : Finset (Finset α)},
      s.card = k → s.val.map Finset.card = t.val.map Finset.card →
      ∃ e : s ≃ t, ∀ x : s, x.1.card = (e x).1.card
  | 0, s, t, hs, h => by
      obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
      obtain rfl : t = ∅ := Finset.card_eq_zero.mp (by
        have hcard : (t.val.map Finset.card).card = 0 := by simp [← h]
        rwa [Multiset.card_map, ← Finset.card_def] at hcard)
      exact ⟨Equiv.equivOfIsEmpty _ _, fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  | k + 1, s, t, hs, h => by
      classical
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨b, hb, hfab⟩ :=
        Multiset.mem_map.mp (h ▸ Multiset.mem_map_of_mem Finset.card ha)
      have hmap_erase :
          (s.erase a).val.map Finset.card = (t.erase b).val.map Finset.card := by
        have hs_val : a ::ₘ (s.erase a).val = s.val :=
          (Finset.insert_val_of_notMem (Finset.notMem_erase a s)).symm.trans
            (congrArg Finset.val (Finset.insert_erase ha))
        have ht_val : b ::ₘ (t.erase b).val = t.val :=
          (Finset.insert_val_of_notMem (Finset.notMem_erase b t)).symm.trans
            (congrArg Finset.val (Finset.insert_erase hb))
        refine (Multiset.cons_inj_right a.card).mp ?_
        calc a.card ::ₘ (s.erase a).val.map Finset.card
            = s.val.map Finset.card := by rw [← hs_val, Multiset.map_cons]
          _ = t.val.map Finset.card := h
          _ = a.card ::ₘ (t.erase b).val.map Finset.card := by
              rw [← ht_val, Multiset.map_cons, hfab]
      obtain ⟨e', he'⟩ := exists_equiv_of_map_card_eq k
        (by have := Finset.card_erase_add_one ha; omega) hmap_erase
      let toFun : s → t := fun x => if hx : x.1 = a then ⟨b, hb⟩ else
        ⟨(e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
          Finset.erase_subset b t (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
      let invFun : t → s := fun y => if hy : y.1 = b then ⟨a, ha⟩ else
        ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
          Finset.erase_subset a s (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
      refine ⟨⟨toFun, invFun, fun x => ?_, fun y => ?_⟩, fun x => ?_⟩
      · dsimp only [toFun, invFun]; split_ifs with hx hy hy
        · exact Subtype.ext hx.symm
        · exact absurd rfl hy
        · exact absurd hy
            (Finset.mem_erase.mp (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2).1
        · ext; simp
      · dsimp only [toFun, invFun]; split_ifs with hy hx hx
        · exact Subtype.ext hy.symm
        · exact absurd rfl hx
        · exact absurd hx
            (Finset.mem_erase.mp (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2).1
        · ext; simp
      · dsimp only [Equiv.coe_fn_mk, toFun]; split_ifs with hx
        · rw [hx, hfab]
        · exact he' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

private def equivFinsetUnivGeneral (L : Type*) [Fintype L] :
    L ≃ (Finset.univ : Finset L) :=
  ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩

/-- Transitivity of the `Equiv.Perm L` action on fibers of `setPartType`: any two set
partitions of `L` with the same integer partition type are related by a permutation of `L`. -/
theorem exists_permSetPart_of_setPartType_eq {L : Type*} [Fintype L] [DecidableEq L]
    {ξ₁ ξ₂ : SetPart L} (h : setPartType ξ₁ = setPartType ξ₂) :
    ∃ σ : Equiv.Perm L, permSetPart σ ξ₁ = ξ₂ := by
  classical
  obtain ⟨ePart, hcard⟩ :=
    exists_equiv_of_map_card_eq ξ₁.parts.card rfl (congrArg Nat.Partition.parts h)
  let eFiber : ∀ B : ξ₁.parts, B.1 ≃ (ePart B).1 :=
    fun B => Fintype.equivOfCardEq (by simpa using hcard B)
  let σ : Equiv.Perm L :=
    (equivFinsetUnivGeneral L).trans (ξ₁.equivSigmaParts.trans
      ((Equiv.sigmaCongr ePart eFiber).trans
        (ξ₂.equivSigmaParts.symm.trans (equivFinsetUnivGeneral L).symm)))
  have hσ_apply : ∀ (B : ξ₁.parts) (x : L) (hx : x ∈ B.1),
      σ x = (eFiber B ⟨x, hx⟩).1 := by
    intro B x hx
    obtain rfl : B = ⟨ξ₁.part x, ξ₁.part_mem.2 (Finset.mem_univ x)⟩ :=
      Subtype.ext (ξ₁.part_eq_of_mem B.2 hx).symm
    rfl
  have himg : ∀ B : ξ₁.parts, B.1.map σ.toEmbedding = (ePart B).1 := by
    intro B; ext y; rw [Finset.mem_map]; refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩; change σ x ∈ (ePart B).1; rw [hσ_apply B x hx]
      exact (eFiber B ⟨x, hx⟩).2
    · obtain ⟨⟨x, hx⟩, hxy⟩ := (eFiber B).surjective ⟨y, hy⟩
      exact ⟨x, hx, by change σ x = y; rw [hσ_apply B x hx, hxy]⟩
  refine ⟨σ, Finpartition.ext ?_⟩
  ext C
  rw [mem_parts_permSetPart_iff]
  refine ⟨?_, fun hC => ?_⟩
  · rintro ⟨B, hB, rfl⟩
    rw [himg ⟨B, hB⟩]
    exact (ePart ⟨B, hB⟩).2
  · obtain ⟨B, hB⟩ := ePart.surjective ⟨C, hC⟩
    exact ⟨B.1, B.2, by rw [himg B, hB]⟩

/-- Surjectivity of `setPartType` for an arbitrary finite type `L`. -/
theorem setPartType_surjective_general {L : Type*} [Fintype L] [DecidableEq L] :
    Function.Surjective (setPartType (L := L)) := by
  classical
  intro p
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  obtain ⟨ξ₀, hξ₀⟩ := setPartType_surjective p
  refine ⟨mapSetPart e ξ₀, Nat.Partition.ext ?_⟩
  rw [setPartType_mapSetPart_parts]
  exact (parts_castPartition (Fintype.card_fin (Fintype.card L)) (setPartType ξ₀)).symm.trans
    (congrArg Nat.Partition.parts hξ₀)

/-- Equivalence between integer-partition refinement and `coarsenRel setPartType` on an
arbitrary finite type `L`. -/
theorem setPartType_le_iff_coarsenRel {L : Type*} [Fintype L] [DecidableEq L]
    (b' a' : IntPart (Fintype.card L)) :
    b' ≤ a' ↔ coarsenRel (setPartType (L := L)) b' a' := by
  classical
  let e : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  rw [coarsenRel_iff]
  constructor
  · intro hba
    obtain ⟨υ₀, ξ₀, hυ₀, hξ₀, hle⟩ := (intPartRefines_def b' a').mp hba
    refine ⟨mapSetPart e.symm ξ₀, Nat.Partition.ext ?_, mapSetPart e.symm υ₀,
      Nat.Partition.ext ?_, (mapSetPart_le_iff e.symm υ₀ ξ₀).mpr hle⟩
    · rw [setPartType_mapSetPart_parts]
      exact (parts_castPartition _ (setPartType ξ₀)).symm.trans
        (congrArg Nat.Partition.parts hξ₀)
    · rw [setPartType_mapSetPart_parts]
      exact (parts_castPartition _ (setPartType υ₀)).symm.trans
        (congrArg Nat.Partition.parts hυ₀)
  · rintro ⟨ξ, rfl, υ, rfl, hle⟩
    refine (intPartRefines_def _ _).mpr ⟨mapSetPart e υ, mapSetPart e ξ, Nat.Partition.ext ?_,
      Nat.Partition.ext ?_, (mapSetPart_le_iff e υ ξ).mpr hle⟩
    · rw [parts_castPartition, setPartType_mapSetPart_parts]
    · rw [parts_castPartition, setPartType_mapSetPart_parts]

/-- Monotonicity of `setPartType` on an arbitrary finite type `L`. -/
theorem setPartType_mono_general {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : υ ≤ ξ) :
    setPartType υ ≤ setPartType ξ :=
  (setPartType_le_iff_coarsenRel (setPartType υ) (setPartType ξ)).mpr (coarsen_monotone _ h)

/-- Downward fiber density `DensD` of `setPartType` on an arbitrary finite type `L`. -/
theorem setPartType_densD_general {L : Type*} [Fintype L] [DecidableEq L] :
    DensD (setPartType (L := L)) := by
  intro a' b' hba ξ hξ
  obtain ⟨ξ₁, hξ₁, υ₁, hυ₁, hle⟩ := hba
  obtain ⟨σ, hσ⟩ := exists_permSetPart_of_setPartType_eq (hξ₁.trans hξ.symm)
  exact ⟨permSetPart σ υ₁, (setPartType_permSetPart σ υ₁).trans hυ₁,
    hσ ▸ (permSetPart_le_iff σ υ₁ ξ₁).mpr hle⟩

/-- Upward fiber density `DensU` of `setPartType` on an arbitrary finite type `L`. -/
theorem setPartType_densU_general {L : Type*} [Fintype L] [DecidableEq L] :
    DensU (setPartType (L := L)) := by
  intro a' b' hba υ hυ
  obtain ⟨ξ₁, hξ₁, υ₁, hυ₁, hle⟩ := hba
  obtain ⟨σ, hσ⟩ := exists_permSetPart_of_setPartType_eq (hυ₁.trans hυ.symm)
  exact ⟨permSetPart σ ξ₁, (setPartType_permSetPart σ ξ₁).trans hξ₁,
    hσ ▸ (permSetPart_le_iff σ υ₁ ξ₁).mpr hle⟩

/-- Fiber solidity `Sol` of `setPartType` on an arbitrary finite type `L`. -/
theorem setPartType_sol_general {L : Type*} [Fintype L] [DecidableEq L] :
    Sol (setPartType (L := L)) := by
  intro ξ υ ζ hζυ hυξ hζξ
  have hcard_eq : ζ.parts.card = ξ.parts.card := by
    have hp := congrArg (@Nat.Partition.parts (Fintype.card L)) hζξ
    simpa [card_setPartType_parts] using congrArg Multiset.card hp
  rw [Finpartition.eq_of_le_of_card_parts_le hυξ ((Finpartition.card_mono hζυ).trans_eq hcard_eq)]

/-- Level II quotient map $s : P_{\mathrm{II}} \to \hat{P}_{\mathrm{II}}$ sending a nonempty
set-partition ideal $\boldsymbol{\xi}$ to the ideal of types $\{s(\xi) \mid \xi \in
\boldsymbol{\xi}\}$. -/
def typeII {L : Type*} [Fintype L] [DecidableEq L] :
    SetPartIdeal L → IntPartIdeal (Fintype.card L) :=
  downSetPushforward (setPartType (L := L)) setPartType_le_iff_coarsenRel
    setPartType_densD_general

/-- Underlying-set image formula for `typeII`. -/
@[simp]
theorem coe_typeII {L : Type*} [Fintype L] [DecidableEq L] (ξI : SetPartIdeal L) :
    (typeII ξI : Set (IntPart (Fintype.card L))) = setPartType '' (ξI : Set (SetPart L)) :=
  rfl

/-- Membership characterization for `typeII ξI`. -/
@[simp, grind =]
theorem mem_typeII_iff {L : Type*} [Fintype L] [DecidableEq L]
    {ξI : SetPartIdeal L} {p : IntPart (Fintype.card L)} :
    p ∈ typeII ξI ↔ ∃ ξ ∈ ξI, setPartType ξ = p :=
  Iff.rfl

/-- Surjectivity of `typeII`: $s(P_{\mathrm{II}}) = \hat{P}_{\mathrm{II}}$. -/
theorem typeII_surjective {L : Type*} [Fintype L] [DecidableEq L] :
    Function.Surjective (typeII (L := L)) :=
  downSetPushforward_surjective (setPartType (L := L)) setPartType_surjective_general
    setPartType_le_iff_coarsenRel setPartType_densD_general

/-- Direct image of `Set.univ` under `typeII` is `Set.univ`. -/
theorem image_univ_typeII {L : Type*} [Fintype L] [DecidableEq L] :
    typeII '' (Set.univ : Set (SetPartIdeal L)) = Set.univ :=
  Set.image_univ_of_surjective typeII_surjective

/-- Equivalence between inclusion in `IntPartIdeal` and `coarsenRel typeII`. -/
theorem coarsenRel_typeII_iff {L : Type*} [Fintype L] [DecidableEq L]
    (b' a' : IntPartIdeal (Fintype.card L)) :
    coarsenRel (typeII (L := L)) b' a' ↔ b' ≤ a' :=
  coarsenRel_downSetPushforward_iff (setPartType (L := L)) setPartType_surjective_general
    setPartType_le_iff_coarsenRel setPartType_densD_general b' a'

/-- Monotonicity of `typeII`. -/
theorem typeII_mono {L : Type*} [Fintype L] [DecidableEq L] :
    Monotone (typeII (L := L)) :=
  coarsen_monotone_of_iff (typeII (L := L)) (fun b' a' => (coarsenRel_typeII_iff b' a').symm)

/-- Downward fiber density `DensD` of `typeII`. -/
theorem typeII_densD {L : Type*} [Fintype L] [DecidableEq L] :
    DensD (typeII (L := L)) :=
  downSetPushforward_densD (setPartType (L := L)) setPartType_surjective_general
    setPartType_le_iff_coarsenRel setPartType_densD_general

/-- Upward fiber density `DensU` of `typeII`. -/
theorem typeII_densU {L : Type*} [Fintype L] [DecidableEq L] :
    DensU (typeII (L := L)) :=
  downSetPushforward_densU (setPartType (L := L)) setPartType_surjective_general
    setPartType_le_iff_coarsenRel setPartType_densD_general

/-- Fiber solidity `Sol` of `typeII`. -/
theorem typeII_sol {L : Type*} [Fintype L] [DecidableEq L] :
    Sol (typeII (L := L)) :=
  downSetPushforward_sol (setPartType (L := L)) setPartType_le_iff_coarsenRel
    setPartType_densD_general

/-- Level III quotient map $s : P_{\mathrm{III}} \to \hat{P}_{\mathrm{III}}$ sending a nonempty
filter $\underline{\boldsymbol{\xi}}$ to $\{s(\boldsymbol{\xi}) \mid \boldsymbol{\xi} \in
\underline{\boldsymbol{\xi}}\}$. -/
def typeIII {L : Type*} [Fintype L] [DecidableEq L] :
    SetPartFilter L → IntPartFilter (Fintype.card L) :=
  upSetPushforward (typeII (L := L)) (fun b' a' => (coarsenRel_typeII_iff b' a').symm)
    typeII_densU

/-- Underlying-set image formula for `typeIII`. -/
@[simp]
theorem coe_typeIII {L : Type*} [Fintype L] [DecidableEq L] (ξF : SetPartFilter L) :
    (typeIII ξF : Set (IntPartIdeal (Fintype.card L))) = typeII '' (ξF : Set (SetPartIdeal L)) :=
  rfl

/-- Membership characterization for `typeIII ξF`. -/
@[simp, grind =]
theorem mem_typeIII_iff {L : Type*} [Fintype L] [DecidableEq L]
    {ξF : SetPartFilter L} {pI : IntPartIdeal (Fintype.card L)} :
    pI ∈ typeIII ξF ↔ ∃ ξI ∈ ξF, typeII ξI = pI :=
  Iff.rfl

/-- Surjectivity of `typeIII`: $s(P_{\mathrm{III}}) = \hat{P}_{\mathrm{III}}$. -/
theorem typeIII_surjective {L : Type*} [Fintype L] [DecidableEq L] :
    Function.Surjective (typeIII (L := L)) :=
  upSetPushforward_surjective (typeII (L := L)) typeII_surjective
    (fun b' a' => (coarsenRel_typeII_iff b' a').symm) typeII_densU

/-- Direct image of `Set.univ` under `typeIII` is `Set.univ`. -/
theorem image_univ_typeIII {L : Type*} [Fintype L] [DecidableEq L] :
    typeIII '' (Set.univ : Set (SetPartFilter L)) = Set.univ :=
  Set.image_univ_of_surjective typeIII_surjective

/-- Equivalence between inclusion in `IntPartFilter` and `coarsenRel typeIII`. -/
theorem coarsenRel_typeIII_iff {L : Type*} [Fintype L] [DecidableEq L]
    (bF aF : IntPartFilter (Fintype.card L)) :
    coarsenRel (typeIII (L := L)) bF aF ↔ bF ≤ aF :=
  coarsenRel_upSetPushforward_iff (typeII (L := L)) typeII_surjective
    (fun b' a' => (coarsenRel_typeII_iff b' a').symm) typeII_densU bF aF

/-- Monotonicity of `typeIII`. -/
theorem typeIII_mono {L : Type*} [Fintype L] [DecidableEq L] :
    Monotone (typeIII (L := L)) :=
  coarsen_monotone_of_iff (typeIII (L := L)) (fun bF aF => (coarsenRel_typeIII_iff bF aF).symm)

/-- Downward fiber density `DensD` of `typeIII`. -/
theorem typeIII_densD {L : Type*} [Fintype L] [DecidableEq L] :
    DensD (typeIII (L := L)) :=
  upSetPushforward_densD (typeII (L := L)) typeII_surjective
    (fun b' a' => (coarsenRel_typeII_iff b' a').symm) typeII_densU

/-- Upward fiber density `DensU` of `typeIII`. -/
theorem typeIII_densU {L : Type*} [Fintype L] [DecidableEq L] :
    DensU (typeIII (L := L)) :=
  upSetPushforward_densU (typeII (L := L)) typeII_surjective
    (fun b' a' => (coarsenRel_typeII_iff b' a').symm) typeII_densU

/-- Fiber solidity `Sol` of `typeIII`. -/
theorem typeIII_sol {L : Type*} [Fintype L] [DecidableEq L] :
    Sol (typeIII (L := L)) :=
  upSetPushforward_sol (typeII (L := L)) (fun b' a' => (coarsenRel_typeII_iff b' a').symm)
    typeII_densU

/-- `typeII` commutes with forming principal down-sets. -/
@[simp]
theorem typeII_principalLower {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) :
    typeII (principalLower ξ) = principalLower (setPartType ξ) :=
  downSetPushforward_principalLower (setPartType (L := L)) setPartType_le_iff_coarsenRel
    setPartType_densD_general ξ

/-- `typeII` commutes with forming nonempty down-closures: $s(\downarrow S) = \downarrow s(S)$. -/
theorem typeII_lowerClosureSet {L : Type*} [Fintype L] [DecidableEq L]
    (S : Set (SetPart L)) (hS : S.Nonempty) :
    typeII (lowerClosureSet S hS) = lowerClosureSet (setPartType '' S) (hS.image setPartType) := by
  apply NonemptyLowerSet.ext_set
  ext x'
  simp only [coe_typeII, NonemptyLowerSet.coe_lowerClosureSet, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨x, ⟨a, ha, hxa⟩, rfl⟩
    exact ⟨setPartType a, ⟨a, ha, rfl⟩, setPartType_mono_general hxa⟩
  · rintro ⟨a', ⟨a, ha, rfl⟩, hxa⟩
    obtain ⟨x, rfl, hxa'⟩ := setPartType_densD_general (setPartType a) x'
      ((setPartType_le_iff_coarsenRel _ _).mp hxa) a rfl
    exact ⟨x, ⟨a, ha, hxa'⟩, rfl⟩

/-- `typeIII` commutes with forming principal up-sets. -/
@[simp]
theorem typeIII_principalUpper {L : Type*} [Fintype L] [DecidableEq L] (ξI : SetPartIdeal L) :
    typeIII (principalUpper ξI) = principalUpper (typeII ξI) :=
  upSetPushforward_principalUpper (typeII (L := L))
    (fun b' a' => (coarsenRel_typeII_iff b' a').symm) typeII_densU ξI

/-- `typeIII` commutes with forming nonempty up-closures: $s(\uparrow S) = \uparrow s(S)$. -/
theorem typeIII_upperClosureSet {L : Type*} [Fintype L] [DecidableEq L]
    (S : Set (SetPartIdeal L)) (hS : S.Nonempty) :
    typeIII (upperClosureSet S hS) = upperClosureSet (typeII '' S) (hS.image typeII) := by
  apply NonemptyUpperSet.ext_set
  ext xF
  simp only [coe_typeIII, NonemptyUpperSet.coe_upperClosureSet, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨xI, ⟨aI, haI, hax⟩, rfl⟩
    exact ⟨typeII aI, ⟨aI, haI, rfl⟩, typeII_mono hax⟩
  · rintro ⟨aF, ⟨aI, haI, rfl⟩, hax⟩
    obtain ⟨xI, rfl, hax'⟩ := typeII_densU xF (typeII aI)
      ((coarsenRel_typeII_iff _ _).mpr hax) aI rfl
    exact ⟨xI, ⟨aI, haI, hax'⟩, rfl⟩

/-- Commutativity of the three-level hierarchy diagram across Levels I, II, and III. -/
theorem threeLevel_diagram_commutes (L : Type*) [Fintype L] [DecidableEq L] :
    (∀ (S : Set (SetPart L)) (hS : S.Nonempty),
      typeII (lowerClosureSet S hS) =
        lowerClosureSet (setPartType '' S) (hS.image setPartType)) ∧
    (∀ (S : Set (SetPartIdeal L)) (hS : S.Nonempty),
      typeIII (upperClosureSet S hS) =
        upperClosureSet (typeII '' S) (hS.image typeII)) ∧
    Set.range (setPartType (L := L)) = Set.univ ∧
    Set.range (typeII (L := L)) = Set.univ ∧
    Set.range (typeIII (L := L)) = Set.univ :=
  ⟨typeII_lowerClosureSet, typeIII_upperClosureSet,
    Set.range_eq_univ.mpr setPartType_surjective_general,
    Set.range_eq_univ.mpr typeII_surjective,
    Set.range_eq_univ.mpr typeIII_surjective⟩

/-- Canonical order embedding $\hat{P}_{\mathrm{II}} \hookrightarrow P_{\mathrm{II}}$ sending
$\hat{\boldsymbol{\xi}}$ to $\bigvee s^{-1}(\hat{\boldsymbol{\xi}}) = \{\xi \in P_{\mathrm{I}}
\mid s(\xi) \in \hat{\boldsymbol{\xi}}\}$. -/
def embedII {L : Type*} [Fintype L] [DecidableEq L] :
    IntPartIdeal (Fintype.card L) ↪o SetPartIdeal L :=
  downSetOrderEmbedding (setPartType (L := L)) setPartType_surjective_general
    (coarsen_monotone_of_iff (setPartType (L := L)) setPartType_le_iff_coarsenRel)

/-- Membership characterization for `embedII pI`: `ξ ∈ embedII pI ↔ setPartType ξ ∈ pI`. -/
@[simp, grind =]
theorem mem_embedII_iff {L : Type*} [Fintype L] [DecidableEq L]
    (pI : IntPartIdeal (Fintype.card L)) {ξ : SetPart L} :
    ξ ∈ embedII pI ↔ setPartType ξ ∈ pI :=
  mem_downSetEmbed_iff (setPartType (L := L)) setPartType_surjective_general
    (coarsen_monotone_of_iff (setPartType (L := L)) setPartType_le_iff_coarsenRel) pI

/-- Right-inverse identity `typeII (embedII pI) = pI`. -/
@[simp]
theorem typeII_embedII {L : Type*} [Fintype L] [DecidableEq L]
    (pI : IntPartIdeal (Fintype.card L)) :
    typeII (embedII pI) = pI :=
  downSetPushforward_downSetEmbed (setPartType (L := L)) setPartType_surjective_general
    setPartType_le_iff_coarsenRel setPartType_densD_general pI

/-- Supremum characterization of `embedII pI` as $\bigvee s^{-1}(\hat{\boldsymbol{\xi}})$. -/
theorem embedII_eq_sSup_preimage {L : Type*} [Fintype L] [DecidableEq L]
    (pI : IntPartIdeal (Fintype.card L)) :
    embedII pI = sSup {ξI : SetPartIdeal L | typeII ξI = pI} := by
  have heq : {ξI : SetPartIdeal L | setPartType '' (ξI : Set (SetPart L)) = (pI : Set _)} =
      {ξI : SetPartIdeal L | typeII ξI = pI} := by
    ext ξI
    simp only [Set.mem_ofPred_eq, ← coe_typeII]
    exact SetLike.coe_set_eq
  rw [← heq]
  exact downSetEmbed_eq_sSup (setPartType (L := L)) setPartType_surjective_general
    (coarsen_monotone_of_iff (setPartType (L := L)) setPartType_le_iff_coarsenRel) pI

/-- Principal-ideal preimage identity $\bigvee s^{-1}(\downarrow\{\hat{\xi}\}) =
\downarrow s^{-1}(\hat{\xi})$. -/
theorem labelsPpIpr {L : Type*} [Fintype L] [DecidableEq L]
    (p : IntPart (Fintype.card L)) :
    sSup {ξI : SetPartIdeal L | typeII ξI = principalLower p} =
      lowerClosureSet (setPartType ⁻¹' {p})
        (Set.preimage_singleton_nonempty.mpr (setPartType_surjective_general p)) := by
  rw [← embedII_eq_sSup_preimage]
  exact downSetEmbed_principalLower (setPartType (L := L)) setPartType_surjective_general
    setPartType_le_iff_coarsenRel setPartType_densU_general p

/-- Decomposition $\bigvee s^{-1}(\hat{\boldsymbol{\xi}}) = \bigvee_{\hat{\xi} \in
\hat{\boldsymbol{\xi}}} \downarrow s^{-1}(\hat{\xi})$. -/
theorem labelsPpII {L : Type*} [Fintype L] [DecidableEq L]
    (pI : IntPartIdeal (Fintype.card L)) :
    sSup {ξI : SetPartIdeal L | typeII ξI = pI} =
      ⨆ p ∈ (pI : Set (IntPart (Fintype.card L))),
        lowerClosureSet (setPartType ⁻¹' {p})
          (Set.preimage_singleton_nonempty.mpr (setPartType_surjective_general p)) := by
  rw [← embedII_eq_sSup_preimage]
  exact downSetEmbed_eq_iSup_principalback (setPartType (L := L)) setPartType_surjective_general
    (coarsen_monotone_of_iff (setPartType (L := L)) setPartType_le_iff_coarsenRel) pI

/-- Order isomorphism between $\hat{P}_{\mathrm{I}}$ and $\{\bigvee s^{-1}(\downarrow\{\hat{\xi}\})
\mid \hat{\xi} \in \hat{P}_{\mathrm{I}}\} \subset P_{\mathrm{II}}$. -/
theorem embedPpIPII {L : Type*} [Fintype L] [DecidableEq L]
    (q p : IntPart (Fintype.card L)) :
    q ≤ p ↔
      sSup {ξI : SetPartIdeal L | typeII ξI = principalLower q} ≤
        sSup {ξI : SetPartIdeal L | typeII ξI = principalLower p} := by
  rw [← embedII_eq_sSup_preimage, ← embedII_eq_sSup_preimage]
  exact le_iff_downSetEmbed_principalLower (setPartType (L := L)) setPartType_surjective_general
    (coarsen_monotone_of_iff (setPartType (L := L)) setPartType_le_iff_coarsenRel) q p

/-- Order isomorphism between $\hat{P}_{\mathrm{II}}$ and $\{\bigvee s^{-1}(\hat{\boldsymbol{\xi}})
\mid \hat{\boldsymbol{\xi}} \in \hat{P}_{\mathrm{II}}\} \subset P_{\mathrm{II}}$. -/
theorem embedPpIIPII {L : Type*} [Fintype L] [DecidableEq L]
    (qI pI : IntPartIdeal (Fintype.card L)) :
    qI ≤ pI ↔
      sSup {ξI : SetPartIdeal L | typeII ξI = qI} ≤
        sSup {ξI : SetPartIdeal L | typeII ξI = pI} := by
  rw [← embedII_eq_sSup_preimage, ← embedII_eq_sSup_preimage]
  exact (embedII (L := L)).le_iff_le.symm

end PermAndQuotients

/-! ### Section 3: Principal-ideal embeddings and permutation-invariant sublattice -/

section PinvSublattice

/-- Principal down-set order embedding $P \hookrightarrow \mathcal{O}_\downarrow(P) \setminus
\{\emptyset\}$ for any partial order $P$. -/
def principalLowerOrderEmbedding (P : Type*) [PartialOrder P] : P ↪o NonemptyLowerSet P where
  toFun := principalLower
  inj' a b h :=
    le_antisymm (show a ∈ principalLower b from h ▸ (le_rfl : a ∈ principalLower a))
      (show b ∈ principalLower a from h.symm ▸ (le_rfl : b ∈ principalLower b))
  map_rel_iff' {_ _} := ⟨fun h => h le_rfl, fun hab _ hxa => hxa.trans hab⟩

/-- Direct order embedding $\hat{P}_{\mathrm{I}} \hookrightarrow P_{\mathrm{II}}$ mapping
$\hat{\xi} \mapsto \bigvee s^{-1}(\downarrow\{\hat{\xi}\})$. -/
def embedItoII {L : Type*} [Fintype L] [DecidableEq L] :
    IntPart (Fintype.card L) ↪o SetPartIdeal L :=
  (principalLowerOrderEmbedding (IntPart (Fintype.card L))).trans (embedII (L := L))

/-- Evaluation of `embedItoII p` as `embedII (principalLower p)`. -/
@[simp]
theorem embedItoII_apply {L : Type*} [Fintype L] [DecidableEq L]
    (p : IntPart (Fintype.card L)) :
    embedItoII (L := L) p = embedII (principalLower p) :=
  rfl

/-- Membership characterization for `embedItoII p`: `ξ ∈ embedItoII p ↔ setPartType ξ ≤ p`. -/
theorem mem_embedItoII_iff {L : Type*} [Fintype L] [DecidableEq L]
    (p : IntPart (Fintype.card L)) {ξ : SetPart L} :
    ξ ∈ embedItoII (L := L) p ↔ setPartType ξ ≤ p := by
  rw [embedItoII_apply, mem_embedII_iff, NonemptyLowerSet.mem_principalLower_iff]

/-- The permutation-invariant Level II sublattice $P_{\mathrm{II\,pinv.}} :=
\mathrm{range}(\mathrm{embedII}) \subseteq P_{\mathrm{II}}$. -/
abbrev P_II_pinv (L : Type*) [Fintype L] [DecidableEq L] : Set (SetPartIdeal L) :=
  Set.range (embedII (L := L))

/-- Fixed-point characterization of $P_{\mathrm{II\,pinv.}}$: $\boldsymbol{\xi} \in
\mathrm{range}(\mathrm{embedII}) \iff \mathrm{embedII}(\mathrm{typeII}\,\boldsymbol{\xi}) =
\boldsymbol{\xi}$. -/
theorem mem_range_embedII_iff {L : Type*} [Fintype L] [DecidableEq L] (ξI : SetPartIdeal L) :
    ξI ∈ Set.range (embedII (L := L)) ↔ embedII (typeII ξI) = ξI := by
  refine ⟨?_, fun h => ⟨typeII ξI, h⟩⟩
  rintro ⟨pI, rfl⟩
  rw [typeII_embedII]

/-- Permutation-invariance characterization of $P_{\mathrm{II\,pinv.}}$: $\boldsymbol{\xi} \in
\mathrm{range}(\mathrm{embedII})$ iff $\boldsymbol{\xi}$ is closed under the action of
`Equiv.Perm L`. -/
theorem mem_range_embedII_iff_permInvariant {L : Type*} [Fintype L] [DecidableEq L]
    (ξI : SetPartIdeal L) :
    ξI ∈ Set.range (embedII (L := L)) ↔
      ∀ (σ : Equiv.Perm L) (ξ : SetPart L), ξ ∈ ξI → permSetPart σ ξ ∈ ξI := by
  rw [mem_range_embedII_iff]
  constructor
  · intro hfix σ ξ hξ
    rw [← hfix] at hξ
    rw [← hfix, mem_embedII_iff, setPartType_permSetPart]
    exact (mem_embedII_iff (typeII ξI)).mp hξ
  · intro hperm
    apply NonemptyLowerSet.ext
    apply LowerSet.ext
    apply Set.ext
    intro ξ
    change ξ ∈ embedII (typeII ξI) ↔ ξ ∈ ξI
    rw [mem_embedII_iff, mem_typeII_iff]
    refine ⟨?_, fun hξ => ⟨ξ, hξ, rfl⟩⟩
    rintro ⟨υ, hυ, htype⟩
    obtain ⟨σ, rfl⟩ := exists_permSetPart_of_setPartType_eq htype
    exact hperm σ υ hυ

/-- Decidable membership predicate for `P_II_pinv L`. -/
noncomputable scoped instance instDecidablePredMemP_II_pinv (L : Type*) [Fintype L]
    [DecidableEq L] :
    DecidablePred (· ∈ Set.range (embedII (L := L))) := by
  classical
  exact fun ξI => decidable_of_iff
    (∀ (σ : Equiv.Perm L) (ξ : SetPart L), ξ ∈ ξI → permSetPart σ ξ ∈ ξI)
    (mem_range_embedII_iff_permInvariant ξI).symm

/-- Sublattice of `SetPartIdeal L` formed by permutation-invariant ideals `P_II_pinv L`. -/
def P_II_pinvSublattice (L : Type*) [Fintype L] [DecidableEq L] : Sublattice (SetPartIdeal L) where
  carrier := P_II_pinv L
  supClosed' ξI₁ h₁ ξI₂ h₂ := by
    rw [mem_range_embedII_iff_permInvariant] at h₁ h₂ ⊢
    intro σ ξ hξ
    change ξ ∈ (ξI₁ : Set (SetPart L)) ∪ (ξI₂ : Set (SetPart L)) at hξ
    change permSetPart σ ξ ∈ (ξI₁ : Set (SetPart L)) ∪ (ξI₂ : Set (SetPart L))
    rcases hξ with hξ | hξ
    · exact Or.inl (h₁ σ ξ hξ)
    · exact Or.inr (h₂ σ ξ hξ)
  infClosed' ξI₁ h₁ ξI₂ h₂ := by
    rw [mem_range_embedII_iff_permInvariant] at h₁ h₂ ⊢
    intro σ ξ hξ
    change ξ ∈ (ξI₁ : Set (SetPart L)) ∩ (ξI₂ : Set (SetPart L)) at hξ
    change permSetPart σ ξ ∈ (ξI₁ : Set (SetPart L)) ∩ (ξI₂ : Set (SetPart L))
    exact ⟨h₁ σ ξ hξ.1, h₂ σ ξ hξ.2⟩

/-- Bottom ideal `⊥ : SetPartIdeal L` belongs to `P_II_pinv L`. -/
theorem bot_mem_P_II_pinv (L : Type*) [Fintype L] [DecidableEq L] :
    (⊥ : SetPartIdeal L) ∈ P_II_pinv L := by
  rw [mem_range_embedII_iff_permInvariant]
  intro σ ξ hξ
  have hbot : ξ = ⊥ := le_bot_iff.mp hξ
  subst hbot
  have hle : permSetPart σ (⊥ : SetPart L) ≤ ⊥ := by
    have h1 := (permSetPart_le_iff σ (⊥ : SetPart L) (permSetPart σ⁻¹ (⊥ : SetPart L))).mpr bot_le
    simpa [← permSetPart_mul] using h1
  exact NonemptyLowerSet.mem_principalLower_iff.mpr hle

/-- Top ideal `⊤ : SetPartIdeal L` belongs to `P_II_pinv L`. -/
theorem top_mem_P_II_pinv (L : Type*) [Fintype L] [DecidableEq L] :
    (⊤ : SetPartIdeal L) ∈ P_II_pinv L :=
  (mem_range_embedII_iff_permInvariant (⊤ : SetPartIdeal L)).mpr fun _ _ _ => Set.mem_univ _

/-- Lattice structure on `P_II_pinv L`. -/
scoped instance instLatticeP_II_pinv (L : Type*) [Fintype L] [DecidableEq L] :
    Lattice (P_II_pinv L) := by
  change Lattice (P_II_pinvSublattice L)
  exact (P_II_pinvSublattice L).instLatticeCoe

/-- Bounded order structure on `P_II_pinv L`. -/
scoped instance instBoundedOrderP_II_pinv (L : Type*) [Fintype L] [DecidableEq L] :
    BoundedOrder (P_II_pinv L) where
  top := ⟨⊤, top_mem_P_II_pinv L⟩
  le_top x := le_top (a := x.1)
  bot := ⟨⊥, bot_mem_P_II_pinv L⟩
  bot_le x := bot_le (a := x.1)

/-- Order isomorphism between `IntPartFilter (Fintype.card L)` and nonempty up-sets of
`Set.range (embedII (L := L))` ($\hat{P}_{\mathrm{III}} \simeq P_{\mathrm{III}*}$). -/
noncomputable def typeIII_pinvOrderIso (L : Type*) [Fintype L] [DecidableEq L] :
    IntPartFilter (Fintype.card L) ≃o NonemptyUpperSet (Set.range (embedII (L := L))) where
  toFun pF :=
    { toUpperSet :=
        { carrier := {x : Set.range (embedII (L := L)) | typeII x.1 ∈ pF}
          upper' := fun _ _ hxy hx => pF.upper (typeII_mono hxy) hx }
      nonempty' := by
        obtain ⟨pI, hpI⟩ := pF.nonempty
        refine ⟨⟨embedII pI, pI, rfl⟩, ?_⟩
        change typeII (embedII pI) ∈ pF
        rw [typeII_embedII]
        exact hpI }
  invFun u :=
    { toUpperSet :=
        { carrier := {pI : IntPartIdeal (Fintype.card L) | ⟨embedII pI, pI, rfl⟩ ∈ u}
          upper' := fun _ _ hpq hp => u.upper ((embedII (L := L)).monotone hpq) hp }
      nonempty' := by
        obtain ⟨⟨ξI, pI, rfl⟩, hu⟩ := u.nonempty
        exact ⟨pI, hu⟩ }
  left_inv pF := NonemptyUpperSet.ext_set (by
    ext pI
    change typeII (embedII pI) ∈ pF ↔ pI ∈ pF
    rw [typeII_embedII])
  right_inv u := NonemptyUpperSet.ext_set (by
    ext ⟨ξI, hξI⟩
    have hfix : embedII (typeII ξI) = ξI := (mem_range_embedII_iff ξI).mp hξI
    change (⟨embedII (typeII ξI), typeII ξI, rfl⟩ : Set.range (embedII (L := L))) ∈ u ↔
      (⟨ξI, hξI⟩ : Set.range (embedII (L := L))) ∈ u
    simp_rw [hfix])
  map_rel_iff' := by
    intro pF qF
    change (∀ x : Set.range (embedII (L := L)), typeII x.1 ∈ pF → typeII x.1 ∈ qF) ↔
      (∀ pI : IntPartIdeal (Fintype.card L), pI ∈ pF → pI ∈ qF)
    refine ⟨fun h pI hpI => ?_, fun h x hx => h (typeII x.1) hx⟩
    simpa using h ⟨embedII pI, pI, rfl⟩ (by simpa using hpI)

@[simp, grind =]
theorem mem_typeIII_pinvOrderIso_iff {L : Type*} [Fintype L] [DecidableEq L]
    (pF : IntPartFilter (Fintype.card L)) (x : Set.range (embedII (L := L))) :
    x ∈ typeIII_pinvOrderIso L pF ↔ typeII x.1 ∈ pF :=
  Iff.rfl

end PinvSublattice

end Papers.arxiv_1906_10798
