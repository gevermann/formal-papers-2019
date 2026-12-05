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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Multiset
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.UpperLower.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Order.Partition.Coarsening
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Partitions

/-!
# Young Diagram Duality and k-Stretchability of Integer Partitions

Formalization under standard Lean axioms of the integer-partition combinatorics, Young diagram
duality, height–width–rank inequalities, saturation families, and `k`-partitionability,
`k`-producibility, and `k`-stretchability ideals from Szilárd Szalay, *"k-stretchability of
entanglement, and the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`, Sections 5.2–5.4, Section 6, and Appendix A.3).

## Main declarations

- `setPartType`, `intPartRefines`, `intPartRefines_densD`, `intPartRefines_densU`,
  `intPartRefines_sol`, `intPartPartialOrder`, `intPartBoundedOrder`: the partition-type map
  from set partitions of a finite type to integer partitions, its fiber-density and solidity
  properties, and the induced partial and bounded order on `Nat.Partition n`.
- `partHeight`, `partWidth`, `partRank`, `partHeight_strictAnti`, `partWidth_mono`,
  `partRank_strictMono`: Young diagram height, width, and rank (in `ℤ`), and their strict
  monotonicity under refinement.
- `conjugate_parts_eq_multiset`, `partHeight_conjugate`, `partWidth_conjugate`,
  `partRank_conjugate`: multiset formula for conjugated partitions and duality of height, width,
  and rank, together with explicit small-`n` counterexamples
  (`exists_incomparable_intPart_fin_four`, `exists_not_lattice_intPart_fin_five`,
  `not_antiMono_conjugate_fin_four`, `not_mono_conjugate_fin_two`,
  `exists_incomparable_conjugate_fin_six`, `exists_same_height_width_ne_fin_seven`,
  `exists_same_rank_ne_fin_six`).
- `le_partHeight_mul_partWidth`, `partHeight_add_partWidth_le`, `partHeight_bounds_of_partWidth`,
  `partWidth_bounds_of_partHeight`, `partRank_bounds_of_partHeight`,
  `partRank_bounds_of_partWidth`, `partHeight_bounds_of_partRank`, `partWidth_bounds_of_partRank`,
  `hookPartition`, `equiBlockPartition`: integer and real height–width–rank bounds and their
  two explicit saturation families.
- `kPartIntIdeal`, `kProdIntIdeal`, `kStrIntIdeal`, `kPartIntIdeal_le_iff`, `kProdIntIdeal_le_iff`,
  `kStrIntIdeal_le_iff`, `kPartIntIdeal_le_kProdIntIdeal`, `kPartIntIdeal_le_kStrIntIdeal`,
  `kProdIntIdeal_le_kPartIntIdeal`, `kProdIntIdeal_le_kStrIntIdeal`,
  `kStrIntIdeal_le_kPartIntIdeal`, `kStrIntIdeal_le_kProdIntIdeal`: order ideals for
  `k`-partitionability, `k`-producibility, and `k`-stretchability, their chain structures, and
  their mutual inclusions (with exact outer ceiling and floor rounding).
- `erratum_half_integer_str_bounds`, `erratum_kStrIntIdeal_chain_iff`,
  `equiBlockPartition_five_four_witness`: formalization-notes witnesses for Section 5.4. -/

@[expose] public section

namespace Papers.arxiv_1906_10798

open Finset Multiset

/-! ### Section 1: Integer partition type map and refinement order -/

/-- Transport an integer partition along a natural-number equality. -/
def castPartition {m n : ℕ} (h : m = n) (p : Nat.Partition m) : Nat.Partition n where
  parts := p.parts
  parts_pos := p.parts_pos
  parts_sum := p.parts_sum.trans h

private lemma castPartition_inj {m n : ℕ} (h : m = n) {p q : Nat.Partition m}
    (hpq : castPartition h p = castPartition h q) : p = q :=
  Nat.Partition.ext (congrArg (@Nat.Partition.parts n) hpq)

private def mapFinpartitionEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {s : Finset α} (P : Finpartition s) : Finpartition (s.map f) where
  parts := P.parts.map ⟨Finset.map f, Finset.map_injective f⟩
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; rintro X hX Y hY hXY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hX; obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hY
    change Disjoint (Finset.map f A) (Finset.map f B); rw [Finset.disjoint_left]
    intro y hyA hyB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hyA; obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hyB
    exact Finset.disjoint_left.mp (P.disjoint hA hB fun h ↦ hXY (by subst h; rfl))
      ha (f.injective hab ▸ hb)
  sup_parts := by
    rw [Finset.sup_map, Function.id_comp]
    exact (Finset.apply_sup_eq_sup_comp (Finset.map f) Finset.map_union
      (Finset.map_empty f)).symm.trans (congrArg (Finset.map f) P.sup_parts)
  bot_notMem := fun hmem ↦ by
    obtain ⟨A, hA, hAe⟩ := Finset.mem_map.mp hmem
    have hA_bot : A = ⊥ := by
      ext x; simp only [Finset.bot_eq_empty, Finset.notMem_empty, iff_false]
      intro hx; have hfx : f x ∈ (⊥ : Finset β) := hAe ▸ Finset.mem_map_of_mem f hx; simp at hfx
    exact P.bot_notMem (hA_bot ▸ hA)

private lemma mapFinpartitionEmb_mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {s : Finset α} {P Q : Finpartition s} (hPQ : P ≤ Q) :
    mapFinpartitionEmb f P ≤ mapFinpartitionEmb f Q := fun _ hX ↦ by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hX; obtain ⟨B, hB, hAB⟩ := hPQ hA
  exact ⟨B.map f, Finset.mem_map_of_mem _ hB, Finset.map_subset_map.mpr hAB⟩

private def permFinpartition {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ξ : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  (mapFinpartitionEmb σ.toEmbedding ξ).copy (by simp)

private lemma permFinpartition_mono {n : ℕ} (σ : Equiv.Perm (Fin n))
    {υ ξ : Finpartition (Finset.univ : Finset (Fin n))} (h : υ ≤ ξ) :
    permFinpartition σ υ ≤ permFinpartition σ ξ :=
  fun _ hX ↦ mapFinpartitionEmb_mono σ.toEmbedding h hX

/-- The integer partition type of a finite set partition `ξ` of a finite type `L`, formed by the
multiset of block cardinalities `{|X| | X ∈ ξ}`. -/
def setPartType {L : Type*} [Fintype L] [DecidableEq L]
    (ξ : Finpartition (Finset.univ : Finset L)) :
    Nat.Partition (Fintype.card L) where
  parts := ξ.parts.val.map Finset.card
  parts_pos := fun hi ↦ by
    obtain ⟨X, hX, rfl⟩ := Multiset.mem_map.mp hi
    exact (ξ.nonempty_of_mem_parts hX).card_pos
  parts_sum := by
    have hsum : (ξ.parts.val.map Finset.card).sum = ∑ X ∈ ξ.parts, X.card := rfl
    rw [hsum, ξ.sum_card_parts, Finset.card_univ]

/-- The parts multiset of `setPartType ξ` is the image of `ξ.parts.val` under `Finset.card`. -/
@[simp, grind =]
theorem setPartType_parts {L : Type*} [Fintype L] [DecidableEq L]
    (ξ : Finpartition (Finset.univ : Finset L)) :
    (setPartType ξ).parts = ξ.parts.val.map Finset.card := rfl

/-- The number of parts of `setPartType ξ` equals the number of blocks of `ξ`. -/
theorem card_setPartType_parts {L : Type*} [Fintype L] [DecidableEq L]
    (ξ : Finpartition (Finset.univ : Finset L)) :
    (setPartType ξ).parts.card = ξ.parts.card := by
  rw [setPartType_parts, Multiset.card_map, Finset.card_def]

private lemma setPartType_map_copy {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (P : Finpartition (Finset.univ : Finset α))
    (hmap : (Finset.univ : Finset α).map f = Finset.univ) :
    (setPartType ((mapFinpartitionEmb f P).copy hmap)).parts = (setPartType P).parts := by
  simp only [setPartType_parts, Finpartition.copy_parts, mapFinpartitionEmb, Finset.map_val,
    Multiset.map_map, Function.comp_def]
  change Multiset.map (fun x ↦ #(Finset.map f x)) P.parts.val =
    Multiset.map Finset.card P.parts.val
  simp [Finset.card_map]

private lemma setPartType_permFinpartition {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ξ : Finpartition (Finset.univ : Finset (Fin n))) :
    setPartType (permFinpartition σ ξ) = setPartType ξ :=
  Nat.Partition.ext (setPartType_map_copy σ.toEmbedding ξ (by simp))

private abbrev natAddEmb (a b : ℕ) : Fin b ↪ Fin (a + b) :=
  ⟨Fin.natAdd a, fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

private abbrev castAddEmb (a b : ℕ) : Fin a ↪ Fin (a + b) :=
  ⟨Fin.castAdd b, fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

private lemma disjoint_natAdd_castAdd (a b : ℕ) :
    Disjoint (Finset.univ.map (natAddEmb a b)) (Finset.univ.map (castAddEmb a b)) := by
  rw [Finset.disjoint_left]; intro x hx₂ hx₁
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx₂; obtain ⟨j, -, hij⟩ := Finset.mem_map.mp hx₁
  have hval := congrArg Fin.val hij
  change (Fin.castAdd b j).val = (Fin.natAdd a i).val at hval
  rw [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

private def intervalFinpartition :
    (l : List ℕ) → (∀ x ∈ l, 0 < x) → Finpartition (Finset.univ : Finset (Fin l.sum))
  | [], _ => (Finpartition.empty (Finset (Fin 0))).copy (by ext x; exact Fin.elim0 x)
  | a :: l', hl => by
      have ha : 0 < a := hl a (by simp)
      let ξ' := intervalFinpartition l' fun x hx ↦ hl x (by simp [hx])
      have hs₁_ne : Finset.univ.map (castAddEmb a l'.sum) ≠ ⊥ := by
        rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
        exact ⟨castAddEmb a l'.sum ⟨0, ha⟩, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
      have hsup : Finset.univ.map (natAddEmb a l'.sum) ⊔ Finset.univ.map (castAddEmb a l'.sum) =
          Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x.val < a
        · exact Or.inr ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · exact Or.inl ⟨⟨x.val - a, by omega⟩, Fin.ext (by change a + (x.val - a) = x.val; omega)⟩
      exact (mapFinpartitionEmb (natAddEmb a l'.sum) ξ').extend hs₁_ne
        (disjoint_natAdd_castAdd a l'.sum) hsup

private lemma intervalFinpartition_parts (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) :
    (setPartType (intervalFinpartition l hl)).parts = (l : Multiset ℕ) := by
  induction l with
  | nil => change Multiset.map Finset.card (⊥ : Finset (Finset (Fin 0))).val = 0; simp
  | cons a l' ih =>
      have ha : 0 < a := hl a (by simp)
      let ξ' := intervalFinpartition l' fun x hx ↦ hl x (by simp [hx])
      let s₁ := Finset.univ.map (castAddEmb a l'.sum)
      let ξ₂ := mapFinpartitionEmb (natAddEmb a l'.sum) ξ'
      have hs₁_notMem : s₁ ∉ ξ₂.parts := fun hmem ↦
        (Finset.nonempty_iff_ne_empty.mp
          ⟨castAddEmb a l'.sum ⟨0, ha⟩, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩)
          (disjoint_self.mp ((disjoint_natAdd_castAdd a l'.sum).mono_left (ξ₂.le hmem)))
      change Multiset.map Finset.card (insert s₁ ξ₂.parts).val = (a :: l' : Multiset ℕ)
      rw [Finset.insert_val_of_notMem hs₁_notMem, Multiset.map_cons]
      have hs₁_card : s₁.card = a := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hξ₂_card : ξ₂.parts.val.map Finset.card = (l' : Multiset ℕ) := by
        have h1 : ξ₂.parts.val.map Finset.card = (setPartType ξ').parts := by
          simp only [ξ₂, mapFinpartitionEmb, setPartType_parts, Finset.map_val, Multiset.map_map,
            Function.comp_def]
          change Multiset.map (fun x ↦ #(Finset.map (natAddEmb a l'.sum) x)) ξ'.parts.val =
            Multiset.map Finset.card ξ'.parts.val
          simp [Finset.card_map]
        exact h1.trans (ih fun x hx ↦ hl x (by simp [hx]))
      rw [hs₁_card, hξ₂_card]; rfl

/-- Every integer partition of `n` arises as the type `setPartType ξ` of an explicit interval
set partition `ξ` of `Fin n`. -/
theorem setPartType_surjective {n : ℕ} (p : Nat.Partition n) :
    ∃ ξ : Finpartition (Finset.univ : Finset (Fin n)),
      castPartition (Fintype.card_fin n) (setPartType ξ) = p := by
  let l := p.parts.sort (· ≥ ·)
  have hl : ∀ x ∈ l, 0 < x := fun x hx ↦ p.parts_pos ((Multiset.mem_sort _).mp hx)
  have hmap : (Finset.univ : Finset (Fin l.sum)).map (finCongr p.sum_sort_parts).toEmbedding =
      Finset.univ := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨(finCongr p.sum_sort_parts).symm x, by simp⟩
  let ξ := (mapFinpartitionEmb (finCongr p.sum_sort_parts).toEmbedding
    (intervalFinpartition l hl)).copy hmap
  refine ⟨ξ, Nat.Partition.ext ?_⟩; change (setPartType ξ).parts = p.parts
  rw [setPartType_map_copy _ (intervalFinpartition l hl) hmap, intervalFinpartition_parts l hl,
    Multiset.sort_eq]

private lemma exists_equiv_of_map_val_eq {α : Type*} :
    ∀ (k : ℕ) {s t : Finset α} (f : α → ℕ),
      s.card = k → s.val.map f = t.val.map f →
      ∃ e : s ≃ t, ∀ x : s, f x.1 = f (e x).1
  | 0, s, t, f, hs, h => by
      obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
      obtain rfl : t = ∅ := Finset.card_eq_zero.mp (by
        have hcard : (t.val.map f).card = 0 := by simp [← h]
        rwa [Multiset.card_map, ← Finset.card_def] at hcard)
      exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩
  | k + 1, s, t, f, hs, h => by
      classical
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      obtain ⟨b, hb, hfab⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_map_of_mem f ha)
      have hmap_erase : (s.erase a).val.map f = (t.erase b).val.map f := by
        have hs_val : a ::ₘ (s.erase a).val = s.val :=
          (Finset.insert_val_of_notMem (Finset.notMem_erase a s)).symm.trans
            (congrArg Finset.val (Finset.insert_erase ha))
        have ht_val : b ::ₘ (t.erase b).val = t.val :=
          (Finset.insert_val_of_notMem (Finset.notMem_erase b t)).symm.trans
            (congrArg Finset.val (Finset.insert_erase hb))
        refine (Multiset.cons_inj_right (f a)).mp ?_
        calc f a ::ₘ (s.erase a).val.map f = s.val.map f := by rw [← hs_val, Multiset.map_cons]
          _ = t.val.map f := h
          _ = f a ::ₘ (t.erase b).val.map f := by rw [← ht_val, Multiset.map_cons, hfab]
      obtain ⟨e', he'⟩ := exists_equiv_of_map_val_eq k f
        (by have := Finset.card_erase_add_one ha; omega) hmap_erase
      let toFun : s → t := fun x ↦ if hx : x.1 = a then ⟨b, hb⟩ else
        ⟨(e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
          Finset.erase_subset b t (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
      let invFun : t → s := fun y ↦ if hy : y.1 = b then ⟨a, ha⟩ else
        ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
          Finset.erase_subset a s (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
      refine ⟨⟨toFun, invFun, fun x ↦ ?_, fun y ↦ ?_⟩, fun x ↦ ?_⟩
      · dsimp only [toFun, invFun]; split_ifs with hx hy hy
        · exact Subtype.ext hx.symm
        · exact absurd rfl hy
        · exact absurd hy (Finset.mem_erase.mp (e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2).1
        · ext; simp
      · dsimp only [toFun, invFun]; split_ifs with hy hx hx
        · exact Subtype.ext hy.symm
        · exact absurd rfl hx
        · exact absurd hx (Finset.mem_erase.mp (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2).1
        · ext; simp
      · dsimp only [Equiv.coe_fn_mk, toFun]; split_ifs with hx
        · rw [hx, hfab]
        · exact he' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

private def equivFinsetUniv (n : ℕ) : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
  ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma exists_perm_of_setPartType_eq {n : ℕ}
    {ξ₁ ξ₂ : Finpartition (Finset.univ : Finset (Fin n))}
    (h : setPartType ξ₁ = setPartType ξ₂) :
    ∃ σ : Equiv.Perm (Fin n), permFinpartition σ ξ₁ = ξ₂ := by
  obtain ⟨ePart, hcard⟩ :=
    exists_equiv_of_map_val_eq ξ₁.parts.card Finset.card rfl (congrArg Nat.Partition.parts h)
  let eFiber : ∀ B : ξ₁.parts, B.1 ≃ (ePart B).1 :=
    fun B ↦ Fintype.equivOfCardEq (by simpa using hcard B)
  let σ : Equiv.Perm (Fin n) :=
    (equivFinsetUniv n).trans (ξ₁.equivSigmaParts.trans
      ((Equiv.sigmaCongr ePart eFiber).trans
        (ξ₂.equivSigmaParts.symm.trans (equivFinsetUniv n).symm)))
  have hσ_apply : ∀ (B : ξ₁.parts) (x : Fin n) (hx : x ∈ B.1),
      σ x = (eFiber B ⟨x, hx⟩).1 := by
    intro B x hx
    obtain rfl : B = ⟨ξ₁.part x, ξ₁.part_mem.2 (Finset.mem_univ x)⟩ :=
      Subtype.ext (ξ₁.part_eq_of_mem B.2 hx).symm
    rfl
  have himg : ∀ B : ξ₁.parts, B.1.map σ.toEmbedding = (ePart B).1 := by
    intro B; ext y; rw [Finset.mem_map]; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; change σ x ∈ (ePart B).1; rw [hσ_apply B x hx]
      exact (eFiber B ⟨x, hx⟩).2
    · obtain ⟨⟨x, hx⟩, hxy⟩ := (eFiber B).surjective ⟨y, hy⟩
      exact ⟨x, hx, by change σ x = y; rw [hσ_apply B x hx, hxy]⟩
  refine ⟨σ, Finpartition.ext ?_⟩
  ext C
  change C ∈ ξ₁.parts.map ⟨Finset.map σ.toEmbedding, Finset.map_injective σ.toEmbedding⟩ ↔
    C ∈ ξ₂.parts
  rw [Finset.mem_map]
  refine ⟨?_, fun hC ↦ ?_⟩
  · rintro ⟨B, hB, rfl⟩; change B.map σ.toEmbedding ∈ ξ₂.parts; rw [himg ⟨B, hB⟩]
    exact (ePart ⟨B, hB⟩).2
  · obtain ⟨B, hB⟩ := ePart.surjective ⟨C, hC⟩
    exact ⟨B.1, B.2, by change B.1.map σ.toEmbedding = C; rw [himg B, hB]⟩

/-- Refinement relation on integer partitions of `n`: `p` refines `q` if there exist set
partitions `υ` of type `p` and `ξ` of type `q` on `Fin n` such that `υ ≤ ξ`. -/
def intPartRefines {n : ℕ} (p q : Nat.Partition n) : Prop :=
  ∃ (υ ξ : Finpartition (Finset.univ : Finset (Fin n))),
    castPartition (Fintype.card_fin n) (setPartType υ) = p ∧
    castPartition (Fintype.card_fin n) (setPartType ξ) = q ∧ υ ≤ ξ

/-- Definitional unfolding of `intPartRefines`. -/
theorem intPartRefines_def {n : ℕ} (p q : Nat.Partition n) :
    intPartRefines p q ↔
      ∃ (υ ξ : Finpartition (Finset.univ : Finset (Fin n))),
        castPartition (Fintype.card_fin n) (setPartType υ) = p ∧
        castPartition (Fintype.card_fin n) (setPartType ξ) = q ∧ υ ≤ ξ := Iff.rfl

/-- Downward fiber density of `setPartType`: if `intPartRefines p q`, then every set partition `ξ`
of type `q` is coarsened by some set partition `υ` of type `p`. -/
theorem intPartRefines_densD {n : ℕ} {p q : Nat.Partition n} (hpq : intPartRefines p q)
    (ξ : Finpartition (Finset.univ : Finset (Fin n)))
    (hξ : castPartition (Fintype.card_fin n) (setPartType ξ) = q) :
    ∃ υ : Finpartition (Finset.univ : Finset (Fin n)),
      castPartition (Fintype.card_fin n) (setPartType υ) = p ∧ υ ≤ ξ := by
  obtain ⟨υ₁, ξ₁, hυ₁, hξ₁, hle⟩ := hpq
  obtain ⟨σ, hσ⟩ := exists_perm_of_setPartType_eq (castPartition_inj _ (hξ₁.trans hξ.symm))
  refine ⟨permFinpartition σ υ₁, ?_, hσ ▸ permFinpartition_mono σ hle⟩
  ext1; change (setPartType (permFinpartition σ υ₁)).parts = p.parts
  rw [setPartType_permFinpartition]; exact congrArg (@Nat.Partition.parts n) hυ₁

/-- Upward fiber density of `setPartType`: if `intPartRefines p q`, then every set partition `υ`
of type `p` refines some set partition `ξ` of type `q`. -/
theorem intPartRefines_densU {n : ℕ} {p q : Nat.Partition n} (hpq : intPartRefines p q)
    (υ : Finpartition (Finset.univ : Finset (Fin n)))
    (hυ : castPartition (Fintype.card_fin n) (setPartType υ) = p) :
    ∃ ξ : Finpartition (Finset.univ : Finset (Fin n)),
      castPartition (Fintype.card_fin n) (setPartType ξ) = q ∧ υ ≤ ξ := by
  obtain ⟨υ₁, ξ₁, hυ₁, hξ₁, hle⟩ := hpq
  obtain ⟨σ, hσ⟩ := exists_perm_of_setPartType_eq (castPartition_inj _ (hυ₁.trans hυ.symm))
  refine ⟨permFinpartition σ ξ₁, ?_, hσ ▸ permFinpartition_mono σ hle⟩
  ext1; change (setPartType (permFinpartition σ ξ₁)).parts = q.parts
  rw [setPartType_permFinpartition]; exact congrArg (@Nat.Partition.parts n) hξ₁

/-- Fiber solidity of `setPartType`: if `ζ ≤ υ ≤ ξ` and `ζ` and `ξ` have the same partition
type, then `υ` also has that partition type. -/
theorem intPartRefines_sol {n : ℕ}
    {ζ υ ξ : Finpartition (Finset.univ : Finset (Fin n))}
    (hζυ : ζ ≤ υ) (hυξ : υ ≤ ξ) (hζξ : setPartType ζ = setPartType ξ) :
    setPartType υ = setPartType ξ := by
  have hcard_eq : ζ.parts.card = ξ.parts.card := by
    have hp := congrArg (@Nat.Partition.parts (Fintype.card (Fin n))) hζξ
    simpa [card_setPartType_parts] using congrArg Multiset.card hp
  rw [Finpartition.eq_of_le_of_card_parts_le hυξ ((Finpartition.card_mono hζυ).trans_eq hcard_eq)]

/-- Partial order on `Nat.Partition n` induced by set-partition refinement. -/
scoped instance intPartPartialOrder (n : ℕ) : PartialOrder (Nat.Partition n) where
  le := intPartRefines
  le_refl p := by obtain ⟨ξ, rfl⟩ := setPartType_surjective p; exact ⟨ξ, ξ, rfl, rfl, le_rfl⟩
  le_trans p q r hpq hqr := by
    obtain ⟨υ, ξ, rfl, hξ, hυξ⟩ := hpq
    obtain ⟨ζ, rfl, hξζ⟩ := intPartRefines_densU hqr ξ hξ
    exact ⟨υ, ζ, rfl, rfl, hυξ.trans hξζ⟩
  le_antisymm p q hpq hqp := by
    obtain ⟨υ, ξ, hυ, hξ, hυξ⟩ := hpq
    obtain ⟨ζ, hζ, hζυ⟩ := intPartRefines_densD hqp υ hυ
    rw [← hυ, ← hξ]
    exact congrArg (castPartition (Fintype.card_fin n))
      (intPartRefines_sol hζυ hυξ (castPartition_inj _ (hζ.trans hξ.symm)))

/-- Monotonicity of `setPartType` from set partitions to integer partitions. -/
theorem setPartType_mono {n : ℕ} {υ ξ : Finpartition (Finset.univ : Finset (Fin n))}
    (h : υ ≤ ξ) :
    castPartition (Fintype.card_fin n) (setPartType υ) ≤
      castPartition (Fintype.card_fin n) (setPartType ξ) := ⟨υ, ξ, rfl, rfl, h⟩

private lemma setPartType_bot_eq (n : ℕ) :
    castPartition (Fintype.card_fin n)
      (setPartType (⊥ : Finpartition (Finset.univ : Finset (Fin n)))) =
        TauCeti.Nat.Partition.ones n := by
  ext1; change (setPartType (⊥ : Finpartition (Finset.univ : Finset (Fin n)))).parts = _
  rw [setPartType_parts, Finpartition.parts_bot, TauCeti.Nat.Partition.ones_parts, Finset.map_val,
    Multiset.map_map]; simp

private lemma setPartType_top_eq (n : ℕ) :
    castPartition (Fintype.card_fin n)
      (setPartType (⊤ : Finpartition (Finset.univ : Finset (Fin n)))) =
        Nat.Partition.indiscrete n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · ext1; change (setPartType (⊤ : Finpartition (Finset.univ : Finset (Fin n)))).parts = _
    have huniv : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
      rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]; exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    simp [setPartType_parts, Finpartition.parts_top huniv, Nat.Partition.indiscrete_parts hn.ne']

/-- Bounded order on `Nat.Partition n` with bottom `{1, ..., 1}` (`TauCeti.Nat.Partition.ones n`)
and top `{n}` (`Nat.Partition.indiscrete n`). -/
scoped instance intPartBoundedOrder (n : ℕ) : BoundedOrder (Nat.Partition n) where
  bot := TauCeti.Nat.Partition.ones n
  bot_le p := by
    obtain ⟨ξ, rfl⟩ := setPartType_surjective p
    rw [← setPartType_bot_eq n]; exact setPartType_mono bot_le
  top := Nat.Partition.indiscrete n
  le_top p := by
    obtain ⟨ξ, rfl⟩ := setPartType_surjective p
    rw [← setPartType_top_eq n]; exact setPartType_mono le_top

/-- The parts of the bottom partition `⊥ : Nat.Partition n` are `n` copies of `1`. -/
@[simp] theorem bot_parts (n : ℕ) : (⊥ : Nat.Partition n).parts = Multiset.replicate n 1 :=
  TauCeti.Nat.Partition.ones_parts n

/-- For `0 < n`, the top partition `⊤ : Nat.Partition n` has the single part `n`. -/
@[simp] theorem top_parts {n : ℕ} (hn : 0 < n) : (⊤ : Nat.Partition n).parts = {n} :=
  Nat.Partition.indiscrete_parts hn.ne'

/-! ### Section 2: Height, width, rank, and strict monotonicity -/

/-- The height `h(p) = |p|` of an integer partition `p` (number of parts). -/
def partHeight {n : ℕ} (p : Nat.Partition n) : ℕ := p.parts.card

/-- The width `w(p) = max p` of an integer partition `p` (largest part size). -/
def partWidth {n : ℕ} (p : Nat.Partition n) : ℕ := p.parts.fold max 0

/-- The rank `r(p) = w(p) - h(p)` of an integer partition `p` in `ℤ`. -/
def partRank {n : ℕ} (p : Nat.Partition n) : ℤ := (partWidth p : ℤ) - (partHeight p : ℤ)

/-- Definitional formula for `partHeight`. -/
theorem partHeight_def {n : ℕ} (p : Nat.Partition n) : partHeight p = p.parts.card := rfl

/-- Definitional formula for `partWidth`. -/
theorem partWidth_def {n : ℕ} (p : Nat.Partition n) : partWidth p = p.parts.fold max 0 := rfl

/-- Definitional formula for `partRank`. -/
theorem partRank_def {n : ℕ} (p : Nat.Partition n) :
    partRank p = (partWidth p : ℤ) - (partHeight p : ℤ) := rfl

private lemma le_fold_max (s : Multiset ℕ) {x : ℕ} (hx : x ∈ s) : x ≤ s.fold max 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
      rw [Multiset.fold_cons_left]
      exact (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
        fun h ↦ (ih h).trans (le_max_right _ _)

private lemma fold_max_le (s : Multiset ℕ) {m : ℕ} (hm : ∀ x ∈ s, x ≤ m) : s.fold max 0 ≤ m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.fold_cons_left]
      exact max_le (hm a (Multiset.mem_cons_self _ _))
        (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))

private lemma exists_mem_eq_fold_max (s : Multiset ℕ) (hs : s ≠ 0) : ∃ x ∈ s, x = s.fold max 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
      rw [Multiset.fold_cons_left]
      rcases eq_or_ne s 0 with rfl | hs'
      · exact ⟨a, Multiset.mem_cons_self _ _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := ih hs'
        rcases le_total a (s.fold max 0) with hle | hle
        · exact ⟨s.fold max 0, Multiset.mem_cons_of_mem hy, (max_eq_right hle).symm⟩
        · exact ⟨a, Multiset.mem_cons_self _ _, (max_eq_left hle).symm⟩

/-- Every part of `p` is at most `partWidth p`. -/
theorem le_partWidth {n : ℕ} {p : Nat.Partition n} {x : ℕ} (hx : x ∈ p.parts) :
    x ≤ partWidth p := le_fold_max p.parts hx

/-- If every part of `p` is at most `m`, then `partWidth p ≤ m`. -/
theorem partWidth_le {n : ℕ} {p : Nat.Partition n} {m : ℕ} (hm : ∀ x ∈ p.parts, x ≤ m) :
    partWidth p ≤ m := fold_max_le p.parts hm

/-- For `0 < n`, `p` contains a part equal to `partWidth p`. -/
theorem exists_mem_eq_partWidth {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∃ x ∈ p.parts, x = partWidth p := exists_mem_eq_fold_max p.parts fun h0 ↦ by
  have hsum := p.parts_sum; rw [h0, Multiset.sum_zero] at hsum; omega

/-- The height of a partition of `n` is positive if and only if `0 < n`. -/
@[simp] theorem partHeight_pos_iff {n : ℕ} (p : Nat.Partition n) : 0 < partHeight p ↔ 0 < n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
    exact (p.parts_pos hx).trans_le (p.le_of_mem_parts hx)
  · by_contra h0
    have hcard : p.parts = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hsum := p.parts_sum; rw [hcard, Multiset.sum_zero] at hsum; omega

/-- For `0 < n`, every partition `p : Nat.Partition n` has positive height. -/
theorem partHeight_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : 0 < partHeight p :=
  (partHeight_pos_iff p).mpr hn

/-- The width of a partition of `n` is positive if and only if `0 < n`. -/
@[simp] theorem partWidth_pos_iff {n : ℕ} (p : Nat.Partition n) : 0 < partWidth p ↔ 0 < n := by
  refine ⟨fun hw ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_mem_eq_fold_max p.parts fun h0 ↦ by simp [partWidth, h0] at hw
    exact hw.trans_le (p.le_of_mem_parts hx)
  · obtain ⟨x, hx, rfl⟩ := exists_mem_eq_partWidth hn p; exact p.parts_pos hx

/-- For `0 < n`, every partition `p : Nat.Partition n` has positive width. -/
theorem partWidth_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : 0 < partWidth p :=
  (partWidth_pos_iff p).mpr hn

/-- Every partition `p : Nat.Partition n` has height at most `n`. -/
theorem partHeight_le_self {n : ℕ} (p : Nat.Partition n) : partHeight p ≤ n := p.card_parts_le

/-- Every partition `p : Nat.Partition n` has width at most `n`. -/
theorem partWidth_le_self {n : ℕ} (p : Nat.Partition n) : partWidth p ≤ n :=
  partWidth_le fun _ hx ↦ p.le_of_mem_parts hx

/-- Height of the bottom partition `⊥ : Nat.Partition n`. -/
@[simp] theorem partHeight_bot (n : ℕ) : partHeight (⊥ : Nat.Partition n) = n := by
  rw [partHeight, bot_parts, Multiset.card_replicate]

/-- Width of the bottom partition `⊥ : Nat.Partition n` for `0 < n`. -/
@[simp] theorem partWidth_bot {n : ℕ} (hn : 0 < n) : partWidth (⊥ : Nat.Partition n) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine le_antisymm (partWidth_le fun x hx ↦ ?_) (le_partWidth ?_)
  · rw [bot_parts] at hx; exact (Multiset.eq_of_mem_replicate hx).le
  · rw [bot_parts, Multiset.replicate_succ]; exact Multiset.mem_cons_self _ _

/-- Rank of the bottom partition `⊥ : Nat.Partition n` for `0 < n`. -/
@[simp] theorem partRank_bot {n : ℕ} (hn : 0 < n) :
    partRank (⊥ : Nat.Partition n) = 1 - (n : ℤ) := by
  rw [partRank, partWidth_bot hn, partHeight_bot n]; rfl

/-- Height of the top partition `⊤ : Nat.Partition n` for `0 < n`. -/
@[simp] theorem partHeight_top {n : ℕ} (hn : 0 < n) : partHeight (⊤ : Nat.Partition n) = 1 := by
  rw [partHeight, top_parts hn, Multiset.card_singleton]

/-- Width of the top partition `⊤ : Nat.Partition n`. -/
@[simp] theorem partWidth_top (n : ℕ) : partWidth (⊤ : Nat.Partition n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [partWidth, Nat.Partition.partition_zero_parts]
  · rw [partWidth, top_parts hn, Multiset.fold_singleton]; simp

/-- Rank of the top partition `⊤ : Nat.Partition n` for `0 < n`. -/
@[simp] theorem partRank_top {n : ℕ} (hn : 0 < n) :
    partRank (⊤ : Nat.Partition n) = (n : ℤ) - 1 := by
  rw [partRank, partWidth_top n, partHeight_top hn]; rfl

/-- Height is strictly antitone with respect to refinement: `p < q → partHeight q < partHeight p`.
-/
theorem partHeight_strictAnti {n : ℕ} {p q : Nat.Partition n} (hpq : p < q) :
    partHeight q < partHeight p := by
  obtain ⟨υ, ξ, rfl, rfl, hle⟩ := hpq.le
  have hlt : υ < ξ := lt_of_le_of_ne hle fun h ↦ hpq.ne (by rw [h])
  simpa only [partHeight, castPartition, card_setPartType_parts] using
    Finpartition.card_parts_lt_of_lt hlt

/-- Height is antitone with respect to refinement: `p ≤ q → partHeight q ≤ partHeight p`. -/
theorem partHeight_anti {n : ℕ} {p q : Nat.Partition n} (hpq : p ≤ q) :
    partHeight q ≤ partHeight p :=
  (eq_or_lt_of_le hpq).elim (fun h ↦ by rw [h]) fun h ↦ (partHeight_strictAnti h).le

/-- Width is monotone with respect to refinement: `p ≤ q → partWidth p ≤ partWidth q`. -/
theorem partWidth_mono {n : ℕ} {p q : Nat.Partition n} (hpq : p ≤ q) :
    partWidth p ≤ partWidth q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [partWidth, Nat.Partition.partition_zero_parts]
  · obtain ⟨x, hx, hxw⟩ := exists_mem_eq_partWidth hn p; obtain ⟨υ, ξ, rfl, rfl, hle⟩ := hpq
    change x ∈ (setPartType υ).parts at hx; rw [setPartType_parts, Multiset.mem_map] at hx
    obtain ⟨B, hB, rfl⟩ := hx; obtain ⟨C, hC, hBC⟩ := hle hB; rw [← hxw]
    exact (Finset.card_le_card hBC).trans (le_partWidth (Multiset.mem_map.mpr ⟨C, hC, rfl⟩))

/-- Rank is strictly monotone with respect to refinement: `p < q → partRank p < partRank q`. -/
theorem partRank_strictMono {n : ℕ} {p q : Nat.Partition n} (hpq : p < q) :
    partRank p < partRank q := by
  have hw := partWidth_mono hpq.le; have hh := partHeight_strictAnti hpq
  rw [partRank, partRank]; omega

/-- Rank is monotone with respect to refinement: `p ≤ q → partRank p ≤ partRank q`. -/
theorem partRank_mono {n : ℕ} {p q : Nat.Partition n} (hpq : p ≤ q) :
    partRank p ≤ partRank q :=
  (eq_or_lt_of_le hpq).elim (fun h ↦ by rw [h]) fun h ↦ (partRank_strictMono h).le

/-! ### Section 3: Conjugation duality and small-`n` counterexamples -/

private lemma rowLen_zero_ofPartition {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).rowLen 0 = partWidth p := by
  rw [YoungDiagram.rowLen_ofPartition]; let l := p.parts.sort (· ≥ ·)
  have hsorted : l.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  have hl_coe : (l : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
  change l.getD 0 0 = partWidth p; refine le_antisymm ?_ ?_
  · cases h : l with
    | nil => simp
    | cons a t =>
        simp only [List.getD_cons_zero]
        exact le_partWidth (by rw [← hl_coe, h]; exact Multiset.mem_cons_self a t)
  · refine partWidth_le fun x hx ↦ ?_; rw [← hl_coe, Multiset.mem_coe] at hx
    cases h : l with
    | nil => simp [h] at hx
    | cons a t =>
        simp only [List.getD_cons_zero]; rw [h] at hx hsorted
        exact (List.mem_cons.mp hx).elim (fun hxa ↦ hxa.le) fun hxt ↦
          hsorted.pairwise.rel_head_tail hxt

private lemma multiset_Icc_one_eq_range (w : ℕ) :
    Multiset.Icc 1 w = ((List.range w).map Nat.succ : Multiset ℕ) := by
  induction w with
  | zero => simp [Multiset.Icc]
  | succ w ih =>
      rw [← Multiset.Ico_cons_right (by omega : 1 ≤ w + 1), List.range_succ, List.map_append,
        List.map_singleton, Multiset.coe_eq_coe.mpr List.perm_append_comm]
      exact congrArg ((w + 1) ::ₘ ·) ih

/-- The conjugate partition `p.conjugate` has multiset of parts `{#{x ∈ p | i ≤ x} | 1 ≤ i ≤ w(p)}`.
-/
theorem conjugate_parts_eq_multiset {n : ℕ} (p : Nat.Partition n) :
    p.conjugate.parts =
      (Multiset.Icc 1 (partWidth p)).map (fun i ↦ (p.parts.filter (i ≤ ·)).card) := by
  rw [Nat.Partition.conjugate_parts, multiset_Icc_one_eq_range, ← Multiset.map_coe,
    Multiset.map_map]
  congr 1; rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose, rowLen_zero_ofPartition]
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition,
    Nat.succ_eq_add_one, Nat.lt_iff_add_one_le]

/-- Conjugation interchanges height and width: `partHeight p.conjugate = partWidth p`. -/
@[simp] theorem partHeight_conjugate {n : ℕ} (p : Nat.Partition n) :
    partHeight p.conjugate = partWidth p := by
  rw [partHeight, conjugate_parts_eq_multiset, Multiset.card_map, multiset_Icc_one_eq_range,
    Multiset.coe_card, List.length_map, List.length_range]

/-- Conjugation interchanges width and height: `partWidth p.conjugate = partHeight p`. -/
@[simp] theorem partWidth_conjugate {n : ℕ} (p : Nat.Partition n) :
    partWidth p.conjugate = partHeight p := by
  have h := partHeight_conjugate p.conjugate; rw [Nat.Partition.conjugate_conjugate] at h
  exact h.symm

/-- Conjugation negates rank: `partRank p.conjugate = - partRank p`. -/
@[simp] theorem partRank_conjugate {n : ℕ} (p : Nat.Partition n) :
    partRank p.conjugate = - partRank p := by
  rw [partRank, partWidth_conjugate, partHeight_conjugate, partRank]; omega

private def mkPart (n : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x := by decide)
    (hsum : l.sum = n := by decide) : Nat.Partition n :=
  ⟨l, fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩

private def mkFinpart (n : ℕ) (parts : Finset (Finset (Fin n)))
    (hsub : ∀ p ∈ parts, p ⊆ Finset.univ := by decide)
    (huniq : ∀ a : Fin n, (parts.filter (a ∈ ·)).card = 1 := by decide)
    (hne : ∅ ∉ parts := by decide) : Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique parts hsub (fun a _ ↦ by
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (huniq a)
    have hmem : t ∈ parts.filter (a ∈ ·) := ht ▸ Finset.mem_singleton_self t
    rw [Finset.mem_filter] at hmem; refine ⟨t, hmem, fun y hy ↦ ?_⟩
    have hy_mem : y ∈ parts.filter (a ∈ ·) := Finset.mem_filter.mpr hy
    rw [ht, Finset.mem_singleton] at hy_mem; exact hy_mem) hne

private lemma val_pair {α : Type*} [DecidableEq α] {A B : α} (h : A ∉ ({B} : Finset α)) :
    ({A, B} : Finset α).val = A ::ₘ B ::ₘ 0 := by
  rw [Finset.insert_val_of_notMem h, Finset.singleton_val]; rfl

private lemma val_triple {α : Type*} [DecidableEq α] {A B C : α}
    (h1 : A ∉ ({B, C} : Finset α)) (h2 : B ∉ ({C} : Finset α)) :
    ({A, B, C} : Finset α).val = A ::ₘ B ::ₘ C ::ₘ 0 := by
  rw [Finset.insert_val_of_notMem h1, val_pair h2]

private lemma cast_mkFinpart_pair (n : ℕ) (A B : Finset (Fin n)) (h : A ∉ ({B} : Finset _))
    (p : Nat.Partition n) (hp : p.parts = ({A.card, B.card} : Multiset ℕ))
    (hsub : ∀ x ∈ ({A, B} : Finset (Finset (Fin n))), x ⊆ Finset.univ := by decide)
    (huniq : ∀ a : Fin n, (({A, B} : Finset (Finset (Fin n))).filter (a ∈ ·)).card = 1 :=
      by decide)
    (hne : ∅ ∉ ({A, B} : Finset (Finset (Fin n))) := by decide) :
    castPartition (Fintype.card_fin n) (setPartType (mkFinpart n {A, B} hsub huniq hne)) = p := by
  ext1; change ({A, B} : Finset (Finset (Fin n))).val.map Finset.card = p.parts
  rw [val_pair h, hp]; simp

private lemma cast_mkFinpart_triple (n : ℕ) (A B C : Finset (Fin n))
    (h1 : A ∉ ({B, C} : Finset _)) (h2 : B ∉ ({C} : Finset _))
    (p : Nat.Partition n) (hp : p.parts = ({A.card, B.card, C.card} : Multiset ℕ))
    (hsub : ∀ x ∈ ({A, B, C} : Finset (Finset (Fin n))), x ⊆ Finset.univ := by decide)
    (huniq : ∀ a : Fin n, (({A, B, C} : Finset (Finset (Fin n))).filter (a ∈ ·)).card = 1 :=
      by decide)
    (hne : ∅ ∉ ({A, B, C} : Finset (Finset (Fin n))) := by decide) :
    castPartition (Fintype.card_fin n)
      (setPartType (mkFinpart n {A, B, C} hsub huniq hne)) = p := by
  ext1; change ({A, B, C} : Finset (Finset (Fin n))).val.map Finset.card = p.parts
  rw [val_triple h1 h2, hp]; simp

private lemma incomparable_of_partHeight_eq {n : ℕ} {p q : Nat.Partition n}
    (hne : p ≠ q) (hh : partHeight p = partHeight q) : ¬ (p ≤ q) ∧ ¬ (q ≤ p) :=
  ⟨fun hpq ↦ by have := partHeight_strictAnti (lt_of_le_of_ne hpq hne); omega,
   fun hqp ↦ by have := partHeight_strictAnti (lt_of_le_of_ne hqp hne.symm); omega⟩

/-- At `n = 4`, the partitions `{2, 2}` and `{3, 1}` are incomparable under refinement. -/
theorem exists_incomparable_intPart_fin_four :
    ∃ p q : Nat.Partition 4,
      p.parts = {2, 2} ∧ q.parts = {3, 1} ∧ ¬ (p ≤ q) ∧ ¬ (q ≤ p) := by
  let p := mkPart 4 [2, 2]; let q := mkPart 4 [3, 1]
  obtain ⟨h1, h2⟩ := incomparable_of_partHeight_eq (by decide : p ≠ q) (by decide)
  exact ⟨p, q, rfl, rfl, h1, h2⟩

/-- At `n = 5`, the refinement order on `Nat.Partition 5` is not a lattice: `{2, 2, 1}` and
`{3, 1, 1}` are both below `{3, 2}` and `{4, 1}`, with no partition between both pairs and hence
no least upper bound for `{2, 2, 1}, {3, 1, 1}` or greatest lower bound for `{3, 2}, {4, 1}`. -/
theorem exists_not_lattice_intPart_fin_five :
    ∃ a₁ a₂ b₁ b₂ : Nat.Partition 5,
      a₁.parts = {2, 2, 1} ∧ a₂.parts = {3, 1, 1} ∧
      b₁.parts = {3, 2} ∧ b₂.parts = {4, 1} ∧
      a₁ ≤ b₁ ∧ a₁ ≤ b₂ ∧ a₂ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      (¬ ∃ c : Nat.Partition 5, a₁ ≤ c ∧ a₂ ≤ c ∧ c ≤ b₁ ∧ c ≤ b₂) ∧
      (¬ ∃ u : Nat.Partition 5, IsLUB {a₁, a₂} u) ∧
      (¬ ∃ l : Nat.Partition 5, IsGLB {b₁, b₂} l) := by
  let a₁ := mkPart 5 [2, 2, 1]; let a₂ := mkPart 5 [3, 1, 1]
  let b₁ := mkPart 5 [3, 2]; let b₂ := mkPart 5 [4, 1]
  have ha₁b₁ : a₁ ≤ b₁ := ⟨mkFinpart 5 {{0, 1}, {2, 3}, {4}}, mkFinpart 5 {{0, 1, 4}, {2, 3}},
    cast_mkFinpart_triple 5 _ _ _ (by decide) (by decide) a₁ (by decide),
    cast_mkFinpart_pair 5 _ _ (by decide) b₁ (by decide), by decide⟩
  have ha₁b₂ : a₁ ≤ b₂ := ⟨mkFinpart 5 {{0, 1}, {2, 3}, {4}}, mkFinpart 5 {{0, 1, 2, 3}, {4}},
    cast_mkFinpart_triple 5 _ _ _ (by decide) (by decide) a₁ (by decide),
    cast_mkFinpart_pair 5 _ _ (by decide) b₂ (by decide), by decide⟩
  have ha₂b₁ : a₂ ≤ b₁ := ⟨mkFinpart 5 {{0, 1, 2}, {3}, {4}}, mkFinpart 5 {{0, 1, 2}, {3, 4}},
    cast_mkFinpart_triple 5 _ _ _ (by decide) (by decide) a₂ (by decide),
    cast_mkFinpart_pair 5 _ _ (by decide) b₁ (by decide), by decide⟩
  have ha₂b₂ : a₂ ≤ b₂ := ⟨mkFinpart 5 {{0, 1, 2}, {3}, {4}}, mkFinpart 5 {{0, 1, 2, 3}, {4}},
    cast_mkFinpart_triple 5 _ _ _ (by decide) (by decide) a₂ (by decide),
    cast_mkFinpart_pair 5 _ _ (by decide) b₂ (by decide), by decide⟩
  have hno_between : ¬ ∃ c : Nat.Partition 5, a₁ ≤ c ∧ a₂ ≤ c ∧ c ≤ b₁ ∧ c ≤ b₂ := by
    rintro ⟨c, ha₁c, ha₂c, hcb₁, hcb₂⟩
    rcases eq_or_lt_of_le ha₁c with rfl | ha₁_lt
    · exact (incomparable_of_partHeight_eq (by decide : a₂ ≠ a₁) (by decide)).1 ha₂c
    · rcases eq_or_lt_of_le hcb₁ with rfl | hcb₁_lt
      · exact (incomparable_of_partHeight_eq (by decide : b₁ ≠ b₂) (by decide)).1 hcb₂
      · have h1 := partHeight_strictAnti ha₁_lt; have h2 := partHeight_strictAnti hcb₁_lt
        have ha₁_h : partHeight a₁ = 3 := by decide
        have hb₁_h : partHeight b₁ = 2 := by decide
        omega
  refine ⟨a₁, a₂, b₁, b₂, rfl, rfl, rfl, rfl, ha₁b₁, ha₁b₂, ha₂b₁, ha₂b₂, hno_between, ?_, ?_⟩
  · rintro ⟨u, hu⟩; exact hno_between ⟨u, hu.1 (by simp), hu.1 (by simp),
      hu.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
      hu.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
  · rintro ⟨l, hl⟩; exact hno_between ⟨l,
      hl.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
      hl.2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
      hl.1 (by simp), hl.1 (by simp)⟩

/-- Conjugation is not antitone on `Nat.Partition 4`: `{2, 1, 1} ≤ {2, 2}`, yet
`¬ ({2, 2}.conjugate ≤ {2, 1, 1}.conjugate)`. -/
theorem not_antiMono_conjugate_fin_four :
    ∃ p q : Nat.Partition 4,
      p.parts = {2, 1, 1} ∧ q.parts = {2, 2} ∧ p ≤ q ∧ ¬ (q.conjugate ≤ p.conjugate) := by
  let p := mkPart 4 [2, 1, 1]; let q := mkPart 4 [2, 2]
  have hpq : p ≤ q := ⟨mkFinpart 4 {{0, 1}, {2}, {3}}, mkFinpart 4 {{0, 1}, {2, 3}},
    cast_mkFinpart_triple 4 _ _ _ (by decide) (by decide) p (by decide),
    cast_mkFinpart_pair 4 _ _ (by decide) q (by decide), by decide⟩
  have hpw : partWidth p = 2 := by simp [p, mkPart, partWidth]
  have hqw : partWidth q = 2 := by simp [q, mkPart, partWidth]
  have hpc : p.conjugate = mkPart 4 [3, 1] := by
    ext1; rw [conjugate_parts_eq_multiset, hpw, multiset_Icc_one_eq_range]
    change _ = ([3, 1] : Multiset ℕ); simp only [Multiset.map_coe, List.map_map]; decide
  have hqc : q.conjugate = mkPart 4 [2, 2] := by
    ext1; rw [conjugate_parts_eq_multiset, hqw, multiset_Icc_one_eq_range]
    change _ = ([2, 2] : Multiset ℕ); simp only [Multiset.map_coe, List.map_map]; decide
  have hnot : ¬ (q.conjugate ≤ p.conjugate) := by
    rw [hpc, hqc]
    exact (incomparable_of_partHeight_eq
      (by decide : mkPart 4 [2, 2] ≠ mkPart 4 [3, 1]) (by decide)).1
  exact ⟨p, q, rfl, rfl, hpq, hnot⟩

/-- Conjugation is not monotone on `Nat.Partition 2`: `{1, 1} ≤ {2}`, yet
`¬ ({1, 1}.conjugate ≤ {2}.conjugate)`. -/
theorem not_mono_conjugate_fin_two :
    ∃ p q : Nat.Partition 2,
      p.parts = {1, 1} ∧ q.parts = {2} ∧ p ≤ q ∧ ¬ (p.conjugate ≤ q.conjugate) := by
  let p := mkPart 2 [1, 1]; let q := mkPart 2 [2]
  have hpq : p ≤ q := by have hp_bot : p = ⊥ := by ext1; simp [p, mkPart]; rfl
                         rw [hp_bot]; exact bot_le
  have hnot : ¬ (p.conjugate ≤ q.conjugate) := fun hle ↦ by
    have hpc_h : partHeight p.conjugate = 1 := by
      rw [partHeight_conjugate]; simp [p, mkPart, partWidth]
    have hqc_h : partHeight q.conjugate = 2 := by
      rw [partHeight_conjugate, partWidth]; have hq : q.parts = {2} := rfl
      rw [hq, Multiset.fold_singleton]; simp
    have hne : p.conjugate ≠ q.conjugate := fun heq ↦ by have := congrArg partHeight heq; omega
    have hlt := partHeight_strictAnti (lt_of_le_of_ne hle hne); omega
  exact ⟨p, q, rfl, rfl, hpq, hnot⟩

/-- At `n = 6`, `{2, 2, 2}` and its conjugate `{3, 3}` are incomparable under refinement. -/
theorem exists_incomparable_conjugate_fin_six :
    ∃ p : Nat.Partition 6,
      p.parts = {2, 2, 2} ∧ p.conjugate.parts = {3, 3} ∧
      ¬ (p ≤ p.conjugate) ∧ ¬ (p.conjugate ≤ p) := by
  let p := mkPart 6 [2, 2, 2]; have hpw : partWidth p = 2 := by simp [p, mkPart, partWidth]
  have hpc : p.conjugate = mkPart 6 [3, 3] := by
    ext1; rw [conjugate_parts_eq_multiset, hpw, multiset_Icc_one_eq_range]
    change _ = ([3, 3] : Multiset ℕ); simp only [Multiset.map_coe, List.map_map]; decide
  have hnot1 : ¬ (p ≤ p.conjugate) := by
    rintro ⟨υ, ξ, hυ, hξ, hle⟩; rw [hpc] at hξ
    have hmem3 : 3 ∈ (setPartType ξ).parts := by
      have hparts : (setPartType ξ).parts = (mkPart 6 [3, 3]).parts :=
        congrArg (@Nat.Partition.parts 6) hξ
      rw [hparts]; decide
    obtain ⟨C, hC, hC_card⟩ := Multiset.mem_map.mp (setPartType_parts ξ ▸ hmem3)
    have hcard_sum : C.card = ∑ B ∈ υ.parts.filter (· ⊆ C), B.card := by
      conv_lhs => rw [← Finpartition.le_iff_eq_biUnion.mp hle C hC]
      exact Finset.card_biUnion (υ.supIndep.pairwiseDisjoint.subset (Finset.filter_subset _ _))
    have hB_card : ∀ B ∈ υ.parts.filter (· ⊆ C), B.card = 2 := fun B hB ↦ by
      have hmem : B.card ∈ (setPartType υ).parts :=
        Multiset.mem_map.mpr ⟨B, (Finset.mem_filter.mp hB).1, rfl⟩
      have hυ_parts : (setPartType υ).parts = ([2, 2, 2] : Multiset ℕ) :=
        congrArg (@Nat.Partition.parts 6) hυ
      rw [hυ_parts] at hmem; simpa using hmem
    rw [Finset.sum_congr rfl hB_card, Finset.sum_const, smul_eq_mul, hC_card] at hcard_sum; omega
  have hnot2 : ¬ (p.conjugate ≤ p) := fun hle ↦ by
    have hp_h : partHeight p = 3 := by decide
    have hpc_h : partHeight p.conjugate = 2 := by rw [partHeight_conjugate, hpw]
    have hne : p.conjugate ≠ p := fun heq ↦ by have := congrArg partHeight heq; omega
    have hlt := partHeight_strictAnti (lt_of_le_of_ne hle hne); omega
  exact ⟨p, rfl, by rw [hpc]; rfl, hnot1, hnot2⟩

/-- At `n = 7`, `{3, 2, 2}` and `{3, 3, 1}` are distinct, have equal height `3` and equal width
`3`, and are incomparable under refinement. -/
theorem exists_same_height_width_ne_fin_seven :
    ∃ p q : Nat.Partition 7,
      p.parts = {3, 2, 2} ∧ q.parts = {3, 3, 1} ∧ p ≠ q ∧
      partHeight p = 3 ∧ partHeight q = 3 ∧
      partWidth p = 3 ∧ partWidth q = 3 ∧
      ¬ (p ≤ q) ∧ ¬ (q ≤ p) := by
  let p := mkPart 7 [3, 2, 2]; let q := mkPart 7 [3, 3, 1]
  have hp_w : partWidth p = 3 := by simp [p, mkPart, partWidth]
  have hq_w : partWidth q = 3 := by simp [q, mkPart, partWidth]
  obtain ⟨h1, h2⟩ := incomparable_of_partHeight_eq (by decide : p ≠ q) (by decide)
  exact ⟨p, q, rfl, rfl, by decide, by decide, by decide, hp_w, hq_w, h1, h2⟩

/-- At `n = 6`, `{3, 3}` and `{4, 1, 1}` are distinct, both have rank `1`, and are incomparable
under refinement. -/
theorem exists_same_rank_ne_fin_six :
    ∃ p q : Nat.Partition 6,
      p.parts = {3, 3} ∧ q.parts = {4, 1, 1} ∧ p ≠ q ∧
      partRank p = 1 ∧ partRank q = 1 ∧
      ¬ (p ≤ q) ∧ ¬ (q ≤ p) := by
  let p := mkPart 6 [3, 3]; let q := mkPart 6 [4, 1, 1]; have hne : p ≠ q := by decide
  have hp_r : partRank p = 1 := by simp [p, mkPart, partRank, partWidth, partHeight]
  have hq_r : partRank q = 1 := by simp [q, mkPart, partRank, partWidth, partHeight]
  exact ⟨p, q, rfl, rfl, hne, hp_r, hq_r,
    fun hpq ↦ by have := partRank_strictMono (lt_of_le_of_ne hpq hne); omega,
    fun hqp ↦ by have := partRank_strictMono (lt_of_le_of_ne hqp hne.symm); omega⟩

/-! ### Section 4: Height–width–rank bounds and saturation families -/

/-- Integer area bound `n ≤ h(p) * w(p)` for any partition `p` of `n`. -/
theorem le_partHeight_mul_partWidth {n : ℕ} (p : Nat.Partition n) :
    n ≤ partHeight p * partWidth p := by
  calc n = p.parts.sum := p.parts_sum.symm
    _ ≤ p.parts.card • partWidth p :=
        Multiset.sum_le_card_nsmul p.parts (partWidth p) fun _ hx ↦ le_partWidth hx
    _ = partHeight p * partWidth p := by rw [smul_eq_mul, partHeight]

private lemma card_le_sum_of_pos (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hs' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.card_cons, Multiset.sum_cons]; omega

/-- Integer half-perimeter bound `h(p) + w(p) ≤ n + 1` for any partition `p` of `n > 0`. -/
theorem partHeight_add_partWidth_le {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    partHeight p + partWidth p ≤ n + 1 := by
  obtain ⟨w, hw_mem, rfl⟩ := exists_mem_eq_partWidth hn p
  have hcons : partWidth p ::ₘ (p.parts.erase (partWidth p)) = p.parts :=
    Multiset.cons_erase hw_mem
  have hsum : partWidth p + (p.parts.erase (partWidth p)).sum = n := by
    simpa [p.parts_sum] using congrArg Multiset.sum hcons
  have hcard : (p.parts.erase (partWidth p)).card + 1 = partHeight p := by
    simpa [partHeight] using congrArg Multiset.card hcons
  have hle_sum : (p.parts.erase (partWidth p)).card ≤ (p.parts.erase (partWidth p)).sum :=
    card_le_sum_of_pos _ fun x hx ↦ p.parts_pos (Multiset.erase_subset _ _ hx)
  omega

/-- Height bounds Eq. (58a) in terms of width: `n / w(p) ≤ h(p) ≤ n + 1 - w(p)`. -/
theorem partHeight_bounds_of_partWidth {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (n : ℝ) / partWidth p ≤ partHeight p ∧ (partHeight p : ℝ) ≤ n + 1 - partWidth p := by
  have hw_pos : (0 : ℝ) < partWidth p := Nat.cast_pos.mpr (partWidth_pos hn p)
  have hmul : (n : ℝ) ≤ (partHeight p : ℝ) * partWidth p := by
    exact_mod_cast le_partHeight_mul_partWidth p
  have hadd : (partHeight p : ℝ) + partWidth p ≤ n + 1 := by
    exact_mod_cast partHeight_add_partWidth_le hn p
  exact ⟨(div_le_iff₀ hw_pos).mpr hmul, by linarith⟩

/-- Width bounds Eq. (58b) in terms of height: `n / h(p) ≤ w(p) ≤ n + 1 - h(p)`. -/
theorem partWidth_bounds_of_partHeight {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (n : ℝ) / partHeight p ≤ partWidth p ∧ (partWidth p : ℝ) ≤ n + 1 - partHeight p := by
  have hh_pos : (0 : ℝ) < partHeight p := Nat.cast_pos.mpr (partHeight_pos hn p)
  have hmul : (n : ℝ) ≤ (partWidth p : ℝ) * partHeight p := by
    rw [mul_comm]; exact_mod_cast le_partHeight_mul_partWidth p
  have hadd : (partHeight p : ℝ) + partWidth p ≤ n + 1 := by
    exact_mod_cast partHeight_add_partWidth_le hn p
  exact ⟨(div_le_iff₀ hh_pos).mpr hmul, by linarith⟩

private lemma partRank_cast_real {n : ℕ} (p : Nat.Partition n) :
    (partRank p : ℝ) = (partWidth p : ℝ) - (partHeight p : ℝ) := by
  rw [partRank, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- Rank bounds Eq. (58c) in terms of height: `n / h(p) - h(p) ≤ r(p) ≤ n + 1 - 2 h(p)`. -/
theorem partRank_bounds_of_partHeight {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (n : ℝ) / partHeight p - partHeight p ≤ partRank p ∧
      (partRank p : ℝ) ≤ n + 1 - 2 * partHeight p := by
  obtain ⟨hw1, hw2⟩ := partWidth_bounds_of_partHeight hn p
  rw [partRank_cast_real]; exact ⟨by linarith, by linarith⟩

/-- Rank bounds Eq. (58d) in terms of width: `-(n + 1) + 2 w(p) ≤ r(p) ≤ w(p) - n / w(p)`. -/
theorem partRank_bounds_of_partWidth {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    -((n : ℝ) + 1) + 2 * partWidth p ≤ partRank p ∧
      (partRank p : ℝ) ≤ partWidth p - n / partWidth p := by
  obtain ⟨hh1, hh2⟩ := partHeight_bounds_of_partWidth hn p
  rw [partRank_cast_real]; exact ⟨by linarith, by linarith⟩

private lemma sqrt_rank_sq_add_le {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    Real.sqrt (((partWidth p : ℝ) - partHeight p) ^ 2 + 4 * n) ≤
      (partHeight p : ℝ) + partWidth p := by
  have hmul : (n : ℝ) ≤ (partHeight p : ℝ) * partWidth p := by
    exact_mod_cast le_partHeight_mul_partWidth p
  have hadd : (partHeight p : ℝ) + partWidth p ≤ n + 1 := by
    exact_mod_cast partHeight_add_partWidth_le hn p
  exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)

/-- Height bounds Eq. (58e) in terms of rank:
`(√(r(p)² + 4n) - r(p)) / 2 ≤ h(p) ≤ (n + 1 - r(p)) / 2`. -/
theorem partHeight_bounds_of_partRank {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (Real.sqrt ((partRank p : ℝ) ^ 2 + 4 * n) - partRank p) / 2 ≤ partHeight p ∧
      (partHeight p : ℝ) ≤ (n + 1 - partRank p) / 2 := by
  have hadd : (partHeight p : ℝ) + partWidth p ≤ n + 1 := by
    exact_mod_cast partHeight_add_partWidth_le hn p
  have hsqrt := sqrt_rank_sq_add_le hn p; rw [partRank_cast_real]; exact ⟨by linarith, by linarith⟩

/-- Width bounds Eq. (58f) in terms of rank:
`(√(r(p)² + 4n) + r(p)) / 2 ≤ w(p) ≤ (n + 1 + r(p)) / 2`. -/
theorem partWidth_bounds_of_partRank {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (Real.sqrt ((partRank p : ℝ) ^ 2 + 4 * n) + partRank p) / 2 ≤ partWidth p ∧
      (partWidth p : ℝ) ≤ (n + 1 + partRank p) / 2 := by
  have hadd : (partHeight p : ℝ) + partWidth p ≤ n + 1 := by
    exact_mod_cast partHeight_add_partWidth_le hn p
  have hsqrt := sqrt_rank_sq_add_le hn p; rw [partRank_cast_real]; exact ⟨by linarith, by linarith⟩

/-- Hook partition `{m, 1, ..., 1}` of `n` (`1 ≤ m ≤ n`), with one part of size `m` and `n - m`
parts of size `1`. -/
def hookPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) : Nat.Partition n where
  parts := m ::ₘ Multiset.replicate (n - m) 1
  parts_pos := fun hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact hm1
    · rw [Multiset.eq_of_mem_replicate hx]; exact Nat.one_pos
  parts_sum := by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

/-- The parts of `hookPartition n m hm1 hmn` are `m ::ₘ replicate (n - m) 1`. -/
@[simp] theorem hookPartition_parts (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (hookPartition n m hm1 hmn).parts = m ::ₘ Multiset.replicate (n - m) 1 := rfl

/-- Width of `hookPartition n m hm1 hmn`. -/
@[simp] theorem partWidth_hookPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partWidth (hookPartition n m hm1 hmn) = m := by
  refine le_antisymm (partWidth_le fun x hx ↦ ?_) (le_partWidth ?_)
  · rw [hookPartition_parts] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rw [Multiset.eq_of_mem_replicate hx]; exact hm1
  · rw [hookPartition_parts]; exact Multiset.mem_cons_self _ _

/-- Height of `hookPartition n m hm1 hmn`. -/
@[simp] theorem partHeight_hookPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partHeight (hookPartition n m hm1 hmn) = n + 1 - m := by
  rw [partHeight, hookPartition_parts, Multiset.card_cons, Multiset.card_replicate]; omega

/-- Rank of `hookPartition n m hm1 hmn`. -/
@[simp] theorem partRank_hookPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partRank (hookPartition n m hm1 hmn) = 2 * (m : ℤ) - n - 1 := by
  rw [partRank, partWidth_hookPartition, partHeight_hookPartition]; omega

/-- `hookPartition n m hm1 hmn` saturates the half-perimeter bound `h + w = n + 1`. -/
theorem hookPartition_saturates_sum (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partHeight (hookPartition n m hm1 hmn) + partWidth (hookPartition n m hm1 hmn) = n + 1 := by
  rw [partHeight_hookPartition, partWidth_hookPartition]; omega

/-- `hookPartition n m hm1 hmn` saturates all six linear bounds in Eqs. (58a)–(58f). -/
theorem hookPartition_saturates_bounds (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    let p := hookPartition n m hm1 hmn
    (partHeight p : ℝ) = n + 1 - partWidth p ∧
    (partWidth p : ℝ) = n + 1 - partHeight p ∧
    (partRank p : ℝ) = n + 1 - 2 * partHeight p ∧
    -((n : ℝ) + 1) + 2 * partWidth p = partRank p ∧
    (partHeight p : ℝ) = (n + 1 - partRank p) / 2 ∧
    (partWidth p : ℝ) = (n + 1 + partRank p) / 2 := by
  intro p
  have hsum : (partHeight p : ℝ) + partWidth p = n + 1 := by
    exact_mod_cast hookPartition_saturates_sum n m hm1 hmn
  have hr : (partRank p : ℝ) = (partWidth p : ℝ) - partHeight p := partRank_cast_real p
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Equi-block partition `{m, ..., m, n - (⌈n / m⌉ - 1) m}` of `n` (`1 ≤ m ≤ n`), constructed via
Euclidean division `(n % m) ::ₘ replicate (n / m) m` with zero remainder filtered out. -/
def equiBlockPartition (n m : ℕ) (_hm1 : 1 ≤ m) (_hmn : m ≤ n) : Nat.Partition n :=
  Nat.Partition.ofSums n ((n % m) ::ₘ Multiset.replicate (n / m) m) (by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_comm, Nat.mod_add_div])

/-- Width of `equiBlockPartition n m hm1 hmn`. -/
@[simp] theorem partWidth_equiBlockPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partWidth (equiBlockPartition n m hm1 hmn) = m := by
  have hdiv_pos : 0 < n / m := Nat.div_pos hmn hm1
  refine le_antisymm (partWidth_le fun x hx ↦ ?_) (le_partWidth ?_)
  · rw [equiBlockPartition, Nat.Partition.ofSums, Multiset.mem_filter] at hx
    rcases Multiset.mem_cons.mp hx.1 with rfl | hx_rep
    · exact (Nat.mod_lt n hm1).le
    · rw [Multiset.eq_of_mem_replicate hx_rep]
  · rw [equiBlockPartition, Nat.Partition.ofSums, Multiset.mem_filter]
    refine ⟨Multiset.mem_cons_of_mem ?_, by omega⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdiv_pos.ne'
    rw [hk, Multiset.replicate_succ]; exact Multiset.mem_cons_self _ _

/-- Height of `equiBlockPartition n m hm1 hmn` equals `⌈n / m⌉₊`. -/
@[simp] theorem partHeight_equiBlockPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partHeight (equiBlockPartition n m hm1 hmn) = Nat.ceil ((n : ℝ) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hfilter_rep : (Multiset.replicate (n / m) m).filter (· ≠ 0) =
      Multiset.replicate (n / m) m :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; omega
  have hparts : (equiBlockPartition n m hm1 hmn).parts =
      Multiset.filter (· ≠ 0) ((n % m) ::ₘ Multiset.replicate (n / m) m) := rfl
  rw [partHeight, hparts, Multiset.filter_cons, hfilter_rep]
  by_cases hmod : n % m = 0
  · rw [ite_eq_right (not_not.mpr hmod), zero_add, Multiset.card_replicate]
    have hdiv_eq : (n : ℝ) / m = ((n / m : ℕ) : ℝ) := by
      have hmul : ((n / m : ℕ) : ℝ) * m = n := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      exact (div_eq_iff hm_pos.ne').mpr hmul.symm
    rw [hdiv_eq, Nat.ceil_natCast]
  · rw [ite_eq_left hmod, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
      add_comm]
    symm; rw [Nat.ceil_eq_iff (Nat.succ_ne_zero (n / m))]
    have hmod_pos : 0 < n % m := Nat.pos_of_ne_zero hmod
    have hmod_lt : n % m < m := Nat.mod_lt n hm1
    have hdecompR : ((n / m : ℕ) : ℝ) * m + (n % m : ℝ) = n := by
      exact_mod_cast (by rw [mul_comm, add_comm]; exact Nat.mod_add_div n m :
        (n / m) * m + n % m = n)
    have hlt1 : (((n / m + 1 - 1 : ℕ) : ℝ)) < (n : ℝ) / m := by
      rw [Nat.add_sub_cancel, lt_div_iff₀ hm_pos]
      have h0 : (0 : ℝ) < n % m := Nat.cast_pos.mpr hmod_pos
      linarith
    have hle2 : (n : ℝ) / m ≤ ((n / m + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hm_pos, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hm_le : (n % m : ℝ) ≤ m := by exact_mod_cast hmod_lt.le
      linarith
    exact ⟨hlt1, hle2⟩

/-- Rank of `equiBlockPartition n m hm1 hmn`. -/
@[simp] theorem partRank_equiBlockPartition (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    partRank (equiBlockPartition n m hm1 hmn) = (m : ℤ) - Nat.ceil ((n : ℝ) / m) := by
  rw [partRank, partWidth_equiBlockPartition, partHeight_equiBlockPartition]

private lemma ceil_sqrt_rank_bounds {n h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (hn_le : n ≤ h * w) (hlt_n : (h - 1) * w < n) :
    let r : ℤ := (w : ℤ) - (h : ℤ)
    Nat.ceil ((Real.sqrt ((r : ℝ) ^ 2 + 4 * n) - r) / 2) = h ∧
    Nat.ceil ((Real.sqrt ((r : ℝ) ^ 2 + 4 * n) + r) / 2) = w := by
  intro r
  have hr : (r : ℝ) = (w : ℝ) - h := by
    dsimp only [r]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hmulR : (n : ℝ) ≤ (h : ℝ) * w := by exact_mod_cast hn_le
  have hltR : ((h : ℝ) - 1) * w < n := by
    have h1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub hh, Nat.cast_one]
    rw [← h1]; exact_mod_cast hlt_n
  have hsqrt_upper : Real.sqrt ((r : ℝ) ^ 2 + 4 * n) ≤ (w : ℝ) + h :=
    (Real.sqrt_le_left (by positivity)).mpr (by rw [hr]; nlinarith)
  have hwR : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr hw
  have hhR : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh
  have hsqrt_lower : (w : ℝ) + h - 2 < Real.sqrt ((r : ℝ) ^ 2 + 4 * n) := by
    by_contra hnot; push Not at hnot
    have := (Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ (w : ℝ) + h - 2)).mp hnot
    rw [hr] at this; nlinarith
  rw [hr] at hsqrt_upper hsqrt_lower ⊢; constructor
  · rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hh, Nat.cast_one]; exact ⟨by linarith, by linarith⟩
  · rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub hw, Nat.cast_one]; exact ⟨by linarith, by linarith⟩

private lemma int_ceil_sub_nat {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Int.ceil (x - m) = (Nat.ceil x : ℤ) - m := by
  have hsub : x - m = x + (-(m : ℤ) : ℤ) := by simp [sub_eq_add_neg]
  have hceil_eq : Int.ceil x = (Nat.ceil x : ℤ) := by
    rw [← Int.ceil_toNat, Int.toNat_of_nonneg (Int.ceil_nonneg hx)]
  rw [hsub, Int.ceil_add_intCast, hceil_eq, ← sub_eq_add_neg]

/-- `equiBlockPartition n m hm1 hmn` saturates the ceiling/floor-strengthened bounds Eq. (58a),
Eq. (58d), Eq. (58e), and Eq. (58f) for all `1 ≤ m ≤ n`, and also saturates Eq. (58b) and Eq. (58c)
whenever `⌈n / ⌈n / m⌉₊⌉₊ = m`. -/
theorem equiBlockPartition_saturates_bounds (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    let p := equiBlockPartition n m hm1 hmn
    Nat.ceil ((n : ℝ) / partWidth p) = partHeight p ∧
    Int.floor ((partWidth p : ℝ) - n / partWidth p) = partRank p ∧
    Nat.ceil ((Real.sqrt ((partRank p : ℝ) ^ 2 + 4 * n) - partRank p) / 2) = partHeight p ∧
    Nat.ceil ((Real.sqrt ((partRank p : ℝ) ^ 2 + 4 * n) + partRank p) / 2) = partWidth p ∧
    (Nat.ceil ((n : ℝ) / partHeight p) = m →
      Nat.ceil ((n : ℝ) / partHeight p) = partWidth p ∧
      Int.ceil ((n : ℝ) / partHeight p - partHeight p) = partRank p) := by
  intro p; have hn_pos : 0 < n := lt_of_lt_of_le hm1 hmn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hw : partWidth p = m := partWidth_equiBlockPartition n m hm1 hmn
  have hh : partHeight p = Nat.ceil ((n : ℝ) / m) := partHeight_equiBlockPartition n m hm1 hmn
  have hr : partRank p = (m : ℤ) - partHeight p := by rw [partRank, hw]
  have hh_pos : 1 ≤ partHeight p := partHeight_pos hn_pos p
  have hn_le : n ≤ partHeight p * m := by
    exact_mod_cast (div_le_iff₀ hm_pos).mp (hh ▸ Nat.le_ceil _)
  have hlt_n : (partHeight p - 1) * m < n := by
    exact_mod_cast (lt_div_iff₀ hm_pos).mp
      (Nat.lt_ceil.mp (by omega : partHeight p - 1 < Nat.ceil ((n : ℝ) / m)))
  obtain ⟨hsqrt1, hsqrt2⟩ := ceil_sqrt_rank_bounds hh_pos hm1 hn_le hlt_n
  refine ⟨by rw [hw, hh], ?_, ?_, ?_, ?_⟩
  · rw [hw, hr, Int.floor_eq_iff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have h1 : (n : ℝ) / m ≤ partHeight p := hh ▸ Nat.le_ceil _
    have h2 : ((partHeight p - 1 : ℕ) : ℝ) < (n : ℝ) / m :=
      Nat.lt_ceil.mp (by rw [← hh]; omega)
    rw [Nat.cast_sub hh_pos, Nat.cast_one] at h2; exact ⟨by linarith, by linarith⟩
  · rw [hr]; exact hsqrt1
  · rw [hr, hw]; exact hsqrt2
  · intro hceil; refine ⟨hceil.trans hw.symm, ?_⟩
    rw [int_ceil_sub_nat (by positivity : 0 ≤ (n : ℝ) / partHeight p), hceil, partRank, hw]

/-- The conjugate of `equiBlockPartition n k hk1 hkn` has height `k` and width `⌈n / k⌉₊`, and
saturates the ceiling-strengthened bounds Eq. (58b), Eq. (58c), Eq. (58e), and Eq. (58f). -/
theorem conjugate_equiBlockPartition_saturates_bounds (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let q := (equiBlockPartition n k hk1 hkn).conjugate
    partHeight q = k ∧
    partWidth q = Nat.ceil ((n : ℝ) / k) ∧
    Nat.ceil ((n : ℝ) / partHeight q) = partWidth q ∧
    Int.ceil ((n : ℝ) / partHeight q - partHeight q) = partRank q ∧
    Nat.ceil ((Real.sqrt ((partRank q : ℝ) ^ 2 + 4 * n) - partRank q) / 2) = partHeight q ∧
    Nat.ceil ((Real.sqrt ((partRank q : ℝ) ^ 2 + 4 * n) + partRank q) / 2) = partWidth q := by
  intro q; let p := equiBlockPartition n k hk1 hkn
  have hq_h : partHeight q = k := by rw [partHeight_conjugate, partWidth_equiBlockPartition]
  have hq_w : partWidth q = Nat.ceil ((n : ℝ) / k) := by
    rw [partWidth_conjugate, partHeight_equiBlockPartition]
  have hq_r : partRank q = - partRank p := partRank_conjugate p
  obtain ⟨-, -, hsqrt1, hsqrt2, -⟩ := equiBlockPartition_saturates_bounds n k hk1 hkn
  refine ⟨hq_h, hq_w, ?_, ?_, ?_, ?_⟩
  · rw [hq_h, hq_w]
  · rw [int_ceil_sub_nat (by positivity : 0 ≤ (n : ℝ) / partHeight q), hq_h, partRank, hq_h, hq_w]
  · have hsub : (Real.sqrt ((partRank q : ℝ) ^ 2 + 4 * n) - partRank q) / 2 =
        (Real.sqrt ((partRank p : ℝ) ^ 2 + 4 * n) + partRank p) / 2 := by
      rw [hq_r, Int.cast_neg, neg_sq, sub_neg_eq_add]
    rw [hsub, hsqrt2, partWidth_equiBlockPartition, hq_h]
  · have hadd : (Real.sqrt ((partRank q : ℝ) ^ 2 + 4 * n) + partRank q) / 2 =
        (Real.sqrt ((partRank p : ℝ) ^ 2 + 4 * n) - partRank p) / 2 := by
      rw [hq_r, Int.cast_neg, neg_sq, ← sub_eq_add_neg]
    rw [hadd, hsqrt1, partHeight_equiBlockPartition, hq_w]

/-! ### Section 5: `k`-partitionability, `k`-producibility, and `k`-stretchability ideals -/

/-- Order ideal of `k`-partitionable integer partitions of `n`: `{p | k ≤ partHeight p}`. -/
def kPartIntIdeal (n k : ℕ) : LowerSet (Nat.Partition n) :=
  ⟨{p : Nat.Partition n | k ≤ partHeight p}, fun _ _ hpq hp ↦ hp.trans (partHeight_anti hpq)⟩

/-- Order ideal of `k`-producible integer partitions of `n`: `{p | partWidth p ≤ k}`. -/
def kProdIntIdeal (n k : ℕ) : LowerSet (Nat.Partition n) :=
  ⟨{p : Nat.Partition n | partWidth p ≤ k}, fun _ _ hpq hp ↦ (partWidth_mono hpq).trans hp⟩

/-- Order ideal of `k`-stretchable integer partitions of `n`: `{p | partRank p ≤ k}`. -/
def kStrIntIdeal (n : ℕ) (k : ℤ) : LowerSet (Nat.Partition n) :=
  ⟨{p : Nat.Partition n | partRank p ≤ k}, fun _ _ hpq hp ↦ (partRank_mono hpq).trans hp⟩

/-- Membership in `kPartIntIdeal n k`. -/
@[simp, grind =] theorem mem_kPartIntIdeal_iff {n k : ℕ} {p : Nat.Partition n} :
    p ∈ kPartIntIdeal n k ↔ k ≤ partHeight p := Iff.rfl

/-- Membership in `kProdIntIdeal n k`. -/
@[simp, grind =] theorem mem_kProdIntIdeal_iff {n k : ℕ} {p : Nat.Partition n} :
    p ∈ kProdIntIdeal n k ↔ partWidth p ≤ k := Iff.rfl

/-- Membership in `kStrIntIdeal n k`. -/
@[simp, grind =] theorem mem_kStrIntIdeal_iff {n : ℕ} {k : ℤ} {p : Nat.Partition n} :
    p ∈ kStrIntIdeal n k ↔ partRank p ≤ k := Iff.rfl

/-- `kPartIntIdeal n k` is nonempty whenever `k ≤ n` (in particular for `1 ≤ k ≤ n`). -/
theorem kPartIntIdeal_nonempty {n k : ℕ} (hk : k ≤ n) :
    (kPartIntIdeal n k : Set (Nat.Partition n)).Nonempty := ⟨⊥, by simp [hk]⟩

/-- `kProdIntIdeal n k` is nonempty whenever `0 < n` and `1 ≤ k` (in particular for `1 ≤ k ≤ n`).
-/
theorem kProdIntIdeal_nonempty {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (kProdIntIdeal n k : Set (Nat.Partition n)).Nonempty := ⟨⊥, by simp [partWidth_bot hn, hk]⟩

/-- `kStrIntIdeal n k` is nonempty whenever `0 < n` and `-(n - 1 : ℤ) ≤ k`. -/
theorem kStrIntIdeal_nonempty {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : -(n - 1 : ℤ) ≤ k) :
    (kStrIntIdeal n k : Set (Nat.Partition n)).Nonempty :=
  ⟨⊥, by simp only [SetLike.mem_coe, mem_kStrIntIdeal_iff, partRank_bot hn]; omega⟩

/-- Chain equivalence for `k`-partitionability ideals: for `1 ≤ k, l ≤ n`,
`kPartIntIdeal n l ≤ kPartIntIdeal n k ↔ k ≤ l`. -/
theorem kPartIntIdeal_le_iff {n k l : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    kPartIntIdeal n l ≤ kPartIntIdeal n k ↔ k ≤ l := by
  refine ⟨fun hsub ↦ ?_, fun hkl p hp ↦ ?_⟩
  · let p := hookPartition n (n + 1 - l) (by omega) (by omega)
    have hp_k : k ≤ partHeight p :=
      hsub (by change l ≤ partHeight p; rw [partHeight_hookPartition]; omega)
    rw [partHeight_hookPartition] at hp_k; omega
  · change l ≤ partHeight p at hp; change k ≤ partHeight p; omega

/-- Chain equivalence for `k`-producibility ideals: for `1 ≤ k, l ≤ n`,
`kProdIntIdeal n l ≤ kProdIntIdeal n k ↔ l ≤ k`. -/
theorem kProdIntIdeal_le_iff {n k l : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    kProdIntIdeal n l ≤ kProdIntIdeal n k ↔ l ≤ k := by
  refine ⟨fun hsub ↦ ?_, fun hlk p hp ↦ ?_⟩
  · let p := hookPartition n l hl1 hln
    have hp_k : partWidth p ≤ k := hsub (by change partWidth p ≤ l; rw [partWidth_hookPartition])
    rwa [partWidth_hookPartition] at hp_k
  · change partWidth p ≤ l at hp; change partWidth p ≤ k; omega

/-- Monotonicity of `kStrIntIdeal n`: `l ≤ k → kStrIntIdeal n l ≤ kStrIntIdeal n k`. -/
theorem kStrIntIdeal_mono {n : ℕ} {k l : ℤ} (hlk : l ≤ k) :
    kStrIntIdeal n l ≤ kStrIntIdeal n k := fun p hp ↦ by
  change partRank p ≤ l at hp; change partRank p ≤ k; omega

/-- Chain equivalence for `k`-stretchability ideals whenever rank `l` is achieved by some
partition of `n`. -/
theorem kStrIntIdeal_le_iff_of_exists_rank {n : ℕ} {k l : ℤ}
    (hl : ∃ p : Nat.Partition n, partRank p = l) :
    kStrIntIdeal n l ≤ kStrIntIdeal n k ↔ l ≤ k := by
  refine ⟨fun hsub ↦ ?_, kStrIntIdeal_mono⟩; obtain ⟨p, rfl⟩ := hl; exact hsub (by simp)

private def twoRowHookPartition (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m + 2 ≤ n) :
    Nat.Partition n where
  parts := m ::ₘ 2 ::ₘ Multiset.replicate (n - m - 2) 1
  parts_pos := fun hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · rcases Multiset.mem_cons.mp hx with rfl | hx <;>
        [decide; (rw [Multiset.eq_of_mem_replicate hx]; exact Nat.one_pos)]
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

private lemma partRank_twoRowHookPartition (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m + 2 ≤ n) :
    partRank (twoRowHookPartition n m hm2 hmn) = 2 * (m : ℤ) - n := by
  have hparts : (twoRowHookPartition n m hm2 hmn).parts =
      m ::ₘ 2 ::ₘ Multiset.replicate (n - m - 2) 1 := rfl
  have hw : partWidth (twoRowHookPartition n m hm2 hmn) = m := by
    refine le_antisymm (partWidth_le fun x hx ↦ ?_)
      (le_partWidth (hparts ▸ Multiset.mem_cons_self m _))
    rw [hparts] at hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_cons.mp hx with rfl | hx <;>
        [exact hm2; (rw [Multiset.eq_of_mem_replicate hx]; omega)]
  have hh : partHeight (twoRowHookPartition n m hm2 hmn) = n - m := by
    rw [partHeight, hparts, Multiset.card_cons, Multiset.card_cons, Multiset.card_replicate]; omega
  rw [partRank, hw, hh]; omega

/-- Exact characterization of the ranks achieved by integer partitions of `n > 0`: every integer
in `[-(n - 1), n - 1]` except `-(n - 2)` and `n - 2` (when `2 ≤ n`). -/
theorem exists_partRank_eq {n : ℕ} (hn : 0 < n) (l : ℤ) :
    (∃ p : Nat.Partition n, partRank p = l) ↔
      -(n - 1 : ℤ) ≤ l ∧ l ≤ (n - 1 : ℤ) ∧
        (2 ≤ n → l ≠ -(n - 2 : ℤ) ∧ l ≠ (n - 2 : ℤ)) := by
  constructor
  · rintro ⟨p, rfl⟩
    have hh_pos : 1 ≤ partHeight p := partHeight_pos hn p
    have hw_pos : 1 ≤ partWidth p := partWidth_pos hn p
    have hsum := partHeight_add_partWidth_le hn p
    rw [partRank]; refine ⟨by omega, by omega, fun hn2 ↦ ⟨?_, ?_⟩⟩
    · rcases eq_or_lt_of_le hw_pos with hw1 | hw2
      · have hall1 : ∀ x ∈ p.parts, x = 1 :=
          fun x hx ↦ le_antisymm (hw1 ▸ le_partWidth hx) (p.parts_pos hx)
        have hsum1 : p.parts.sum = p.parts.card := by
          simpa using congrArg Multiset.sum (Multiset.eq_replicate_card.mpr hall1)
        have hh_n : partHeight p = n := by rw [partHeight, ← hsum1, p.parts_sum]
        omega
      · omega
    · rcases eq_or_lt_of_le hh_pos with hh1 | hh2
      · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hh1.symm
        have hsum_p := p.parts_sum; rw [hx, Multiset.sum_singleton] at hsum_p
        have hx_le := le_partWidth (by rw [hx]; exact Multiset.mem_singleton_self x); omega
      · omega
  · rintro ⟨hl_low, hl_high, hnot_gap⟩
    rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
    · have hl0 : l = 0 := by omega
      rw [hl0]; exact ⟨⊥, by simp⟩
    · obtain ⟨hne_low, hne_high⟩ := hnot_gap hn2
      rcases (by omega : (l + n + 1) % 2 = 0 ∨ (l + n + 1) % 2 = 1) with heven | hodd
      · refine ⟨hookPartition n (Int.toNat ((l + n + 1) / 2)) (by omega) (by omega), ?_⟩
        rw [partRank_hookPartition]; omega
      · refine ⟨twoRowHookPartition n (Int.toNat ((l + n) / 2)) (by omega) (by omega), ?_⟩
        rw [partRank_twoRowHookPartition]; omega

/-- Chain equivalence for `k`-stretchability ideals on achieved ranks: for `0 < n` and
`-(n - 1 : ℤ) ≤ k, l ≤ (n - 1 : ℤ)` with `2 ≤ n → l ≠ -(n - 2 : ℤ) ∧ l ≠ (n - 2 : ℤ)`,
`kStrIntIdeal n l ≤ kStrIntIdeal n k ↔ l ≤ k`. -/
theorem kStrIntIdeal_le_iff {n : ℕ} (hn : 0 < n) {k l : ℤ}
    (_hk_low : -(n - 1 : ℤ) ≤ k) (_hk_high : k ≤ (n - 1 : ℤ))
    (hl_low : -(n - 1 : ℤ) ≤ l) (hl_high : l ≤ (n - 1 : ℤ))
    (hl_ach : 2 ≤ n → l ≠ -(n - 2 : ℤ) ∧ l ≠ (n - 2 : ℤ)) :
    kStrIntIdeal n l ≤ kStrIntIdeal n k ↔ l ≤ k :=
  kStrIntIdeal_le_iff_of_exists_rank ((exists_partRank_eq hn l).mpr ⟨hl_low, hl_high, hl_ach⟩)

/-- Inclusion Eq. (59a): `kPartIntIdeal n k ≤ kProdIntIdeal n (n + 1 - k)`. -/
theorem kPartIntIdeal_le_kProdIntIdeal {n k : ℕ} (hn : 0 < n) :
    kPartIntIdeal n k ≤ kProdIntIdeal n (n + 1 - k) := fun p hp ↦ by
  change k ≤ partHeight p at hp; change partWidth p ≤ n + 1 - k
  have hsum := partHeight_add_partWidth_le hn p; omega

/-- Inclusion Eq. (59b): `kPartIntIdeal n k ≤ kStrIntIdeal n ((n : ℤ) + 1 - 2 * k)`. -/
theorem kPartIntIdeal_le_kStrIntIdeal {n k : ℕ} (hn : 0 < n) :
    kPartIntIdeal n k ≤ kStrIntIdeal n ((n : ℤ) + 1 - 2 * k) := fun p hp ↦ by
  change k ≤ partHeight p at hp; change partRank p ≤ (n : ℤ) + 1 - 2 * k
  rw [partRank]; have hsum := partHeight_add_partWidth_le hn p; omega

/-- Inclusion Eq. (59c): `kProdIntIdeal n k ≤ kPartIntIdeal n (⌈n / k⌉₊)`. -/
theorem kProdIntIdeal_le_kPartIntIdeal {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    kProdIntIdeal n k ≤ kPartIntIdeal n (Nat.ceil ((n : ℝ) / k)) := fun p hp ↦ by
  change partWidth p ≤ k at hp; change Nat.ceil ((n : ℝ) / k) ≤ partHeight p; rw [Nat.ceil_le]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hw_pos : (0 : ℝ) < partWidth p := Nat.cast_pos.mpr (partWidth_pos hn p)
  have hdiv : (n : ℝ) / k ≤ (n : ℝ) / partWidth p := by
    rw [div_le_div_iff₀ hk_pos hw_pos]; nlinarith [(by exact_mod_cast hp : (partWidth p : ℝ) ≤ k)]
  exact hdiv.trans (partHeight_bounds_of_partWidth hn p).1

/-- Inclusion Eq. (59d): `kProdIntIdeal n k ≤ kStrIntIdeal n (k - ⌈n / k⌉₊)`. -/
theorem kProdIntIdeal_le_kStrIntIdeal {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    kProdIntIdeal n k ≤ kStrIntIdeal n ((k : ℤ) - Nat.ceil ((n : ℝ) / k)) := fun p hp ↦ by
  have hh : Nat.ceil ((n : ℝ) / k) ≤ partHeight p :=
    (mem_kPartIntIdeal_iff.mp (kProdIntIdeal_le_kPartIntIdeal hn hk hp))
  change partWidth p ≤ k at hp; change partRank p ≤ (k : ℤ) - Nat.ceil ((n : ℝ) / k)
  rw [partRank]; omega

private lemma sqrt_sq_add_sub_anti {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    Real.sqrt (b ^ 2 + 4 * n) - b ≤ Real.sqrt (a ^ 2 + 4 * n) - a := by
  set sa := Real.sqrt (a ^ 2 + 4 * n); set sb := Real.sqrt (b ^ 2 + 4 * n)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsa_nonneg := Real.sqrt_nonneg (a ^ 2 + 4 * n)
  have hsb_nonneg := Real.sqrt_nonneg (b ^ 2 + 4 * n)
  have hsa_sq : sa ^ 2 = a ^ 2 + 4 * n := Real.sq_sqrt (by positivity)
  have hsb_sq : sb ^ 2 = b ^ 2 + 4 * n := Real.sq_sqrt (by positivity)
  have hsa_pos_sum : 0 < sa + b := by
    rcases le_total 0 b with hb | hb
    · have : 0 < sa := Real.sqrt_pos.mpr (by positivity); linarith
    · have hlt : -b < sa := by
        by_contra hnot; push Not at hnot
        have := (Real.sqrt_le_left (by linarith : 0 ≤ -b)).mp hnot; nlinarith
      linarith
  rcases le_total (sb + a) 0 with hneg | hnonneg
  · linarith
  · have hcross : sb * a ≤ sa * b := by
      rcases le_total 0 a with ha | ha
      · have hba : 0 ≤ b - a := sub_nonneg.mpr hab; have hsum_ab : 0 ≤ b + a := by linarith
        have hprod : 0 ≤ 4 * n * (b - a) * (b + a) := by positivity
        have hsq : (sb * a) ^ 2 ≤ (sa * b) ^ 2 := by
          rw [mul_pow, mul_pow, hsb_sq, hsa_sq]; nlinarith
        exact le_of_sq_le_sq hsq (mul_nonneg hsa_nonneg (ha.trans hab))
      · rcases le_total b 0 with hb | hb
        · have hba : 0 ≤ b - a := sub_nonneg.mpr hab; have hneg_ab : 0 ≤ -(a + b) := by linarith
          have hprod : 0 ≤ 4 * n * (b - a) * (-(a + b)) := by positivity
          have hsq : (sa * (-b)) ^ 2 ≤ (sb * (-a)) ^ 2 := by
            rw [mul_pow, mul_pow, hsa_sq, hsb_sq]; nlinarith
          linarith [le_of_sq_le_sq hsq (mul_nonneg hsb_nonneg (by linarith))]
        · nlinarith
    have hsq_sum : (sb + a) ^ 2 ≤ (sa + b) ^ 2 := by rw [add_sq, add_sq, hsb_sq, hsa_sq]; linarith
    linarith [le_of_sq_le_sq hsq_sum hsa_pos_sum.le]

private lemma ceil_sub_int_div_two_eq (x : ℝ) (k : ℤ) :
    Int.ceil (((Int.ceil x : ℤ) - k : ℝ) / 2) = Int.ceil ((x - k) / 2) := by
  refine le_antisymm ?_ ?_ <;> rw [Int.ceil_le, div_le_iff₀ (by norm_num)]
  · have h1 : (x - k) / 2 ≤ Int.ceil ((x - k) / 2) := Int.le_ceil _
    have h3R : ((Int.ceil x : ℤ) : ℝ) ≤ ((2 * Int.ceil ((x - k) / 2) + k : ℤ) : ℝ) := by
      exact_mod_cast Int.ceil_le.mpr (by push_cast; linarith)
    push_cast at h3R; linarith
  · have h1 : (((Int.ceil x : ℤ) - k : ℝ) / 2) ≤ Int.ceil (((Int.ceil x : ℤ) - k : ℝ) / 2) :=
      Int.le_ceil _
    have h2 : x ≤ Int.ceil x := Int.le_ceil x; linarith

/-- Inclusion Eq. (59e) (repaired with outer ceiling, unrounded square root):
`kStrIntIdeal n k ≤ kPartIntIdeal n (Int.toNat ⌈(√(k² + 4n) - k) / 2⌉)`. -/
theorem kStrIntIdeal_le_kPartIntIdeal_sqrt {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kStrIntIdeal n k ≤
      kPartIntIdeal n (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉) := fun p hp ↦ by
  change partRank p ≤ k at hp
  change Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉ ≤ partHeight p
  have hanti := sqrt_sq_add_sub_anti hn (by exact_mod_cast hp : (partRank p : ℝ) ≤ k)
  have hbound := (partHeight_bounds_of_partRank hn p).1
  have hceil : ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉ ≤ (partHeight p : ℤ) :=
    Int.ceil_le.mpr (by rw [Int.cast_natCast]; linarith)
  omega

/-- Inclusion Eq. (59e) (repaired with outer ceiling):
`kStrIntIdeal n k ≤ kPartIntIdeal n (Int.toNat ⌈(⌈√(k² + 4n)⌉ - k) / 2⌉)`. -/
theorem kStrIntIdeal_le_kPartIntIdeal {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kStrIntIdeal n k ≤
      kPartIntIdeal n (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * n)⌉ : ℝ) - k) / 2⌉) := by
  rw [ceil_sub_int_div_two_eq]; exact kStrIntIdeal_le_kPartIntIdeal_sqrt hn k

/-- Inclusion Eq. (59f) (repaired with outer floor):
`kStrIntIdeal n k ≤ kProdIntIdeal n (Int.toNat ⌊(n + 1 + k) / 2⌋)`. -/
theorem kStrIntIdeal_le_kProdIntIdeal {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kStrIntIdeal n k ≤ kProdIntIdeal n (Int.toNat ⌊((n : ℝ) + 1 + k) / 2⌋) := fun p hp ↦ by
  change partRank p ≤ k at hp; change partWidth p ≤ Int.toNat ⌊((n : ℝ) + 1 + k) / 2⌋
  have hpR : (partRank p : ℝ) ≤ k := by exact_mod_cast hp
  have hbound := (partWidth_bounds_of_partRank hn p).2
  have hfloor : (partWidth p : ℤ) ≤ ⌊((n : ℝ) + 1 + k) / 2⌋ :=
    Int.le_floor.mpr (by rw [Int.cast_natCast]; linarith)
  omega

/-! ### Section 6: Formalization notes counterexamples -/

private lemma not_int_half_odd {q : ℚ} {z : ℤ} (hq : 2 * q = 2 * z + 1) :
    ∀ m : ℤ, (m : ℚ) ≠ q := fun m hm ↦ by
  have h2Z : 2 * m = 2 * z + 1 :=
    Int.cast_injective (by push_cast; linarith : ((2 * m : ℤ) : ℚ) = ((2 * z + 1 : ℤ) : ℚ))
  omega

/-- Counterexample demonstrating that the unrounded half-integer expressions
`\frac{1}{2}(\lceil \sqrt{k^2 + 4n} \rceil - k)` and `\frac{1}{2}(n + 1 + k)` in Eqs. (59e)–(59f)
need not be integers (taking value `3 / 2` at `n = 2, k = 0`, where `⊥ ∈ kStrIntIdeal 2 0` has
height `2 = ⌈3 / 2⌉` and width `1 = ⌊3 / 2⌋`, and taking value `5 / 2` at `n = 3, k = 1`, where
`{2, 1} ∈ kStrIntIdeal 3 1` has width `2 = ⌊5 / 2⌋ < 3`). -/
theorem erratum_half_integer_str_bounds :
    Int.ceil (Real.sqrt ((0 : ℝ) ^ 2 + 4 * 2)) = 3 ∧
    (∀ m : ℤ, (m : ℚ) ≠ ((Int.ceil (Real.sqrt ((0 : ℝ) ^ 2 + 4 * 2)) : ℤ) - 0 : ℚ) / 2) ∧
    (∀ m : ℤ, (m : ℚ) ≠ ((2 : ℚ) + 1 + 0) / 2) ∧
    ((⊥ : Nat.Partition 2) ∈ kStrIntIdeal 2 0 ∧
      partHeight (⊥ : Nat.Partition 2) = 2 ∧ partWidth (⊥ : Nat.Partition 2) = 1) ∧
    (∀ m : ℤ, (m : ℚ) ≠ ((3 : ℚ) + 1 + 1) / 2) ∧
    (∃ p : Nat.Partition 3, p ∈ kStrIntIdeal 3 1 ∧ partWidth p = 2 ∧
      p ∉ kProdIntIdeal 3 1 ∧ (⊤ : Nat.Partition 3) ∈ kProdIntIdeal 3 3 ∧
      (⊤ : Nat.Partition 3) ∉ kStrIntIdeal 3 1) := by
  have hceil8 : Int.ceil (Real.sqrt ((0 : ℝ) ^ 2 + 4 * 2)) = 3 := by
    rw [Int.ceil_eq_iff]; refine ⟨?_, ?_⟩
    · norm_num; by_contra hnot; push Not at hnot
      have hsq := (Real.sqrt_le_left (by norm_num)).mp hnot; norm_num at hsq
    · norm_num; rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨hceil8, ?_, not_int_half_odd (z := 1) (by norm_num), ?_,
    not_int_half_odd (z := 2) (by norm_num), ?_⟩
  · rw [hceil8]; exact not_int_half_odd (z := 1) (by norm_num)
  · exact ⟨by rw [mem_kStrIntIdeal_iff, partRank_bot (by decide)]; omega,
      partHeight_bot 2, partWidth_bot (by decide)⟩
  · let p := mkPart 3 [2, 1]; have hpw : partWidth p = 2 := by simp [p, mkPart, partWidth]
    have hph : partHeight p = 2 := by decide
    have hpr : partRank p = 0 := by simp [partRank, hpw, hph]
    exact ⟨p, by rw [mem_kStrIntIdeal_iff, hpr]; omega, hpw,
      by rw [mem_kProdIntIdeal_iff, hpw]; omega,
      by rw [mem_kProdIntIdeal_iff, partWidth_top 3],
      by rw [mem_kStrIntIdeal_iff, partRank_top (by decide)]; omega⟩

/-- Counterexample showing that the unguarded equivalence
`kStrIntIdeal n l ≤ kStrIntIdeal n k ↔ l ≤ k` for `-(n - 1) ≤ k, l ≤ n - 1` fails at `n = 2`
(`l = 0, k = -1`), because no partition of `2` has rank `0`. -/
theorem erratum_kStrIntIdeal_chain_iff :
    -(2 - 1 : ℤ) ≤ (-1 : ℤ) ∧ (-1 : ℤ) < (0 : ℤ) ∧ (0 : ℤ) ≤ (2 - 1 : ℤ) ∧
    kStrIntIdeal 2 0 ≤ kStrIntIdeal 2 (-1) ∧ ¬ ((0 : ℤ) ≤ -1) := by
  refine ⟨by omega, by omega, by omega, fun p hp ↦ ?_, by omega⟩
  change partRank p ≤ 0 at hp; change partRank p ≤ -1
  have h1 := partHeight_pos (by decide) p; have h2 := partWidth_pos (by decide) p
  have h3 := partHeight_add_partWidth_le (by decide : 0 < 2) p
  have hmul : 2 ≤ partHeight p * partWidth p := le_partHeight_mul_partWidth p
  rw [partRank] at hp ⊢
  rcases (by omega : partHeight p = 1 ∨ 2 ≤ partHeight p) with hh1 | hh2
  · rw [hh1, one_mul] at hmul; omega
  · omega

/-- Witness for `n = 5, m = 4` (`dualPP.tex` lines 2202–2203): `{4, 1}` has `h = 2, w = 4, r = 2`,
while `⌈5 / 2⌉₊ = 3 ≠ 4` and `⌈5 / 2 - 2⌉ = 1 ≠ 2`, so Eqs. (58b)–(58c) require the guard. -/
theorem equiBlockPartition_five_four_witness :
    let p := equiBlockPartition 5 4 (by omega) (by omega)
    partHeight p = 2 ∧ partWidth p = 4 ∧ partRank p = 2 ∧
    Nat.ceil ((5 : ℝ) / partHeight p) = 3 ∧
    Int.ceil ((5 : ℝ) / partHeight p - partHeight p) = 1 := by
  have hh : partHeight (equiBlockPartition 5 4 (by omega) (by omega)) = 2 := by
    rw [partHeight_equiBlockPartition, Nat.ceil_eq_iff (by omega)]; norm_num
  exact ⟨hh, partWidth_equiBlockPartition 5 4 (by omega) (by omega),
    by rw [partRank, partWidth_equiBlockPartition, hh]; norm_num,
    by rw [hh, Nat.ceil_eq_iff (by omega)]; norm_num, by rw [hh, Int.ceil_eq_iff]; norm_num⟩

end Papers.arxiv_1906_10798
