module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivkumar K. Manickam, "Probability Mass
   Functions for which Sources have the Maximum Minimum Expected Length", arXiv:1903.03755 (v1),
   https://arxiv.org/abs/1903.03755v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_03755.HuffmanTree

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity of the Sibling Property (P3) for Huffman Trees

This module establishes the correspondence between `WTree.internalPairs` and internal nodes of
a `CodeTree` (`PairMatchesNode`, `WTree.realizes_internalPairs_list`), extracts the chronological
internal-node ordering (`IsHuffmanTree.exists_ordered_internalNodes`), and proves the necessity
of the sibling property `(P3)` (`IsHuffmanTree.hasSiblingProperty`) in Theorem 1 of
`arXiv:1903.03755v1`.

## Main declarations

- `Papers.arxiv_1903_03755.PairMatchesNode`: matching predicate between a merge step and an
  internal node of `T`.
- `Papers.arxiv_1903_03755.WTree.realizes_internalPairs_list`: correspondence between
  `τ.internalPairs` and internal nodes of `T`.
- `Papers.arxiv_1903_03755.IsHuffmanTree.exists_ordered_internalNodes`: chronological ordering
  and child-weight monotonicity of internal nodes in a Huffman tree.
- `Papers.arxiv_1903_03755.IsHuffmanTree.hasSiblingProperty`: necessity of `(P3)`.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Theorem 1, necessity of `(P3)`:
  `IsHuffmanTree.hasSiblingProperty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### List `Forall₂` helpers -/

/-- Append compatibility for `List.Forall₂`. -/
lemma forall₂_append_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h₁ with
  | nil => simpa using h₂
  | cons ha _ ih => exact List.Forall₂.cons ha ih

/-- Flattening compatibility for nested `List.Forall₂`. -/
lemma forall₂_flatten_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {L₁ : List (List α)} {L₂ : List (List β)}
    (h : List.Forall₂ (List.Forall₂ R) L₁ L₂) :
    List.Forall₂ R L₁.flatten L₂.flatten := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons ha _ ih =>
    simp only [List.flatten_cons]
    exact forall₂_append_of_forall₂ ha ih

/-- Transfer `List.Forall₂` across a permutation on the left. -/
lemma forall₂_of_perm_left {α β : Type*} {R : α → β → Prop} {l₁ l₁' : List α}
    {l₂ : List β} (hp : l₁.Perm l₁') (hf : List.Forall₂ R l₁ l₂) :
    ∃ l₂' : List β, l₂.Perm l₂' ∧ List.Forall₂ R l₁' l₂' := by
  induction hp generalizing l₂ with
  | nil =>
    cases hf
    exact ⟨[], List.Perm.refl [], List.Forall₂.nil⟩
  | cons x _ ih =>
    cases hf with
    | cons hxy hf' =>
      obtain ⟨l₂', hp', hf''⟩ := ih hf'
      exact ⟨_ :: l₂', hp'.cons _, List.Forall₂.cons hxy hf''⟩
  | swap x y l =>
    cases hf with
    | cons hx hf₁ =>
      cases hf₁ with
      | cons hy hf₂ =>
        exact ⟨_ :: _ :: _, List.Perm.swap _ _ _, List.Forall₂.cons hy (List.Forall₂.cons hx hf₂)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨l₂', hp₁, hf₁⟩ := ih₁ hf
    obtain ⟨l₂'', hp₂, hf₂⟩ := ih₂ hf₁
    exact ⟨l₂'', hp₁.trans hp₂, hf₂⟩

/-! ### Correspondence between `WTree.internalPairs` and internal nodes of `T` -/

/-- Predicates matching a merge pair `(p, cs)` to an internal node `w` of `T`. -/
def PairMatchesNode {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    (e : WTree n × List (WTree n)) (w : List (Fin D)) : Prop :=
  e.1.ValidWeights P ∧ e.1.Realizes T w ∧ w ∈ T.nodes ∧ T.isInternal w ∧
  (T.children w).card = e.2.length ∧
  (T.children w).val.map (T.nodeProb P) = ↑(e.2.map WTree.weight)

/-- Correspondence between `τ.internalPairs` and the internal nodes of `T` in the subtree
rooted at `v`. -/
lemma WTree.realizes_internalPairs_list {D n : ℕ} {T : CodeTree D n} {P : SortedProbDist n}
    {τ : WTree n} {v : List (Fin D)} (hw : τ.ValidWeights P) (hr : τ.Realizes T v) :
    ∃ nodesList : List (List (Fin D)),
      List.Forall₂ (PairMatchesNode T P) τ.internalPairs nodesList ∧
      nodesList.Nodup ∧
      (∀ w ∈ nodesList, v <+: w) ∧
      (∀ w ∈ T.nodes, T.isInternal w → v <+: w → w ∈ nodesList) := by
  induction hr with
  | leaf i _ =>
    refine ⟨[], by simp [WTree.internalPairs_leaf], List.nodup_nil, fun _ h ↦ by simp at h,
      fun u hu hint hpref ↦ ?_⟩
    exfalso
    rcases hpref with ⟨t, ht⟩
    cases t with
    | nil =>
      simp only [List.append_nil] at ht
      subst ht
      obtain ⟨_, a, ha⟩ := hint
      exact (T.leaf_isLeaf i).2 a ha
    | cons a rest =>
      have hchild : T.leaf i ++ [a] ∈ T.nodes :=
        T.prefix_closed hu ⟨rest, by simpa [List.append_assoc] using ht⟩
      exact (T.leaf_isLeaf i).2 a hchild
  | node w cs v hv hint e he ih =>
    cases hw with
    | node _ hcs =>
      choose subLists hsub_f2 hsub_nodup hsub_pref hsub_all using fun idx : Fin cs.length ↦
        ih idx (hcs _ (List.get_mem cs idx))
      let allSub : List (List (Fin D)) := (List.ofFn subLists).flatten
      refine ⟨allSub ++ [v], ?_, ?_, ?_, ?_⟩
      · simp only [WTree.internalPairs_node]
        have hleft : List.Forall₂ (PairMatchesNode T P)
            (cs.map WTree.internalPairs).flatten allSub := by
          have hmap_eq : cs.map WTree.internalPairs =
              List.ofFn (fun idx : Fin cs.length ↦ (cs.get idx).internalPairs) := by
            apply List.ext_getElem <;> simp
          rw [hmap_eq]
          clear hmap_eq
          have hidx_f2 : List.Forall₂ (List.Forall₂ (PairMatchesNode T P))
              (List.ofFn (fun idx : Fin cs.length ↦ (cs.get idx).internalPairs))
              (List.ofFn subLists) := by
            rw [List.forall₂_iff_get]
            refine ⟨by simp, fun i hi₁ hi₂ ↦ ?_⟩
            simp only [List.get_eq_getElem, List.getElem_ofFn]
            exact hsub_f2 ⟨i, by simp only [List.length_ofFn] at hi₁; exact hi₁⟩
          exact forall₂_flatten_of_forall₂ hidx_f2
        have hright : List.Forall₂ (PairMatchesNode T P)
            [(WTree.node (cs.map WTree.weight).sum cs, cs)] [v] := by
          refine List.Forall₂.cons ⟨WTree.ValidWeights.node cs hcs,
            WTree.Realizes.node (cs.map WTree.weight).sum cs v hv hint e he, hv, hint, ?_, ?_⟩
            List.Forall₂.nil
          · rw [← Fintype.card_coe (T.children v), ← Fintype.card_fin cs.length]
            exact (Fintype.card_congr e).symm
          · have hchildren_val : (T.children v).val =
                Multiset.ofList (List.ofFn fun idx : Fin cs.length ↦ (e idx).1) := by
              refine (Multiset.Nodup.ext (T.children v).nodup ?_).mpr fun x ↦ ?_
              · rw [Multiset.coe_nodup, List.nodup_ofFn]
                intro a b hab
                exact e.injective (Subtype.ext hab)
              · simp only [Finset.mem_val, Multiset.mem_coe, List.mem_ofFn]
                constructor
                · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
                · rintro ⟨idx, rfl⟩; exact (e idx).2
            rw [hchildren_val, Multiset.map_coe, Multiset.coe_eq_coe]
            have hmap_fn : (List.ofFn fun idx : Fin cs.length ↦ (e idx).1).map (T.nodeProb P) =
                cs.map WTree.weight := by
              apply List.ext_getElem
              · simp
              · intro i hi₁ hi₂
                simp only [List.length_map] at hi₂
                simp only [List.getElem_map, List.getElem_ofFn]
                exact (WTree.realizes_weight_eq_nodeProb (hcs _ (List.get_mem cs ⟨i, hi₂⟩))
                  (he ⟨i, hi₂⟩)).symm
            rw [hmap_fn]
        exact forall₂_append_of_forall₂ hleft hright
      · rw [List.nodup_append]
        refine ⟨?_, List.nodup_singleton v, ?_⟩
        · rw [List.nodup_flatten]
          refine ⟨?_, ?_⟩
          · intro l hl
            rw [List.mem_ofFn] at hl
            obtain ⟨idx, rfl⟩ := hl
            exact hsub_nodup idx
          · rw [List.pairwise_ofFn]
            intro i j hij
            rw [List.disjoint_left]
            intro x hxi hxj
            have hpi : (e i).1 <+: x := hsub_pref i x hxi
            have hpj : (e j).1 <+: x := hsub_pref j x hxj
            obtain ⟨_, ai, hai⟩ := (T.mem_children_iff).mp (e i).2
            obtain ⟨_, aj, haj⟩ := (T.mem_children_iff).mp (e j).2
            rw [← hai] at hpi
            rw [← haj] at hpj
            rcases List.prefix_or_prefix_of_prefix hpi hpj with h | h
            · have heq_len : (v ++ [ai]).length = (v ++ [aj]).length := by simp
              have heq_w : v ++ [ai] = v ++ [aj] := List.IsPrefix.eq_of_length h heq_len
              rw [hai, haj] at heq_w
              exact absurd (e.injective (Subtype.ext heq_w)) (ne_of_lt hij)
            · have heq_len : (v ++ [aj]).length = (v ++ [ai]).length := by simp
              have heq_w : v ++ [aj] = v ++ [ai] := List.IsPrefix.eq_of_length h heq_len
              rw [hai, haj] at heq_w
              exact absurd (e.injective (Subtype.ext heq_w.symm)) (ne_of_lt hij)
        · intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy hxy
          rw [List.mem_flatten] at hx
          obtain ⟨l, hl, hxl⟩ := hx
          rw [List.mem_ofFn] at hl
          obtain ⟨idx, rfl⟩ := hl
          have hp : (e idx).1 <+: x := hsub_pref idx x hxl
          obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp (e idx).2
          rw [← ha] at hp
          have hlen := hp.length_le
          simp only [List.length_append, List.length_singleton] at hlen
          omega
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu_sub | rfl
        · rw [List.mem_flatten] at hu_sub
          obtain ⟨l, hl, hul⟩ := hu_sub
          rw [List.mem_ofFn] at hl
          obtain ⟨idx, rfl⟩ := hl
          obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp (e idx).2
          have h1 : v <+: (e idx).1 := by rw [← ha]; exact ⟨[a], rfl⟩
          exact h1.trans (hsub_pref idx u hul)
        · exact List.prefix_refl _
      · intro u hu hint_u hpref
        rw [List.mem_append, List.mem_singleton]
        by_cases huv : u = v
        · exact Or.inr huv
        · left
          rcases hpref with ⟨t, ht⟩
          cases t with
          | nil => exact absurd (by simpa using ht.symm) huv
          | cons a rest =>
            have ha_mem : v ++ [a] ∈ T.nodes :=
              T.prefix_closed hu ⟨rest, by simpa [List.append_assoc] using ht⟩
            have ha_child : v ++ [a] ∈ T.children v :=
              (T.mem_children_iff).mpr ⟨ha_mem, a, rfl⟩
            let idx := e.symm ⟨v ++ [a], ha_child⟩
            have hidx_eq : (e idx).1 = v ++ [a] := by simp [idx]
            rw [List.mem_flatten]
            refine ⟨subLists idx, List.mem_ofFn.mpr ⟨idx, rfl⟩, ?_⟩
            refine hsub_all idx u hu hint_u ?_
            rw [hidx_eq]
            exact ⟨rest, by simpa [List.append_assoc] using ht⟩

/-- Chronological internal-node sequence of a Huffman tree `T` for `P`. -/
lemma IsHuffmanTree.exists_ordered_internalNodes {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    ∃ (traceNodes : List (List (Fin D))),
      traceNodes.Nodup ∧
      (∀ w, w ∈ traceNodes ↔ w ∈ T.nodes ∧ T.isInternal w) ∧
      (∀ (hpos : 0 < traceNodes.length),
        (T.children (traceNodes.get ⟨0, hpos⟩)).card = huffmanFirstMergeSize D n ∧
        (T.children (traceNodes.get ⟨0, hpos⟩)).val.map (T.nodeProb P) =
          (Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1)).val.map P ∧
        ∀ k : Fin traceNodes.length, 1 ≤ k.1 → (T.children (traceNodes.get k)).card = D) ∧
      (∀ i j : Fin traceNodes.length, i < j →
        ∀ c₁ ∈ T.children (traceNodes.get i),
        ∀ c₂ ∈ T.children (traceNodes.get j),
        T.nodeProb P c₁ ≤ T.nodeProb P c₂) := by
  obtain ⟨τ, hF, hr⟩ := hh
  obtain ⟨trace, htr⟩ := isHuffmanForest_exists_trace hF
  obtain ⟨_, _, _, hwF, hpairs, _, hmono_tr, hfirst_tr⟩ := isHuffmanTrace_invariants hD hn htr
  have hwτ : τ.ValidWeights P := hwF τ (List.mem_singleton.mpr rfl)
  obtain ⟨nodesList, hf2, hnodup, _, hall⟩ := WTree.realizes_internalPairs_list hwτ hr
  have hpairs_τ : τ.internalPairs.Perm trace := by simpa using hpairs
  obtain ⟨traceNodes, hperm_nodes, hf2_tr⟩ := forall₂_of_perm_left hpairs_τ hf2
  have hlen_eq : trace.length = traceNodes.length := hf2_tr.length_eq
  refine ⟨traceNodes, hperm_nodes.nodup_iff.mp hnodup, ?_, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.mp hw
      have hm := (List.forall₂_iff_get.mp hf2_tr).2 i.1 (by omega) i.2
      exact ⟨hm.2.2.1, hm.2.2.2.1⟩
    · rintro ⟨hw_mem, hw_int⟩
      exact hperm_nodes.mem_iff.mp (hall w hw_mem hw_int (List.nil_prefix))
  · intro hpos
    have hpos_tr : 0 < trace.length := by omega
    obtain ⟨h0_len, h0_ms, hk_len⟩ := hfirst_tr hpos_tr
    have hm0 := (List.forall₂_iff_get.mp hf2_tr).2 0 hpos_tr hpos
    refine ⟨?_, ?_, fun k hk ↦ ?_⟩
    · rw [hm0.2.2.2.2.1]; exact h0_len
    · rw [hm0.2.2.2.2.2]; exact h0_ms
    · have hmk := (List.forall₂_iff_get.mp hf2_tr).2 k.1 (by omega) k.2
      rw [hmk.2.2.2.2.1]
      exact hk_len ⟨k.1, by omega⟩ hk
  · intro i j hij c₁ hc₁ c₂ hc₂
    have hmi := (List.forall₂_iff_get.mp hf2_tr).2 i.1 (by omega) i.2
    have hmj := (List.forall₂_iff_get.mp hf2_tr).2 j.1 (by omega) j.2
    have hmem1 : T.nodeProb P c₁ ∈
        (T.children (traceNodes.get i)).val.map (T.nodeProb P) :=
      Multiset.mem_map.mpr ⟨c₁, hc₁, rfl⟩
    have hmem2 : T.nodeProb P c₂ ∈
        (T.children (traceNodes.get j)).val.map (T.nodeProb P) :=
      Multiset.mem_map.mpr ⟨c₂, hc₂, rfl⟩
    rw [hmi.2.2.2.2.2, Multiset.mem_coe, List.mem_map] at hmem1
    rw [hmj.2.2.2.2.2, Multiset.mem_coe, List.mem_map] at hmem2
    obtain ⟨t₁, ht₁, heq1⟩ := hmem1
    obtain ⟨t₂, ht₂, heq2⟩ := hmem2
    rw [← heq1, ← heq2]
    exact hmono_tr ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij t₁ ht₁ t₂ ht₂

/-! ### Necessity of (P3) (sibling property) -/

/-- Every Huffman tree satisfies the sibling property `(P3)`. -/
theorem IsHuffmanTree.hasSiblingProperty {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    HasSiblingProperty T P := by
  classical
  obtain ⟨traceNodes, hnodup, hall_int, _, hmono⟩ := hh.exists_ordered_internalNodes hD hn
  intro l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine ⟨[[]], List.nodup_singleton [], fun v ↦ ?_, List.pairwise_singleton _ _, ?_⟩
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨T.root_mem, rfl⟩
      · rintro ⟨_, hlen⟩; exact List.length_eq_zero_iff.mp hlen
    · intro i j k hij hjk _
      have hi := i.2
      have hj := j.2
      simp only [List.length_singleton] at hi hj
      have hji : j = i := Fin.ext (by omega)
      rw [hji]
  · let block : List (Fin D) → List (List (Fin D)) :=
      fun u ↦ (T.children u).toList.mergeSort (fun a b ↦ decide (T.nodeProb P a ≤ T.nodeProb P b))
    have hperm_block : ∀ u, (block u).Perm (T.children u).toList := fun u ↦
      List.mergeSort_perm _ _
    have hblock_mem : ∀ u w, w ∈ block u ↔ w ∈ T.children u := fun u w ↦
      (hperm_block u).mem_iff.trans Finset.mem_toList
    have hblock_nodup : ∀ u, (block u).Nodup := fun u ↦
      (hperm_block u).nodup_iff.mpr (Finset.nodup_toList _)
    have hblock_sorted : ∀ u, (block u).Pairwise (fun a b ↦ T.nodeProb P a ≤ T.nodeProb P b) := by
      intro u
      have hp := List.pairwise_mergeSort' (fun a b : List (Fin D) ↦
        decide (T.nodeProb P a ≤ T.nodeProb P b)) (T.children u).toList
      exact hp.imp fun h ↦ of_decide_eq_true h
    let L_all : List (List (Fin D)) := (traceNodes.map block).flatten
    have hLall_nodup : L_all.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · rw [List.mem_map] at hb
        obtain ⟨u, _, rfl⟩ := hb
        exact hblock_nodup u
      · rw [List.pairwise_map]
        refine hnodup.imp fun {u₁ u₂} hne ↦ List.disjoint_left.mpr fun x hx hy ↦ ?_
        rw [hblock_mem] at hx hy
        obtain ⟨_, a₁, ha₁⟩ := (T.mem_children_iff).mp hx
        obtain ⟨_, a₂, ha₂⟩ := (T.mem_children_iff).mp hy
        have hdrop1 : x.dropLast = u₁ := by rw [← ha₁]; simp
        have hdrop2 : x.dropLast = u₂ := by rw [← ha₂]; simp
        exact hne (hdrop1.symm.trans hdrop2)
    have hLall_pair : L_all.Pairwise (fun a b ↦ T.nodeProb P a ≤ T.nodeProb P b) := by
      rw [List.pairwise_flatten]
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · rw [List.mem_map] at hb
        obtain ⟨u, _, rfl⟩ := hb
        exact hblock_sorted u
      · rw [List.pairwise_map]
        have hidx : (List.finRange traceNodes.length).Pairwise (· < ·) :=
          List.pairwise_lt_finRange traceNodes.length
        have hmap_fin : traceNodes = (List.finRange traceNodes.length).map traceNodes.get :=
          (List.map_get_finRange traceNodes).symm
        rw [hmap_fin, List.pairwise_map]
        refine hidx.imp fun {i j} hij x hx y hy ↦ ?_
        rw [hblock_mem] at hx hy
        exact hmono i j hij x hx y hy
    let L : List (List (Fin D)) := L_all.filter (fun w ↦ w.length = l)
    refine ⟨L, hLall_nodup.filter _, fun w ↦ ?_, hLall_pair.filter _, ?_⟩
    · simp only [L, List.mem_filter, decide_eq_true_eq, L_all, List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨⟨b, ⟨u, _, rfl⟩, hwb⟩, hlen⟩
        rw [hblock_mem] at hwb
        exact ⟨((T.mem_children_iff).mp hwb).1, hlen⟩
      · rintro ⟨hw_mem, hlen⟩
        have hw_ne : w ≠ [] := by intro hnil; simp [hnil] at hlen; omega
        have hw_eq : w.dropLast ++ [w.getLast hw_ne] = w := List.dropLast_append_getLast hw_ne
        have hu_mem : w.dropLast ∈ T.nodes :=
          T.prefix_closed hw_mem ⟨[w.getLast hw_ne], hw_eq⟩
        have hu_int : T.isInternal w.dropLast := ⟨hu_mem, w.getLast hw_ne, by rwa [hw_eq]⟩
        have hw_child : w ∈ T.children w.dropLast :=
          (T.mem_children_iff).mpr ⟨hw_mem, w.getLast hw_ne, hw_eq⟩
        refine ⟨⟨block w.dropLast, ⟨w.dropLast, (hall_int w.dropLast).mpr ⟨hu_mem, hu_int⟩,
          rfl⟩, (hblock_mem _ _).mpr hw_child⟩, hlen⟩
    · intro i j k hij hjk hdrop_ik
      by_contra hne_j
      have hmem_i : L.get i ∈ L := List.get_mem L i
      have hmem_j : L.get j ∈ L := List.get_mem L j
      have hmem_k : L.get k ∈ L := List.get_mem L k
      have hblock_drop : ∀ u ∈ traceNodes, ∀ x ∈ block u, x.dropLast = u := by
        intro u _ x hx
        rw [hblock_mem] at hx
        obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp hx
        rw [← ha]; simp
      have hmem_all_i : L.get i ∈ L_all := (List.mem_filter.mp hmem_i).1
      rw [List.mem_flatten] at hmem_all_i
      obtain ⟨bi, hbi_map, hmem_bi⟩ := hmem_all_i
      rw [List.mem_map] at hbi_map
      obtain ⟨u, hu_tr, rfl⟩ := hbi_map
      have hdrop_u : (L.get i).dropLast = u := hblock_drop u hu_tr _ hmem_bi
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hu_tr
      have hLall_split :
          L_all = (pre.map block).flatten ++ block u ++ (post.map block).flatten := by
        simp [L_all, hsplit, List.append_assoc]
      have hL_split : L = ((pre.map block).flatten.filter (fun w ↦ w.length = l)) ++
          ((block u).filter (fun w ↦ w.length = l)) ++
          ((post.map block).flatten.filter (fun w ↦ w.length = l)) := by
        simp [L, hLall_split, List.filter_append, List.append_assoc]
      have hnot_left : ∀ x ∈ (pre.map block).flatten.filter (fun w ↦ w.length = l),
          x.dropLast ≠ u := by
        intro x hx hxu
        rw [List.mem_filter, List.mem_flatten] at hx
        obtain ⟨⟨bx, hbx, hxb⟩, _⟩ := hx
        rw [List.mem_map] at hbx
        obtain ⟨ux, hux_pre, rfl⟩ := hbx
        have hux_tr : ux ∈ traceNodes := by rw [hsplit]; simp [hux_pre]
        have hdrop_ux : x.dropLast = ux := hblock_drop ux hux_tr x hxb
        have hnd : (pre ++ u :: post).Nodup := hsplit ▸ hnodup
        rw [List.nodup_append] at hnd
        exact hnd.2.2 ux hux_pre u (List.mem_cons_self ..) (hdrop_ux.symm.trans hxu)
      have hnot_right : ∀ x ∈ (post.map block).flatten.filter (fun w ↦ w.length = l),
          x.dropLast ≠ u := by
        intro x hx hxu
        rw [List.mem_filter, List.mem_flatten] at hx
        obtain ⟨⟨bx, hbx, hxb⟩, _⟩ := hx
        rw [List.mem_map] at hbx
        obtain ⟨ux, hux_post, rfl⟩ := hbx
        have hux_tr : ux ∈ traceNodes := by rw [hsplit]; simp [hux_post]
        have hdrop_ux : x.dropLast = ux := hblock_drop ux hux_tr x hxb
        have hnd : (pre ++ u :: post).Nodup := hsplit ▸ hnodup
        rw [List.nodup_append, List.nodup_cons] at hnd
        exact hnd.2.1.1 (hxu.symm ▸ hdrop_ux ▸ hux_post)
      let A₁ := (pre.map block).flatten.filter (fun w ↦ w.length = l)
      let A₂ := (block u).filter (fun w ↦ w.length = l)
      let A₃ := (post.map block).flatten.filter (fun w ↦ w.length = l)
      have hL_eq : L = A₁ ++ A₂ ++ A₃ := hL_split
      have hi_ge : A₁.length ≤ i.1 := by
        by_contra hlt_i
        push Not at hlt_i
        have hget_i : L.get i = A₁.get ⟨i.1, hlt_i⟩ := by
          simp only [List.get_eq_getElem, hL_eq, List.append_assoc]
          exact List.getElem_append_left hlt_i
        exact hnot_left (L.get i) (hget_i ▸ List.get_mem A₁ ⟨i.1, hlt_i⟩) hdrop_u
      have hk_lt : k.1 < A₁.length + A₂.length := by
        by_contra hge_k
        push Not at hge_k
        have hk_len : k.1 < (A₁ ++ A₂ ++ A₃).length := hL_eq ▸ k.2
        rw [List.length_append, List.length_append] at hk_len
        have hget_k : L.get k = A₃.get ⟨k.1 - (A₁.length + A₂.length), by omega⟩ := by
          simp only [List.get_eq_getElem, hL_eq]
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          congr 1
          simp [List.length_append]
        exact hnot_right (L.get k) (hget_k ▸ List.get_mem A₃ _)
          (hdrop_ik.symm.trans hdrop_u)
      have hj_in_A₂ : L.get j ∈ A₂ := by
        have hget_j : L.get j = (A₁ ++ A₂).get ⟨j.1, by rw [List.length_append]; omega⟩ := by
          simp only [List.get_eq_getElem, hL_eq]
          exact List.getElem_append_left (by rw [List.length_append]; omega)
        rw [hget_j]
        simp only [List.get_eq_getElem, List.getElem_append_right (by omega : A₁.length ≤ j.1)]
        exact List.get_mem A₂ _
      rw [List.mem_filter] at hj_in_A₂
      exact hne_j ((hblock_drop u hu_tr _ hj_in_A₂.1).trans hdrop_u.symm)

end Papers.arxiv_1903_03755
