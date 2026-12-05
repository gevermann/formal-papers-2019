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

public import Papers.arxiv_1903_03755.HuffmanEquivalence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality of Huffman Trees and Necessity of `(P1)` and `(P2)`

This module canonicalizes optimal $D$-ary code trees for positive sorted PMFs
$P \in \mathcal{P}_n$ so that the $m$ lowest-probability leaves are children of a unique non-full
internal node at `T.maxLevel - 1`, and proves:
1. `IsHuffmanTree.isOptimal`: every Huffman tree for a positive PMF is an optimal code tree.
2. `IsHuffmanTree.hasLevelProperty`: necessity of `(P1)`.
3. `IsHuffmanTree.hasMaxLevelSiblingProperty`: necessity of `(P2)`.

## Main declarations

- `Papers.arxiv_1903_03755.IsHuffmanTree.isOptimal`: every Huffman tree is an optimal code tree.
- `Papers.arxiv_1903_03755.IsHuffmanTree.hasLevelProperty`: necessity of `(P1)`.
- `Papers.arxiv_1903_03755.IsHuffmanTree.hasMaxLevelSiblingProperty`: necessity of `(P2)`.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 2.1–2.2 (, optimality and necessity of `(P1)` and
  `(P2)`): `IsHuffmanTree.isOptimal`, `IsHuffmanTree.hasLevelProperty`,
  `IsHuffmanTree.hasMaxLevelSiblingProperty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Base case $2 \le n \le D$ for `(P2)` -/

private lemma hasMaxLevelSiblingProperty_of_all_length_one {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnD : n ≤ D) (P : SortedProbDist n) {T : CodeTree D n}
    (hlen1 : ∀ i : Fin n, (T.leaf i).length = 1) :
    HasMaxLevelSiblingProperty T P := by
  classical
  have hleaf_ch : ∀ i : Fin n, T.leaf i ∈ T.children [] := by
    intro i
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 i)
    exact (T.mem_children_iff).mpr ⟨(T.leaf_isLeaf i).1, a, ha.symm⟩
  have hch_eq : T.children [] = Finset.univ.image T.leaf := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hc
      obtain ⟨_, a, rfl⟩ := (T.mem_children_iff).mp hc
      obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix ((T.mem_children_iff).mp hc).1
      obtain ⟨t, ht⟩ := hi_pref
      cases t with
      | nil => simp only [List.append_nil] at ht; exact ⟨i, ht.symm⟩
      | cons b rest =>
        have hlen := congrArg List.length ht
        rw [hlen1 i] at hlen; simp at hlen
    · rintro ⟨i, rfl⟩; exact hleaf_ch i
  have hmax1 : T.maxLevel = 1 := by
    refine le_antisymm (Finset.sup_le fun v hv ↦ ?_) ?_
    · by_cases hnil : v = []
      · subst hnil; simp
      · obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hv
        obtain ⟨t, ht⟩ := hi_pref
        cases t with
        | nil =>
          simp only [List.append_nil] at ht
          rw [ht, hlen1 i]
        | cons a rest =>
          have hlen := congrArg List.length ht
          rw [hlen1 i] at hlen
          simp at hlen
          omega
    · calc
        1 = (T.leaf ⟨0, by omega⟩).length := (hlen1 _).symm
        _ ≤ T.maxLevel := T.length_le_maxLevel (T.leaf_isLeaf _).1
  have hm_eq : huffmanFirstMergeSize D n = n :=
    (eq_huffmanFirstMergeSize hD hn (by omega) (by omega) (by simp)).symm
  have hroot_int : T.isInternal [] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 ⟨0, by omega⟩)
    exact ⟨T.root_mem, a, by rw [← ha]; exact (T.leaf_isLeaf _).1⟩
  refine ⟨[], T.root_mem, hroot_int, by simp [hmax1], ?_, ?_, ?_⟩
  · rw [hch_eq, Finset.card_image_of_injective _ T.leaf.injective, Finset.card_univ,
      Fintype.card_fin, hm_eq]
  · rw [hch_eq, Finset.image_val_of_injOn (fun a _ b _ h ↦ T.leaf.injective h), Multiset.map_map]
    simp only [Function.comp_def, T.nodeProb_leaf]
    congr 1
    ext i
    simp [hm_eq]
  · intro v hv hint hv_ne
    exfalso
    obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hv
    obtain ⟨_, a, ha⟩ := hint
    obtain ⟨t, ht⟩ := hi_pref
    cases t with
    | nil =>
      simp only [List.append_nil] at ht
      subst ht
      exact (T.leaf_isLeaf i).2 a ha
    | cons b rest =>
      have hv_pos := List.length_pos_of_ne_nil hv_ne
      have hlen := congrArg List.length ht
      rw [hlen1 i] at hlen
      simp only [List.length_append, List.length_cons] at hlen
      omega

/-! ### Multiset uniqueness for minimum-sum subsets -/

/-- If an `m`-element subset `S ⊆ Fin n` has the same `P`-sum as the last `m` elements of `Fin n`,
then `S` and the tail have the exact same multiset of `P`-values. -/
lemma multiset_eq_tail_of_sum_eq {n m : ℕ} (P : SortedProbDist n) (hm : m ≤ n)
    {S : Finset (Fin n)} (hS_card : S.card = m)
    (hsum : ∑ i ∈ S, P i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1), P i) :
    S.val.map P = (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P := by
  classical
  let tailIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
  have htail_card : tailIdx.card = m := by
    have hbij : tailIdx = (Finset.range m).attach.image
        (fun k ↦ (⟨n - m + k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) := by
      ext i
      have hi := i.2
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro h; exact ⟨i.1 - (n - m), by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, hk, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))]
    simp
  have hcard_diff : (S \ tailIdx).card = (tailIdx \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S tailIdx
    have h2 := Finset.card_sdiff_add_card_inter tailIdx S
    rw [Finset.inter_comm] at h1
    omega
  have hsum_diff : ∑ i ∈ S \ tailIdx, P i = ∑ i ∈ tailIdx \ S, P i := by
    have h1 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := S) (s₂ := tailIdx))
    have h2 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := tailIdx) (s₂ := S))
    rw [Finset.sdiff_inter_self_left] at h1 h2
    rw [Finset.inter_comm] at h1
    linarith [show ∑ i ∈ S, P i = ∑ i ∈ tailIdx, P i from hsum]
  let e : ↥(tailIdx \ S) ≃ ↥(S \ tailIdx) :=
    (Finset.equivFinOfCardEq hcard_diff.symm).trans (Finset.equivFin (S \ tailIdx)).symm
  have hsum_nonneg : ∑ j : ↥(tailIdx \ S), (P (e j).1 - P j.1) = 0 := by
    have h1 : ∑ j : ↥(tailIdx \ S), P (e j).1 = ∑ i ∈ S \ tailIdx, P i := by
      rw [Equiv.sum_comp e (fun x : ↥(S \ tailIdx) ↦ P x.1), Finset.sum_coe_sort]
    have h2 : ∑ j : ↥(tailIdx \ S), P j.1 = ∑ i ∈ tailIdx \ S, P i := Finset.sum_coe_sort _ P
    rw [Finset.sum_sub_distrib, h1, h2, hsum_diff, sub_self]
  have hall_eq : ∀ j : ↥(tailIdx \ S), P (e j).1 = P j.1 := by
    intro j
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ sub_nonneg.mpr (by
      have hx_mem := (Finset.mem_sdiff.mp x.2).1
      have hex_not := (Finset.mem_sdiff.mp (e x).2).2
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem hex_not
      exact P.antitone (Fin.le_def.mpr (by omega))))).mp hsum_nonneg j (Finset.mem_univ j)
    linarith
  have hdiff_mult : (S \ tailIdx).val.map P = (tailIdx \ S).val.map P := by
    have hmap_e : (tailIdx \ S).val.map P =
        ((tailIdx \ S).attach.val.map (fun j : ↥(tailIdx \ S) ↦ P (e j).1)) := by
      have h1 : (tailIdx \ S).attach.val.map (fun j : ↥(tailIdx \ S) ↦ P j.1) =
          (tailIdx \ S).val.map P := by
        have hmap : (tailIdx \ S).attach.val.map (fun j : ↥(tailIdx \ S) ↦ P j.1) =
            ((tailIdx \ S).attach.val.map Subtype.val).map P :=
          (Multiset.map_map P Subtype.val _).symm
        rw [hmap, Finset.attach_val, Multiset.attach_map_val]
      rw [← h1]
      exact Multiset.map_congr rfl fun j _ ↦ (hall_eq j).symm
    rw [hmap_e]
    have hbij_val : (tailIdx \ S).attach.val.map (fun j : ↥(tailIdx \ S) ↦ (e j).1) =
        (S \ tailIdx).val := by
      have heq_fin : (tailIdx \ S).attach.image (fun j : ↥(tailIdx \ S) ↦ (e j).1) =
          S \ tailIdx := by
        ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a, _, rfl⟩; exact (e a).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, Finset.mem_attach _ _, by simp⟩
      have hinj : Set.InjOn (fun j : ↥(tailIdx \ S) ↦ (e j).1) (tailIdx \ S).attach :=
        fun a _ b _ h ↦ e.injective (Subtype.ext h)
      have hmap_val : ((tailIdx \ S).attach.image (fun j : ↥(tailIdx \ S) ↦ (e j).1)).val =
          (tailIdx \ S).attach.val.map (fun j : ↥(tailIdx \ S) ↦ (e j).1) :=
        Finset.image_val_of_injOn hinj
      rw [← hmap_val, heq_fin]
    rw [← hbij_val, Multiset.map_map]
    rfl
  have hS_sp : (S \ tailIdx).val + (S ∩ tailIdx).val = S.val := by
    have heq :
        (S \ tailIdx).disjUnion (S ∩ tailIdx) (Finset.disjoint_sdiff_inter S tailIdx) = S := by
      ext x
      simp only [Finset.mem_disjUnion, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.disjUnion_val (h := Finset.disjoint_sdiff_inter S tailIdx), heq]
  have hT_sp : (tailIdx \ S).val + (tailIdx ∩ S).val = tailIdx.val := by
    have heq :
        (tailIdx \ S).disjUnion (tailIdx ∩ S) (Finset.disjoint_sdiff_inter tailIdx S) =
          tailIdx := by
      ext x
      simp only [Finset.mem_disjUnion, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.disjUnion_val (h := Finset.disjoint_sdiff_inter tailIdx S), heq]
  rw [← hS_sp, ← hT_sp, Multiset.map_add, Multiset.map_add, hdiff_mult, Finset.inter_comm]

/-! ### Leaf swapping and canonicalization of optimal trees -/

private def swapLeaves {D n : ℕ} (hn : 2 ≤ n) (T : CodeTree D n) (i j : Fin n) :
    CodeTree D n :=
  let c' : Fin n → List (Fin D) := fun k ↦ T.leaf (Equiv.swap i j k)
  have hc'_pf : IsPrefixFreeCode c' := by
    rw [isPrefixFreeCode_iff_forall_prefix]
    intro a b hpref
    exact (Equiv.swap i j).injective
      (isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf _ _ hpref)
  CodeTree.ofPrefixFreeCode (by omega) c' hc'_pf

private lemma swapLeaves_leaf {D n : ℕ} (hn : 2 ≤ n) (T : CodeTree D n) (i j : Fin n)
    (hij : i ≠ j) (k : Fin n) :
    (swapLeaves hn T i j).leaf k =
      if k = i then T.leaf j else if k = j then T.leaf i else T.leaf k := by
  change T.leaf (Equiv.swap i j k) = _
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne]

private lemma swapLeaves_nodes {D n : ℕ} (hn : 2 ≤ n) (T : CodeTree D n) (i j : Fin n) :
    (swapLeaves hn T i j).nodes = T.nodes := by
  ext w
  dsimp only [swapLeaves]
  rw [CodeTree.mem_ofPrefixFreeCode_nodes]
  constructor
  · rintro ⟨k, hk⟩
    exact T.prefix_closed (T.leaf_isLeaf (Equiv.swap i j k)).1 hk
  · intro hw
    obtain ⟨k, hk⟩ := T.exists_leaf_prefix hw
    refine ⟨Equiv.swap i j k, ?_⟩
    simpa using hk

private lemma swapLeaves_expectedLength {D n : ℕ} (hn : 2 ≤ n) (T : CodeTree D n)
    (P : SortedProbDist n) (i j : Fin n) (hij : i ≠ j) :
    (swapLeaves hn T i j).expectedLength P =
      T.expectedLength P +
        (((T.leaf j).length : ℝ) - (T.leaf i).length) * (P i - P j) := by
  rw [CodeTree.expectedLength_def, CodeTree.expectedLength_def]
  simp only [swapLeaves_leaf hn T i j hij]
  have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun k ↦ P k * ((T.leaf k).length : ℝ)) hi_mem,
    ← Finset.add_sum_erase _ _ hj_mem]
  have hsum_rest :
      ∑ k ∈ (Finset.univ.erase i).erase j,
        P k * ((if k = i then T.leaf j else if k = j then T.leaf i else T.leaf k).length : ℝ) =
      ∑ k ∈ (Finset.univ.erase i).erase j, P k * ((T.leaf k).length : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [hsum_rest]
  simp [hij.symm]
  ring

/-- Single reduction step merging one child from `u₂` into `u₁` at `T.maxLevel - 1`. -/
private lemma reduce_two_nonfull_bottom {D n : ℕ} (hD : 2 ≤ D) (hDn : D < n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hopt : IsOptimalTree D P T)
    {u₁ u₂ : List (Fin D)} (hu_ne : u₁ ≠ u₂)
    (hu₁_mem : u₁ ∈ T.nodes) (hu₁_int : T.isInternal u₁)
    (hu₁_len : u₁.length + 1 = T.maxLevel) (hu₁_ltD : (T.children u₁).card < D)
    (hu₂_mem : u₂ ∈ T.nodes) (hu₂_int : T.isInternal u₂)
    (hu₂_len : u₂.length + 1 = T.maxLevel)
    (hle_k : (T.children u₂).card ≤ (T.children u₁).card) :
    ∃ T' : CodeTree D n, IsOptimalTree D P T' ∧
      (∑ v ∈ T.nodes.filter (fun v ↦ v.length + 1 = T.maxLevel ∧ 0 < (T.children v).card),
        (T.children v).card ^ 2) <
      (∑ v ∈ T'.nodes.filter (fun v ↦ v.length + 1 = T'.maxLevel ∧ 0 < (T'.children v).card),
        (T'.children v).card ^ 2) := by
  classical
  have hcard_filt : (Finset.univ.filter (fun a : Fin D ↦ u₁ ++ [a] ∈ T.nodes)).card <
      (Finset.univ : Finset (Fin D)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hbij : T.children u₁ =
        (Finset.univ.filter (fun a : Fin D ↦ u₁ ++ [a] ∈ T.nodes)).image (fun a ↦ u₁ ++ [a]) := by
      ext w
      simp only [T.mem_children_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw, a, rfl⟩; exact ⟨a, hw, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦
      List.singleton_injective (List.append_cancel_left h))] at hu₁_ltD
    exact hu₁_ltD
  obtain ⟨a₁, _, ha₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_filt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁_not
  have ⟨_, a₂, ha₂_mem⟩ := hu₂_int
  have ha₂_leaf : T.isLeaf (u₂ ++ [a₂]) :=
    T.isLeaf_of_length_eq_maxLevel ha₂_mem (by simp [hu₂_len])
  obtain ⟨i₀, hi₀⟩ := (T.isLeaf_iff_mem_range).mp ha₂_leaf
  let c' : Fin n → List (Fin D) := Function.update T.leaf i₀ (u₁ ++ [a₁])
  have hc'_pf : IsPrefixFreeCode c' := by
    rw [isPrefixFreeCode_iff_forall_prefix]
    intro i j hpref
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · subst hi
      simp only [c', Function.update_self, Function.update_of_ne hj] at hpref
      exfalso
      obtain ⟨t, ht⟩ := hpref
      cases t with
      | nil =>
        simp only [List.append_nil] at ht
        exact ha₁_not (ht ▸ (T.leaf_isLeaf j).1)
      | cons b rest =>
        exact ha₁_not (T.prefix_closed (T.leaf_isLeaf j).1
          ⟨b :: rest, by simpa [List.append_assoc] using ht⟩)
    · subst hj
      simp only [c', Function.update_self, Function.update_of_ne hi] at hpref
      exfalso
      have hlen_le := hpref.length_le
      simp only [List.length_append, List.length_singleton, hu₁_len] at hlen_le
      by_cases heq_u₁ : T.leaf i = u₁
      · have ⟨_, a, ha⟩ := hu₁_int
        rw [← heq_u₁] at ha
        exact (T.leaf_isLeaf i).2 a ha
      · by_cases heq_ua : T.leaf i = u₁ ++ [a₁]
        · exact ha₁_not (heq_ua ▸ (T.leaf_isLeaf i).1)
        · have hpref_u₁ : T.leaf i <+: u₁ := by
            obtain ⟨r, hr⟩ := hpref
            cases r with
            | nil => exact absurd (by simpa using hr) heq_ua
            | cons b r' =>
              have hlen_hr := congrArg List.length hr
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen_hr
              have htake : T.leaf i = (u₁ ++ [a₁]).take (T.leaf i).length := by
                rw [← hr, List.take_left]
              rw [htake, List.take_append_of_le_length (by omega)]
              exact List.take_prefix _ _
          obtain ⟨s, hs⟩ := hpref_u₁
          cases s with
          | nil => exact heq_u₁ (by simpa using hs)
          | cons b' rest' =>
            exact (T.leaf_isLeaf i).2 b' (T.prefix_closed hu₁_mem
              ⟨rest', by simpa [List.append_assoc] using hs⟩)
    · simp only [c', Function.update_of_ne hi, Function.update_of_ne hj] at hpref
      exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hpref
  let T' := CodeTree.ofPrefixFreeCode (by omega : 1 ≤ n) c' hc'_pf
  have hlen_c' : ∀ i : Fin n, (c' i).length = (T.leaf i).length := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp [c', hi₀, hu₁_len, hu₂_len]
    · simp [c', hi]
  have hopt' : IsOptimalTree D P T' := by
    refine le_antisymm ?_ (minExpectedLength_le_expectedLength T' P)
    rw [← hopt, T'.expectedLength_def, T.expectedLength_def]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hli : T'.leaf i = c' i := rfl
    rw [hli, hlen_c' i]
  have hmax' : T'.maxLevel = T.maxLevel := by
    refine le_antisymm (Finset.sup_le fun v hv ↦ ?_) ?_
    · obtain ⟨i, hi_pref⟩ :=
        (CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf v).mp hv
      exact hi_pref.length_le.trans
        ((hlen_c' i).le.trans (T.length_le_maxLevel (T.leaf_isLeaf i).1))
    · calc
        T.maxLevel = (T'.leaf i₀).length := by
          have hli : T'.leaf i₀ = u₁ ++ [a₁] := by
            dsimp only [T']
            rw [CodeTree.ofPrefixFreeCode_leaf]
            simp [c']
          rw [hli]; simp [hu₁_len]
        _ ≤ T'.maxLevel := T'.length_le_maxLevel (T'.leaf_isLeaf i₀).1
  have hch_bot : ∀ v : List (Fin D), v.length + 1 = T.maxLevel →
      T'.children v =
        if v = u₁ then insert (u₁ ++ [a₁]) (T.children u₁)
        else if v = u₂ then (T.children u₂).erase (u₂ ++ [a₂])
        else T.children v := by
    intro v hv_len
    ext w
    rw [T'.mem_children_iff]
    split_ifs with hvu₁ hvu₂
    · subst hvu₁
      simp only [Finset.mem_insert, T.mem_children_iff]
      constructor
      · rintro ⟨hw', a, rfl⟩
        rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf] at hw'
        obtain ⟨i, hi_pref⟩ := hw'
        have hlen_w : (v ++ [a]).length = (c' i).length := by
          rw [hlen_c' i]
          have hle := T.length_le_maxLevel (T.leaf_isLeaf i).1
          simp only [List.length_append, List.length_singleton, hu₁_len]
          have hle_pref := hi_pref.length_le
          rw [hlen_c' i] at hle_pref
          simp only [List.length_append, List.length_singleton, hu₁_len] at hle_pref
          omega
        have hw_eq : v ++ [a] = c' i := List.IsPrefix.eq_of_length hi_pref hlen_w
        by_cases hi0 : i = i₀
        · subst hi0
          simp only [c', Function.update_self] at hw_eq
          exact Or.inl hw_eq
        · simp only [c', Function.update_of_ne hi0] at hw_eq
          exact Or.inr ⟨hw_eq ▸ (T.leaf_isLeaf i).1, a, rfl⟩
      · rintro (rfl | ⟨hw_mem, a, rfl⟩)
        · refine ⟨?_, a₁, rfl⟩
          rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf]
          exact ⟨i₀, by simp [c']⟩
        · have hw_leaf := T.isLeaf_of_length_eq_maxLevel hw_mem (by simp [hu₁_len])
          obtain ⟨i, hi⟩ := (T.isLeaf_iff_mem_range).mp hw_leaf
          have hi_ne : i ≠ i₀ := by
            intro heq
            subst heq
            have hdrop : (v ++ [a]).dropLast = (u₂ ++ [a₂]).dropLast :=
              congrArg List.dropLast (hi.symm.trans hi₀)
            simp only [List.dropLast_concat] at hdrop
            exact hu_ne hdrop
          refine ⟨?_, a, rfl⟩
          rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf]
          exact ⟨i, by simp [c', hi_ne, hi]⟩
    · subst hvu₂
      simp only [Finset.mem_erase, T.mem_children_iff]
      constructor
      · rintro ⟨hw', a, rfl⟩
        rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf] at hw'
        obtain ⟨i, hi_pref⟩ := hw'
        have hlen_w : (v ++ [a]).length = (c' i).length := by
          rw [hlen_c' i]
          have hle := T.length_le_maxLevel (T.leaf_isLeaf i).1
          simp only [List.length_append, List.length_singleton, hu₂_len]
          have hle_pref := hi_pref.length_le
          rw [hlen_c' i] at hle_pref
          simp only [List.length_append, List.length_singleton, hu₂_len] at hle_pref
          omega
        have hw_eq : v ++ [a] = c' i := List.IsPrefix.eq_of_length hi_pref hlen_w
        by_cases hi0 : i = i₀
        · subst hi0
          simp only [c', Function.update_self] at hw_eq
          have hdrop := congrArg List.dropLast hw_eq
          simp only [List.dropLast_concat] at hdrop
          exact absurd hdrop hu_ne.symm
        · simp only [c', Function.update_of_ne hi0] at hw_eq
          refine ⟨fun h_eq ↦ hi0 (T.leaf.injective (hw_eq.symm.trans (h_eq.trans hi₀.symm))),
            hw_eq ▸ (T.leaf_isLeaf i).1, a, rfl⟩
      · rintro ⟨hne_a₂, hw_mem, a, rfl⟩
        have hw_leaf := T.isLeaf_of_length_eq_maxLevel hw_mem (by simp [hu₂_len])
        obtain ⟨i, hi⟩ := (T.isLeaf_iff_mem_range).mp hw_leaf
        have hi_ne : i ≠ i₀ := fun heq ↦ hne_a₂ ((heq ▸ hi).symm.trans hi₀)
        refine ⟨?_, a, rfl⟩
        rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf]
        exact ⟨i, by simp [c', hi_ne, hi]⟩
    · simp only [T.mem_children_iff]
      constructor
      · rintro ⟨hw', a, rfl⟩
        rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf] at hw'
        obtain ⟨i, hi_pref⟩ := hw'
        have hlen_w : (v ++ [a]).length = (c' i).length := by
          rw [hlen_c' i]
          have hle := T.length_le_maxLevel (T.leaf_isLeaf i).1
          simp only [List.length_append, List.length_singleton, hv_len]
          have hle_pref := hi_pref.length_le
          rw [hlen_c' i] at hle_pref
          simp only [List.length_append, List.length_singleton, hv_len] at hle_pref
          omega
        have hw_eq : v ++ [a] = c' i := List.IsPrefix.eq_of_length hi_pref hlen_w
        by_cases hi0 : i = i₀
        · subst hi0
          simp only [c', Function.update_self] at hw_eq
          have hdrop := congrArg List.dropLast hw_eq
          simp only [List.dropLast_concat] at hdrop
          exact absurd hdrop hvu₁
        · simp only [c', Function.update_of_ne hi0] at hw_eq
          exact ⟨hw_eq ▸ (T.leaf_isLeaf i).1, a, rfl⟩
      · rintro ⟨hw_mem, a, rfl⟩
        have hw_leaf := T.isLeaf_of_length_eq_maxLevel hw_mem (by simp [hv_len])
        obtain ⟨i, hi⟩ := (T.isLeaf_iff_mem_range).mp hw_leaf
        have hi_ne : i ≠ i₀ := by
          intro heq
          subst heq
          have hdrop : (v ++ [a]).dropLast = (u₂ ++ [a₂]).dropLast :=
            congrArg List.dropLast (hi.symm.trans hi₀)
          simp only [List.dropLast_concat] at hdrop
          exact hvu₂ hdrop
        refine ⟨?_, a, rfl⟩
        rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf]
        exact ⟨i, by simp [c', hi_ne, hi]⟩
  have hk₂_ge3 : 3 ≤ (T.children u₂).card := by
    have hk₂_ge2 := hopt.two_le_children_card hP_pos hu₂_mem hu₂_int
    by_contra hlt3
    have hk₂_eq2 : (T.children u₂).card = 2 := by omega
    have hch_u₂ : T'.children u₂ = (T.children u₂).erase (u₂ ++ [a₂]) := by
      rw [hch_bot u₂ hu₂_len]
      simp [hu_ne.symm]
    have ha₂_ch : u₂ ++ [a₂] ∈ T.children u₂ := (T.mem_children_iff).mpr ⟨ha₂_mem, a₂, rfl⟩
    have hcard_u₂' : (T'.children u₂).card = 1 := by
      rw [hch_u₂, Finset.card_erase_of_mem ha₂_ch, hk₂_eq2]
    obtain ⟨w_rem, hw_rem⟩ := Finset.card_eq_one.mp hcard_u₂'
    have hw_in : w_rem ∈ T'.children u₂ := hw_rem ▸ Finset.mem_singleton_self w_rem
    obtain ⟨hw_mem', b_rem, rfl⟩ := (T'.mem_children_iff).mp hw_in
    have hu₂_mem' : u₂ ∈ T'.nodes := T'.prefix_closed hw_mem' ⟨[b_rem], rfl⟩
    have hu₂_int' : T'.isInternal u₂ := ⟨hu₂_mem', b_rem, hw_mem'⟩
    have := hopt'.two_le_children_card hP_pos hu₂_mem' hu₂_int'
    omega
  have ha₁_not_ch : u₁ ++ [a₁] ∉ T.children u₁ := fun h ↦
    ha₁_not ((T.mem_children_iff).mp h).1
  have ha₂_ch : u₂ ++ [a₂] ∈ T.children u₂ := (T.mem_children_iff).mpr ⟨ha₂_mem, a₂, rfl⟩
  let S_T := T.nodes.filter (fun v ↦ v.length + 1 = T.maxLevel ∧ 0 < (T.children v).card)
  let S_T' := T'.nodes.filter (fun v ↦ v.length + 1 = T'.maxLevel ∧ 0 < (T'.children v).card)
  have hu₁_ch_pos : 0 < (T.children u₁).card := by
    obtain ⟨_, a, ha⟩ := hu₁_int
    exact Finset.card_pos.mpr ⟨u₁ ++ [a], (T.mem_children_iff).mpr ⟨ha, a, rfl⟩⟩
  have hu₂_ch_pos : 0 < (T.children u₂).card := Finset.card_pos.mpr ⟨u₂ ++ [a₂], ha₂_ch⟩
  have hS_eq : S_T' = S_T := by
    ext v
    simp only [S_T', S_T, Finset.mem_filter, hmax']
    constructor
    · rintro ⟨_, hv_len, hch_pos⟩
      have hch_ne : (T'.children v).Nonempty := Finset.card_pos.mp hch_pos
      rw [hch_bot v hv_len] at hch_ne
      split_ifs at hch_ne with h1 h2
      · subst h1; exact ⟨hu₁_mem, hv_len, hu₁_ch_pos⟩
      · subst h2; exact ⟨hu₂_mem, hv_len, hu₂_ch_pos⟩
      · obtain ⟨w, hw⟩ := hch_ne
        obtain ⟨hw_mem, a, rfl⟩ := (T.mem_children_iff).mp hw
        exact ⟨T.prefix_closed hw_mem ⟨[a], rfl⟩, hv_len, Finset.card_pos.mpr ⟨_, hw⟩⟩
    · rintro ⟨_, hv_len, hch_pos_T⟩
      have hch_pos : 0 < (T'.children v).card := by
        rw [hch_bot v hv_len]
        split_ifs with h1 h2
        · simp
        · subst h2; rw [Finset.card_erase_of_mem ha₂_ch]; omega
        · exact hch_pos_T
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hch_pos
      obtain ⟨hw_mem', a, rfl⟩ := (T'.mem_children_iff).mp hw
      exact ⟨T'.prefix_closed hw_mem' ⟨[a], rfl⟩, hv_len, hch_pos⟩
  have hu₁_S : u₁ ∈ S_T := Finset.mem_filter.mpr ⟨hu₁_mem, hu₁_len, hu₁_ch_pos⟩
  have hu₂_S : u₂ ∈ S_T := Finset.mem_filter.mpr ⟨hu₂_mem, hu₂_len, hu₂_ch_pos⟩
  have hsum_T := Finset.add_sum_erase S_T (fun v ↦ (T.children v).card ^ 2) hu₁_S
  have hu₂_er : u₂ ∈ S_T.erase u₁ := Finset.mem_erase.mpr ⟨hu_ne.symm, hu₂_S⟩
  have hsum_T2 := Finset.add_sum_erase (S_T.erase u₁) (fun v ↦ (T.children v).card ^ 2) hu₂_er
  have hsum_T' := Finset.add_sum_erase S_T' (fun v ↦ (T'.children v).card ^ 2) (hS_eq ▸ hu₁_S)
  have hsum_T'2 := Finset.add_sum_erase (S_T'.erase u₁) (fun v ↦ (T'.children v).card ^ 2)
    (hS_eq ▸ hu₂_er)
  have hrest_eq : ∑ v ∈ (S_T'.erase u₁).erase u₂, (T'.children v).card ^ 2 =
      ∑ v ∈ (S_T.erase u₁).erase u₂, (T.children v).card ^ 2 := by
    rw [hS_eq]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv2 : v ≠ u₂ := (Finset.mem_erase.mp hv).1
    have hv1 : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hv_len : v.length + 1 = T.maxLevel :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2.1
    rw [hch_bot v hv_len]
    simp [hv1, hv2]
  have hc₁' : (T'.children u₁).card = (T.children u₁).card + 1 := by
    rw [hch_bot u₁ hu₁_len]
    simp [ha₁_not_ch]
  have hc₂' : (T'.children u₂).card = (T.children u₂).card - 1 := by
    rw [hch_bot u₂ hu₂_len]
    simp [hu_ne.symm, Finset.card_erase_of_mem ha₂_ch]
  refine ⟨T', hopt', ?_⟩
  change ∑ v ∈ S_T, (T.children v).card ^ 2 < ∑ v ∈ S_T', (T'.children v).card ^ 2
  rw [← hsum_T, ← hsum_T2, ← hsum_T', ← hsum_T'2, hrest_eq, hc₁', hc₂']
  have hsq_lt : (T.children u₁).card ^ 2 + (T.children u₂).card ^ 2 <
      ((T.children u₁).card + 1) ^ 2 + ((T.children u₂).card - 1) ^ 2 := by
    zify [show 1 ≤ (T.children u₂).card by omega]
    nlinarith
  omega

/-- Any optimal tree for `D < n` can be transformed without changing expected length into an
optimal tree having a unique non-full internal node `u₁` at `maxLevel - 1` of branching
`huffmanFirstMergeSize D n`. -/
private lemma exists_optimal_unique_nonfull {D n : ℕ} (hD : 2 ≤ D) (hDn : D < n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    (T₀ : CodeTree D n) (hopt₀ : IsOptimalTree D P T₀) :
    ∃ (T₁ : CodeTree D n) (u₁ : List (Fin D)),
      IsOptimalTree D P T₁ ∧
      T₁.isInternal u₁ ∧
      u₁.length + 1 = T₁.maxLevel ∧
      (T₁.children u₁).card = huffmanFirstMergeSize D n ∧
      ∀ v ∈ T₁.nodes, T₁.isInternal v → v ≠ u₁ → (T₁.children v).card = D := by
  classical
  let pot : CodeTree D n → ℕ := fun T ↦
    ∑ v ∈ T.nodes.filter (fun v ↦ v.length + 1 = T.maxLevel ∧ 0 < (T.children v).card),
      (T.children v).card ^ 2
  have hpot_le : ∀ T : CodeTree D n, pot T ≤ n * D ^ 2 := by
    intro T
    let S_bot := T.nodes.filter (fun v ↦ v.length + 1 = T.maxLevel ∧ 0 < (T.children v).card)
    have hcard_S : S_bot.card ≤ n := by
      have hex_leaf : ∀ v : S_bot, ∃ i : Fin n, v.1 <+: T.leaf i := by
        rintro ⟨v, hv⟩
        exact T.exists_leaf_prefix (Finset.mem_filter.mp hv).1
      choose f_leaf hf_leaf using hex_leaf
      have hf_inj : Function.Injective f_leaf := by
        intro v₁ v₂ heq
        have hp1 := hf_leaf v₁
        have hp2 := heq ▸ hf_leaf v₂
        have hl1 : v₁.1.length + 1 = T.maxLevel := (Finset.mem_filter.mp v₁.2).2.1
        have hl2 : v₂.1.length + 1 = T.maxLevel := (Finset.mem_filter.mp v₂.2).2.1
        rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h12 | h21
        · exact Subtype.ext (List.IsPrefix.eq_of_length h12 (by omega))
        · exact Subtype.ext (List.IsPrefix.eq_of_length h21 (by omega)).symm
      calc
        S_bot.card = Fintype.card S_bot := (Fintype.card_coe S_bot).symm
        _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective f_leaf hf_inj
        _ = n := Fintype.card_fin n
    calc
      pot T = ∑ v ∈ S_bot, (T.children v).card ^ 2 := rfl
      _ ≤ ∑ _v ∈ S_bot, D ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ Nat.pow_le_pow_left (T.card_children_le v) 2
      _ = S_bot.card * D ^ 2 := by simp
      _ ≤ n * D ^ 2 := Nat.mul_le_mul_right _ hcard_S
  let nonFull : CodeTree D n → Finset (List (Fin D)) := fun T ↦
    T.nodes.filter (fun v ↦ T.isInternal v ∧ v.length + 1 = T.maxLevel ∧ (T.children v).card < D)
  have hstep : ∀ (k : ℕ) (T : CodeTree D n),
      IsOptimalTree D P T → n * D ^ 2 - pot T ≤ k →
      ∃ T₁ : CodeTree D n, IsOptimalTree D P T₁ ∧ (nonFull T₁).card ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro T hopt hk0
      by_cases hcard1 : (nonFull T).card ≤ 1
      · exact ⟨T, hopt, hcard1⟩
      · exfalso
        have hgt1 : 1 < (nonFull T).card := by omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hle_k⟩ :
            ∃ u₁ ∈ nonFull T, ∃ u₂ ∈ nonFull T, u₁ ≠ u₂ ∧
              (T.children u₂).card ≤ (T.children u₁).card := by
          by_cases h12 : (T.children w₂).card ≤ (T.children w₁).card
          · exact ⟨w₁, hw₁, w₂, hw₂, hw_ne, h12⟩
          · exact ⟨w₂, hw₂, w₁, hw₁, hw_ne.symm, by omega⟩
        obtain ⟨hu₁_mem, hu₁_int, hu₁_len, hu₁_ltD⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨hu₂_mem, hu₂_int, hu₂_len, _⟩ := Finset.mem_filter.mp hu₂
        obtain ⟨T', _, hpot_lt⟩ := reduce_two_nonfull_bottom hD hDn hP_pos hopt hu_ne
          hu₁_mem hu₁_int hu₁_len hu₁_ltD hu₂_mem hu₂_int hu₂_len hle_k
        have := hpot_le T'
        change pot T < pot T' at hpot_lt
        omega
    | succ k ih =>
      intro T hopt hk
      by_cases hcard1 : (nonFull T).card ≤ 1
      · exact ⟨T, hopt, hcard1⟩
      · have hgt1 : 1 < (nonFull T).card := by omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hle_k⟩ :
            ∃ u₁ ∈ nonFull T, ∃ u₂ ∈ nonFull T, u₁ ≠ u₂ ∧
              (T.children u₂).card ≤ (T.children u₁).card := by
          by_cases h12 : (T.children w₂).card ≤ (T.children w₁).card
          · exact ⟨w₁, hw₁, w₂, hw₂, hw_ne, h12⟩
          · exact ⟨w₂, hw₂, w₁, hw₁, hw_ne.symm, by omega⟩
        obtain ⟨hu₁_mem, hu₁_int, hu₁_len, hu₁_ltD⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨hu₂_mem, hu₂_int, hu₂_len, _⟩ := Finset.mem_filter.mp hu₂
        obtain ⟨T', hopt', hpot_lt⟩ := reduce_two_nonfull_bottom hD hDn hP_pos hopt hu_ne
          hu₁_mem hu₁_int hu₁_len hu₁_ltD hu₂_mem hu₂_int hu₂_len hle_k
        have := hpot_le T'
        change pot T < pot T' at hpot_lt
        exact ih T' hopt' (by omega)
  obtain ⟨T₁, hopt₁, hcard_nf⟩ := hstep (n * D ^ 2 - pot T₀) T₀ hopt₀ le_rfl
  have hmax_pos : 1 ≤ T₁.maxLevel := by
    by_contra h0
    have hl0 := T₁.length_le_maxLevel (T₁.leaf_isLeaf ⟨0, by omega⟩).1
    have hl1 := T₁.length_le_maxLevel (T₁.leaf_isLeaf ⟨1, by omega⟩).1
    have heq : T₁.leaf ⟨0, by omega⟩ = T₁.leaf ⟨1, by omega⟩ :=
      (List.length_eq_zero_iff.mp (by omega)).trans (List.length_eq_zero_iff.mp (by omega)).symm
    have hv := congrArg Fin.val (T₁.leaf.injective heq)
    dsimp at hv
    omega
  by_cases hnf0 : (nonFull T₁).card = 0
  · obtain ⟨w_max, hw_max_mem, hw_max_len⟩ :=
      Finset.exists_mem_eq_sup T₁.nodes ⟨[], T₁.root_mem⟩ List.length
    have hlen_w : w_max.length = T₁.maxLevel := hw_max_len.symm
    have hw_ne : w_max ≠ [] := fun h ↦ by
      have := congrArg List.length h
      simp only [List.length_nil] at this
      omega
    let u₁ := w_max.dropLast
    have hu₁_eq : u₁ ++ [w_max.getLast hw_ne] = w_max := List.dropLast_append_getLast hw_ne
    have hu₁_mem : u₁ ∈ T₁.nodes := T₁.prefix_closed hw_max_mem ⟨[w_max.getLast hw_ne], hu₁_eq⟩
    have hu₁_int : T₁.isInternal u₁ := ⟨hu₁_mem, w_max.getLast hw_ne, by rwa [hu₁_eq]⟩
    have hu₁_len : u₁.length + 1 = T₁.maxLevel := by
      have := congrArg List.length hu₁_eq
      simp only [List.length_append, List.length_singleton, hlen_w] at this
      exact this
    have hall_D : ∀ v ∈ T₁.nodes, T₁.isInternal v → (T₁.children v).card = D := by
      intro v hv hint
      by_cases hlt : v.length + 1 < T₁.maxLevel
      · exact hopt₁.children_card_eq_D_of_lt_sub_one hP_pos hv hint hlt
      · have heq_len : v.length + 1 = T₁.maxLevel := by
          obtain ⟨_, a, ha⟩ := hint
          have := T₁.length_le_maxLevel ha
          simp only [List.length_append, List.length_singleton] at this
          omega
        by_contra hneD
        have hltD : (T₁.children v).card < D := lt_of_le_of_ne (T₁.card_children_le v) hneD
        have hmem_nf : v ∈ nonFull T₁ := Finset.mem_filter.mpr ⟨hv, hint, heq_len, hltD⟩
        rw [Finset.card_eq_zero] at hnf0
        rw [hnf0] at hmem_nf
        simp at hmem_nf
    have hm_eq_D : huffmanFirstMergeSize D n = D := by
      refine (eq_huffmanFirstMergeSize hD (by omega) hD le_rfl ?_).symm
      have hsum := T₁.sum_children_sub_one_eq (by omega : 1 ≤ n)
      let intNodes := T₁.nodes.filter (fun v ↦ T₁.isInternal v)
      have hsumD : ∑ v ∈ intNodes, ((T₁.children v).card - 1) = intNodes.card * (D - 1) := by
        calc
          ∑ v ∈ intNodes, ((T₁.children v).card - 1) = ∑ _v ∈ intNodes, (D - 1) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            obtain ⟨hv_mem, hv_int⟩ := Finset.mem_filter.mp hv
            rw [hall_D v hv_mem hv_int]
          _ = intNodes.card * (D - 1) := by simp
      refine ⟨intNodes.card - 1, ?_⟩
      have hint_pos : 1 ≤ intNodes.card :=
        Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨hu₁_mem, hu₁_int⟩⟩
      change ∑ v ∈ intNodes, ((T₁.children v).card - 1) = n - 1 at hsum
      rw [hsumD] at hsum
      calc
        (n : ℤ) - D = ((n - 1 : ℕ) : ℤ) - ((D - 1 : ℕ) : ℤ) := by omega
        _ = (intNodes.card * (D - 1) : ℕ) - (1 * (D - 1) : ℕ) := by rw [hsum, one_mul]
        _ = (D - 1) * (intNodes.card - 1) := by
          zify [show 1 ≤ D by omega, hint_pos]
          ring
    exact ⟨T₁, u₁, hopt₁, hu₁_int, hu₁_len, (hall_D u₁ hu₁_mem hu₁_int).trans hm_eq_D.symm,
      fun v hv hint _ ↦ hall_D v hv hint⟩
  · have hcard_eq1 : (nonFull T₁).card = 1 := by omega
    obtain ⟨u₁, hu₁_sing⟩ := Finset.card_eq_one.mp hcard_eq1
    have hu₁_mem_nf : u₁ ∈ nonFull T₁ := hu₁_sing ▸ Finset.mem_singleton_self u₁
    obtain ⟨hu₁_mem, hu₁_int, hu₁_len, hu₁_ltD⟩ := Finset.mem_filter.mp hu₁_mem_nf
    have hu₁_ge2 : 2 ≤ (T₁.children u₁).card := hopt₁.two_le_children_card hP_pos hu₁_mem hu₁_int
    have hothers_D : ∀ v ∈ T₁.nodes, T₁.isInternal v → v ≠ u₁ → (T₁.children v).card = D := by
      intro v hv hint hne
      by_cases hlt : v.length + 1 < T₁.maxLevel
      · exact hopt₁.children_card_eq_D_of_lt_sub_one hP_pos hv hint hlt
      · have heq_len : v.length + 1 = T₁.maxLevel := by
          obtain ⟨_, a, ha⟩ := hint
          have := T₁.length_le_maxLevel ha
          simp only [List.length_append, List.length_singleton] at this
          omega
        by_contra hneD
        have hltD : (T₁.children v).card < D := lt_of_le_of_ne (T₁.card_children_le v) hneD
        have hmem_nf : v ∈ nonFull T₁ := Finset.mem_filter.mpr ⟨hv, hint, heq_len, hltD⟩
        rw [hu₁_sing, Finset.mem_singleton] at hmem_nf
        exact hne hmem_nf
    have hm_eq : (T₁.children u₁).card = huffmanFirstMergeSize D n := by
      refine eq_huffmanFirstMergeSize hD (by omega) hu₁_ge2 (le_of_lt hu₁_ltD) ?_
      have hsum := T₁.sum_children_sub_one_eq (by omega : 1 ≤ n)
      let intNodes := T₁.nodes.filter (fun v ↦ T₁.isInternal v)
      have hu₁_intNodes : u₁ ∈ intNodes := Finset.mem_filter.mpr ⟨hu₁_mem, hu₁_int⟩
      have hsplit := Finset.add_sum_erase intNodes (fun v ↦ (T₁.children v).card - 1) hu₁_intNodes
      change ∑ v ∈ intNodes, ((T₁.children v).card - 1) = n - 1 at hsum
      rw [← hsplit] at hsum
      have her_sum : ∑ v ∈ intNodes.erase u₁, ((T₁.children v).card - 1) =
          (intNodes.erase u₁).card * (D - 1) := by
        calc
          ∑ v ∈ intNodes.erase u₁, ((T₁.children v).card - 1) =
              ∑ _v ∈ intNodes.erase u₁, (D - 1) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            obtain ⟨hne, hv_int⟩ := Finset.mem_erase.mp hv
            obtain ⟨hv_mem, hv_i⟩ := Finset.mem_filter.mp hv_int
            rw [hothers_D v hv_mem hv_i hne]
          _ = (intNodes.erase u₁).card * (D - 1) := by simp
      rw [her_sum] at hsum
      refine ⟨(intNodes.erase u₁).card, ?_⟩
      have hle_n : (T₁.children u₁).card ≤ n := by omega
      zify [hle_n, show 1 ≤ D by omega, show 1 ≤ (T₁.children u₁).card by omega,
        show 1 ≤ n by omega] at hsum ⊢
      linarith
    exact ⟨T₁, u₁, hopt₁, hu₁_int, hu₁_len, hm_eq, hothers_D⟩

/-- Swapping leaves in an optimal tree places the `m` lowest-probability leaves of `P` as the
children of the designated maximum-level internal node without changing expected length. -/
private lemma exists_optimal_lowest_at_maxLevel {D n : ℕ} (hD : 2 ≤ D) (hDn : D < n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    (T₀ : CodeTree D n) (hopt₀ : IsOptimalTree D P T₀) :
    ∃ (T₂ : CodeTree D n) (u₂ : List (Fin D)),
      T₂.isInternal u₂ ∧
      (∀ c ∈ T₂.children u₂, T₂.isLeaf c) ∧
      (T₂.children u₂).card < n ∧
      IsOptimalTree D P T₂ ∧
      T₂.childLeafIndices u₂ =
        Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1) := by
  classical
  obtain ⟨T₁, u₁, hopt₁, hu₁_int, hu₁_len, hu₁_card, _⟩ :=
    exists_optimal_unique_nonfull hD hDn hP_pos T₀ hopt₀
  let m := huffmanFirstMergeSize D n
  have hm_leD : m ≤ D := huffmanFirstMergeSize_le hD n
  let S_low : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
  have hS_low_card : S_low.card = m := by
    have hbij : S_low = (Finset.range m).attach.image
        (fun k ↦ (⟨n - m + k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) := by
      ext i
      have hi := i.2
      simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro h; exact ⟨i.1 - (n - m), by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, hk, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))]
    simp
  have hinv : ∀ (r : ℕ) (T : CodeTree D n),
      IsOptimalTree D P T → T.isInternal u₁ → u₁.length + 1 = T.maxLevel →
      (T.children u₁).card = m → (T.childLeafIndices u₁ \ S_low).card ≤ r →
      ∃ (T₂ : CodeTree D n) (hint₂ : T₂.isInternal u₁)
        (hall_leaf₂ : ∀ c ∈ T₂.children u₁, T₂.isLeaf c) (hkn₂ : (T₂.children u₁).card < n),
        IsOptimalTree D P T₂ ∧ T₂.childLeafIndices u₁ = S_low := by
    intro r
    induction r with
    | zero =>
      intro T hopt hint hlen hcard hr0
      have hall_leaf : ∀ c ∈ T.children u₁, T.isLeaf c := by
        intro c hc
        obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
        exact T.isLeaf_of_length_eq_maxLevel hc_mem (by simp [hlen])
      have hkn : (T.children u₁).card < n := by omega
      have hS_card : (T.childLeafIndices u₁).card = m :=
        (T.card_childLeafIndices hall_leaf).trans hcard
      have hsub : T.childLeafIndices u₁ ⊆ S_low :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
      have heq : T.childLeafIndices u₁ = S_low :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      exact ⟨T, hint, hall_leaf, hkn, hopt, heq⟩
    | succ r ih =>
      intro T hopt hint hlen hcard hr
      have hall_leaf : ∀ c ∈ T.children u₁, T.isLeaf c := by
        intro c hc
        obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
        exact T.isLeaf_of_length_eq_maxLevel hc_mem (by simp [hlen])
      have hkn : (T.children u₁).card < n := by omega
      have hS_card : (T.childLeafIndices u₁).card = m :=
        (T.card_childLeafIndices hall_leaf).trans hcard
      by_cases hdiff0 : (T.childLeafIndices u₁ \ S_low).card = 0
      · have hsub : T.childLeafIndices u₁ ⊆ S_low :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff0)
        exact ⟨T, hint, hall_leaf, hkn, hopt, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
      · obtain ⟨i, hi_diff⟩ :=
          Finset.card_pos.mp (by omega : 0 < (T.childLeafIndices u₁ \ S_low).card)
        obtain ⟨hi_u₁, hi_not_S⟩ := Finset.mem_sdiff.mp hi_diff
        have hcard_other : (S_low \ T.childLeafIndices u₁).card =
            (T.childLeafIndices u₁ \ S_low).card := by
          have h1 := Finset.card_sdiff_add_card_inter S_low (T.childLeafIndices u₁)
          have h2 := Finset.card_sdiff_add_card_inter (T.childLeafIndices u₁) S_low
          rw [Finset.inter_comm] at h1
          omega
        obtain ⟨j, hj_diff⟩ :=
          Finset.card_pos.mp (by omega : 0 < (S_low \ T.childLeafIndices u₁).card)
        obtain ⟨hj_S, hj_not_u₁⟩ := Finset.mem_sdiff.mp hj_diff
        have hij : i ≠ j := fun h ↦ hj_not_u₁ (h ▸ hi_u₁)
        have hli_ch : T.leaf i ∈ T.children u₁ := (Finset.mem_filter.mp hi_u₁).2
        have hli_len : (T.leaf i).length = T.maxLevel := by
          obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp hli_ch
          rw [← ha]; simp [hlen]
        have hlj_le_max : (T.leaf j).length ≤ T.maxLevel :=
          T.length_le_maxLevel (T.leaf_isLeaf j).1
        have hPi_ge_Pj : P j ≤ P i := by
          simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and] at hi_not_S hj_S
          exact P.antitone (Fin.le_def.mpr (by omega))
        have hswap_ok : (T.leaf i).length = (T.leaf j).length ∨ P i = P j := by
          by_cases hlen_eq : (T.leaf i).length = (T.leaf j).length
          · exact Or.inl hlen_eq
          · right
            have hlt_len : (T.leaf j).length < (T.leaf i).length := by omega
            have hP1 := hopt.levelProperty (T.leaf j) (T.leaf_isLeaf j).1
              (T.leaf i) (T.leaf_isLeaf i).1 hlt_len
            rw [T.nodeProb_leaf, T.nodeProb_leaf] at hP1
            exact le_antisymm hP1 hPi_ge_Pj
        let T' := swapLeaves (by omega : 2 ≤ n) T i j
        have hopt' : IsOptimalTree D P T' := by
          refine le_antisymm ?_ (minExpectedLength_le_expectedLength T' P)
          rw [← hopt, swapLeaves_expectedLength (by omega : 2 ≤ n) T P i j hij]
          rcases hswap_ok with h1 | h2
          · simp [h1]
          · simp [h2]
        have hnodes' : T'.nodes = T.nodes := swapLeaves_nodes (by omega : 2 ≤ n) T i j
        have hmax' : T'.maxLevel = T.maxLevel := by
          change T'.nodes.sup List.length = T.nodes.sup List.length
          rw [hnodes']
        have hch_u₁' : T'.children u₁ = T.children u₁ := by
          ext w
          simp only [CodeTree.mem_children_iff, hnodes']
        have hint' : T'.isInternal u₁ := by
          obtain ⟨_, a, ha⟩ := hint
          have ha_ch' : u₁ ++ [a] ∈ T'.children u₁ :=
            hch_u₁' ▸ (T.mem_children_iff).mpr ⟨ha, a, rfl⟩
          obtain ⟨ha_mem', _, _⟩ := (T'.mem_children_iff).mp ha_ch'
          exact ⟨T'.prefix_closed ha_mem' ⟨[a], rfl⟩, a, ha_mem'⟩
        have hcli' : T'.childLeafIndices u₁ =
            insert j ((T.childLeafIndices u₁).erase i) := by
          ext k
          have hk' : k ∈ T'.childLeafIndices u₁ ↔ T'.leaf k ∈ T'.children u₁ :=
            Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))
          have hk : k ∈ T.childLeafIndices u₁ ↔ T.leaf k ∈ T.children u₁ :=
            Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))
          rw [Finset.mem_insert, Finset.mem_erase, hk', hk, hch_u₁']
          rw [swapLeaves_leaf (by omega : 2 ≤ n) T i j hij]
          split_ifs with hki hkj
          · subst hki
            constructor
            · intro hlj_ch
              exfalso
              exact hj_not_u₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlj_ch⟩)
            · rintro (rfl | ⟨hne, _⟩)
              · exact absurd rfl hij
              · exact absurd rfl hne
          · subst hkj
            simp [hli_ch]
          · simp [hkj, hki]
        have hdiff_lt : (T'.childLeafIndices u₁ \ S_low).card ≤ r := by
          have hsub : T'.childLeafIndices u₁ \ S_low ⊆
              (T.childLeafIndices u₁ \ S_low).erase i := by
            intro k hk
            rw [Finset.mem_sdiff, hcli', Finset.mem_insert, Finset.mem_erase] at hk
            rw [Finset.mem_erase, Finset.mem_sdiff]
            rcases hk with ⟨rfl | ⟨hki, hk_u₁⟩, hk_not_S⟩
            · exact absurd hj_S hk_not_S
            · exact ⟨hki, hk_u₁, hk_not_S⟩
          have hle1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi_diff] at hle1
          omega
        exact ih T' hopt' hint' (hlen.trans hmax'.symm) (by rw [hch_u₁', hcard]) hdiff_lt
  obtain ⟨T₂, hint₂, hall_leaf₂, hkn₂, hopt₂, hcli₂⟩ :=
    hinv n T₁ hopt₁ hu₁_int hu₁_len hu₁_card
      ((Finset.card_le_card (Finset.sdiff_subset (s := T₁.childLeafIndices u₁) (t := S_low))).trans
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
  exact ⟨T₂, u₁, hint₂, hall_leaf₂, hkn₂, hopt₂, hcli₂⟩

/-! ### Optimality of Huffman trees and necessity of `(P1)` and `(P2)` -/

private lemma minExpectedLength_le_of_card_eq {D n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (P₁ : SortedProbDist (n - k₁ + 1)) (P₂ : SortedProbDist (n - k₂ + 1))
    (T₂ : CodeTree D (n - k₂ + 1)) (hP : (hk ▸ P₁) = P₂) :
    minExpectedLength D P₁ ≤ T₂.expectedLength P₂ := by
  subst hk
  cases hP
  exact minExpectedLength_le_expectedLength T₂ P₁

/-- Every Huffman tree for a positive PMF `P` (`2 ≤ D`, `2 ≤ n`) is an optimal code tree. -/
theorem IsHuffmanTree.isOptimal {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    IsOptimalTree D P T := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hnD : n ≤ D
    · exact isOptimalTree_of_all_length_one hD hn P (hh.length_eq_one_of_le hD hn hnD)
    · have hDn : D < n := by omega
      obtain ⟨u, hint, hall_leaf, hkn, hcard_u, hprob_u, hh'⟩ :=
        exists_contracted_huffmanTree hD hDn hh
      let S := T.childLeafIndices u
      have hS_card : S.card = (T.children u).card := T.card_childLeafIndices hall_leaf
      let P' := contractProbDist P S hS_card hkn
      have hm_ge2 : 2 ≤ huffmanFirstMergeSize D n := two_le_huffmanFirstMergeSize D n
      have hP'_pos : ∀ j : Fin (n - (T.children u).card + 1), 0 < P' j :=
        contractProbDist_pos hP_pos hS_card (by rw [hcard_u]; exact hm_ge2) hkn
      have hopt' : IsOptimalTree D P' (T.contractSiblings P u hint hall_leaf hkn) :=
        ih (n - (T.children u).card + 1) (by omega) (by omega) hP'_pos hh'
      obtain ⟨T_opt, hopt₀⟩ := exists_optimal_codeTree hD (by omega : 1 ≤ n) P
      obtain ⟨T₂, u₂, hint₂, hall_leaf₂, hkn₂, hopt₂, hcli₂⟩ :=
        exists_optimal_lowest_at_maxLevel hD hDn hP_pos T_opt hopt₀
      let S₂ := T₂.childLeafIndices u₂
      have hS₂_card : S₂.card = (T₂.children u₂).card := T₂.card_childLeafIndices hall_leaf₂
      have hS_eq_S₂ : S.card = S₂.card := by
        rw [hS_card, hcard_u, hS₂_card, ← T₂.card_childLeafIndices hall_leaf₂, hcli₂]
        have hm_le : huffmanFirstMergeSize D n ≤ n := by
          have := huffmanFirstMergeSize_le hD n; omega
        have hbij : Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1) =
            (Finset.range (huffmanFirstMergeSize D n)).attach.image
              (fun k ↦ (⟨n - huffmanFirstMergeSize D n + k.1,
                by have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) := by
          ext i
          have hi := i.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro h
            exact ⟨i.1 - (n - huffmanFirstMergeSize D n), by omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, hk, rfl⟩; dsimp; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))]
        simp
      have hprob_u₂ : T₂.nodeProb P u₂ = T.nodeProb P u := by
        rw [← T₂.sum_childLeafIndices_eq_nodeProb P hint₂ hall_leaf₂]
        change ∑ i ∈ S₂, P i = T.nodeProb P u
        rw [hprob_u]
        congr 1
      have hS₂_card_u : S₂.card = (T.children u).card := hS_eq_S₂.symm.trans hS_card
      have hP'_eq : contractProbDist P S₂ hS₂_card_u hkn = P' := by
        have hmult : S₂.val.map P = S.val.map P := by
          have hprob_sum : ∑ i ∈ S, P i =
              ∑ i ∈ Finset.univ.filter
                (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P i := by
            rw [T.sum_childLeafIndices_eq_nodeProb P hint hall_leaf, hprob_u]
          have hS_mult := multiset_eq_tail_of_sum_eq P
            (by have := huffmanFirstMergeSize_le hD n; omega)
            (hS_card.trans hcard_u) hprob_sum
          change S₂.val.map P = S.val.map P
          rw [show S₂ = Finset.univ.filter
            (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1) from hcli₂]
          exact hS_mult.symm
        exact contractProbDist_eq_of_multiset_eq P hS₂_card_u hS_card hkn hmult
      have hcard_eq : (T.children u).card = (T₂.children u₂).card := by
        rw [← hS₂_card_u, hS₂_card]
      have hexp_T : T.expectedLength P = minExpectedLength D P' + T.nodeProb P u := by
        rw [T.expectedLength_contractSiblings P hint hall_leaf hkn, hopt']
      have hexp_T₂ : T₂.expectedLength P =
          (T₂.contractSiblings P u₂ hint₂ hall_leaf₂ hkn₂).expectedLength
            (contractProbDist P S₂ hS₂_card hkn₂) + T₂.nodeProb P u₂ :=
        T₂.expectedLength_contractSiblings P hint₂ hall_leaf₂ hkn₂
      have hmin_le : minExpectedLength D P' ≤
          (T₂.contractSiblings P u₂ hint₂ hall_leaf₂ hkn₂).expectedLength
            (contractProbDist P S₂ hS₂_card hkn₂) := by
        refine minExpectedLength_le_of_card_eq hcard_eq P'
          (contractProbDist P S₂ hS₂_card hkn₂)
          (T₂.contractSiblings P u₂ hint₂ hall_leaf₂ hkn₂) ?_
        rw [← hP'_eq]
        have hP_congr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hS₁ : S₂.card = k₁) (hS₂ : S₂.card = k₂)
            (hkn₁ : k₁ < n) (hkn₂ : k₂ < n),
            (hk ▸ contractProbDist P S₂ hS₁ hkn₁) = contractProbDist P S₂ hS₂ hkn₂ := by
          intro k₁ k₂ hk hS₁ hS₂ hkn₁ hkn₂; subst hk; rfl
        exact hP_congr hcard_eq hS₂_card_u hS₂_card hkn hkn₂
      refine le_antisymm ?_ (minExpectedLength_le_expectedLength T P)
      linarith [hopt₂.symm]

/-- Necessity of `(P1)`: every Huffman tree for a positive PMF satisfies the level property. -/
theorem IsHuffmanTree.hasLevelProperty {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    HasLevelProperty T P :=
  (hh.isOptimal hD hn hP_pos).levelProperty

/-- Necessity of `(P2)`: every Huffman tree for a positive PMF satisfies the maximum-level
sibling property. -/
theorem IsHuffmanTree.hasMaxLevelSiblingProperty {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    HasMaxLevelSiblingProperty T P := by
  classical
  have hopt : IsOptimalTree D P T := hh.isOptimal hD hn hP_pos
  have hP1 : HasLevelProperty T P := hopt.levelProperty
  have hP3 : HasSiblingProperty T P := hh.hasSiblingProperty hD hn
  obtain ⟨traceNodes, _, hall_int, hfirst, _⟩ := hh.exists_ordered_internalNodes hD hn
  have hmax_pos : 1 ≤ T.maxLevel := by
    by_contra h0
    have hl0 := T.length_le_maxLevel (T.leaf_isLeaf ⟨0, by omega⟩).1
    have hl1 := T.length_le_maxLevel (T.leaf_isLeaf ⟨1, by omega⟩).1
    have heq : T.leaf ⟨0, by omega⟩ = T.leaf ⟨1, by omega⟩ :=
      (List.length_eq_zero_iff.mp (by omega)).trans (List.length_eq_zero_iff.mp (by omega)).symm
    have hv := congrArg Fin.val (T.leaf.injective heq)
    dsimp at hv
    omega
  obtain ⟨w_max, hw_max_mem, hw_max_len⟩ :=
    Finset.exists_mem_eq_sup T.nodes ⟨[], T.root_mem⟩ List.length
  have hlen_w : w_max.length = T.maxLevel := hw_max_len.symm
  have hroot_int : T.isInternal [] := by
    refine ⟨T.root_mem, ?_⟩
    have hp_pre : [] <+: w_max := List.nil_prefix
    have hw_ne_nil : [] ≠ w_max := fun h ↦ by
      have := congrArg List.length h
      simp only [List.length_nil] at this
      omega
    exact (T.isInternal_of_strict_prefix hw_max_mem hp_pre hw_ne_nil).2
  have htr_pos : 0 < traceNodes.length := by
    have hmem : [] ∈ traceNodes := (hall_int []).mpr ⟨T.root_mem, hroot_int⟩
    exact List.length_pos_of_mem hmem
  let u₀ := traceNodes.get ⟨0, htr_pos⟩
  have hu₀_mem_tr : u₀ ∈ traceNodes := List.get_mem traceNodes ⟨0, htr_pos⟩
  obtain ⟨hu₀_mem, hu₀_int⟩ := (hall_int u₀).mp hu₀_mem_tr
  obtain ⟨hu₀_card, hu₀_mult, hrest_D⟩ := hfirst htr_pos
  have hothers_u₀ : ∀ v ∈ T.nodes, T.isInternal v → v ≠ u₀ → (T.children v).card = D := by
    intro v hv hint hne
    have hv_tr : v ∈ traceNodes := (hall_int v).mpr ⟨hv, hint⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hv_tr
    rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
    · exfalso
      have : idx = ⟨0, htr_pos⟩ := Fin.ext h0
      subst this
      exact hne hidx.symm
    · have hidx_lt : idx.1 < traceNodes.length := idx.2
      have hidx_eq : idx = ⟨(idx.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hidx, hidx_eq]
      exact hrest_D ⟨(idx.1 - 1) + 1, by omega⟩ (by dsimp; omega)
  by_cases hu₀_max : u₀.length + 1 = T.maxLevel
  · exact ⟨u₀, hu₀_mem, hu₀_int, hu₀_max, hu₀_card, hu₀_mult, hothers_u₀⟩
  · have hu₀_lt : u₀.length + 1 < T.maxLevel := by
      obtain ⟨_, a, ha⟩ := hu₀_int
      have := T.length_le_maxLevel ha
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hu₀_eq_D : (T.children u₀).card = D :=
      hopt.children_card_eq_D_of_lt_sub_one hP_pos hu₀_mem hu₀_int hu₀_lt
    have hall_D : ∀ v ∈ T.nodes, T.isInternal v → (T.children v).card = D := by
      intro v hv hint
      by_cases hvu : v = u₀
      · subst hvu; exact hu₀_eq_D
      · exact hothers_u₀ v hv hint hvu
    obtain ⟨L, hL_nd, hL_mem, hL_pair, hL_sib⟩ := hP3 T.maxLevel
    have hw_in_L : w_max ∈ L := (hL_mem w_max).mpr ⟨hw_max_mem, hlen_w⟩
    have hL_pos : 0 < L.length := List.length_pos_of_mem hw_in_L
    let w₀ := L.get ⟨0, hL_pos⟩
    have hw₀_in_L : w₀ ∈ L := List.get_mem L ⟨0, hL_pos⟩
    obtain ⟨hw₀_mem, hw₀_len⟩ := (hL_mem w₀).mp hw₀_in_L
    have hw₀_ne : w₀ ≠ [] := fun h ↦ by
      have := congrArg List.length h
      simp only [List.length_nil] at this
      omega
    let p₀ := w₀.dropLast
    have hw₀_eq : p₀ ++ [w₀.getLast hw₀_ne] = w₀ := List.dropLast_append_getLast hw₀_ne
    have hp₀_mem : p₀ ∈ T.nodes := T.prefix_closed hw₀_mem ⟨[w₀.getLast hw₀_ne], hw₀_eq⟩
    have hp₀_int : T.isInternal p₀ := ⟨hp₀_mem, w₀.getLast hw₀_ne, by rwa [hw₀_eq]⟩
    have hp₀_max : p₀.length + 1 = T.maxLevel := by
      have := congrArg List.length hw₀_eq
      simp only [List.length_append, List.length_singleton, hw₀_len] at this
      exact this
    have hp₀_card : (T.children p₀).card = D := hall_D p₀ hp₀_mem hp₀_int
    have hch_in_L : ∀ c ∈ T.children p₀, c ∈ L := by
      intro c hc
      obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
      exact (hL_mem (p₀ ++ [a])).mpr ⟨hc_mem, by simp [hp₀_max]⟩
    have hch_prefix_L : ∀ k : Fin L.length, k.1 < D → (L.get k).dropLast = p₀ := by
      intro k hkD
      by_contra hne_p₀
      have hsub_idx : ∀ c ∈ T.children p₀, ∃ idx : Fin L.length, L.get idx = c :=
        fun c hc ↦ List.mem_iff_get.mp (hch_in_L c hc)
      choose f_idx hf_idx using hsub_idx
      have hf_inj : Function.Injective (fun c : T.children p₀ ↦ f_idx c.1 c.2) := by
        intro c₁ c₂ heq
        exact Subtype.ext
          ((hf_idx c₁.1 c₁.2).symm.trans ((congrArg L.get heq).trans (hf_idx c₂.1 c₂.2)))
      have hlt_k_all : ∀ c : T.children p₀, (f_idx c.1 c.2).1 < k.1 := by
        intro c
        by_contra hge_k
        push Not at hge_k
        have hdrop_c : (L.get (f_idx c.1 c.2)).dropLast = p₀ := by
          rw [hf_idx]
          obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp c.2
          rw [← ha]; simp
        have h0_le_k : (⟨0, hL_pos⟩ : Fin L.length) ≤ k := Fin.le_def.mpr (Nat.zero_le _)
        have hk_le_fc : k ≤ f_idx c.1 c.2 := Fin.le_def.mpr hge_k
        have h0_drop : (L.get ⟨0, hL_pos⟩).dropLast = p₀ := by
          change w₀.dropLast = p₀; rfl
        exact hne_p₀ (hL_sib ⟨0, hL_pos⟩ k (f_idx c.1 c.2) h0_le_k hk_le_fc
          (h0_drop.trans hdrop_c.symm))
      let g : T.children p₀ → Fin k.1 := fun c ↦ ⟨(f_idx c.1 c.2).1, hlt_k_all c⟩
      have hg_inj : Function.Injective g := by
        intro c₁ c₂ heq
        apply hf_inj
        have hval : (g c₁).1 = (g c₂).1 := congrArg Fin.val heq
        exact Fin.ext hval
      have hcard_le := Fintype.card_le_of_injective g hg_inj
      simp [hp₀_card] at hcard_le
      omega
    have hD_le_L : D ≤ L.length := by
      have hsub : T.children p₀ ⊆ L.toFinset := fun c hc ↦ List.mem_toFinset.mpr (hch_in_L c hc)
      have hcard_le := Finset.card_le_card hsub
      calc
        D = (T.children p₀).card := hp₀_card.symm
        _ ≤ L.toFinset.card := hcard_le
        _ ≤ L.length := List.toFinset_card_le L
    have hL_take_perm : (L.take D).Perm (T.children p₀).toList := by
      refine (List.perm_ext_iff_of_nodup hL_nd.take (Finset.nodup_toList _)).mpr fun c ↦ ?_
      rw [Finset.mem_toList]
      constructor
      · intro hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        rw [List.length_take, Nat.min_eq_left hD_le_L] at hi
        have hi_L : i < L.length := by omega
        let w_i := L.get ⟨i, hi_L⟩
        have hget_mem : w_i ∈ L := List.get_mem L ⟨i, hi_L⟩
        obtain ⟨hc_mem, hc_len⟩ := (hL_mem w_i).mp hget_mem
        have hc_ne : w_i ≠ [] := fun h ↦ by
          have := congrArg List.length h; simp only [List.length_nil] at this; omega
        have hdrop := hch_prefix_L ⟨i, hi_L⟩ hi
        have heq_c : p₀ ++ [w_i.getLast hc_ne] = w_i := by
          rw [← hdrop]
          exact List.dropLast_append_getLast hc_ne
        have hw_eq_elem : (L.take D)[i] = w_i := by
          rw [List.getElem_take]; rfl
        rw [hw_eq_elem]
        exact (T.mem_children_iff).mpr ⟨hc_mem, w_i.getLast hc_ne, heq_c⟩
      · intro hc
        have hc_L : c ∈ L := hch_in_L c hc
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hc_L
        have hidx_lt : idx.1 < D := by
          by_contra hge
          have hidx_lt_L := idx.2
          have hdrop_c : c.dropLast = p₀ := by
            obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp hc
            rw [← ha]; simp
          have h0_drop : (L.get ⟨0, hL_pos⟩).dropLast = p₀ := rfl
          have h_all_eq : ∀ r : Fin L.length, r.1 ≤ idx.1 → (L.get r).dropLast = p₀ := by
            intro r hr
            rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
            · have : r = ⟨0, hL_pos⟩ := Fin.ext hr0; subst this; exact h0_drop
            · exact hL_sib ⟨0, hL_pos⟩ r idx (Fin.le_def.mpr (Nat.zero_le _))
                (Fin.le_def.mpr hr) (h0_drop.trans (hidx ▸ hdrop_c).symm)
          have hex_inj : Function.Injective
              (fun k : Fin (idx.1 + 1) ↦ L.get ⟨k.1, by omega⟩) := by
            intro a b hab
            have hfin : (⟨a.1, by omega⟩ : Fin L.length) = ⟨b.1, by omega⟩ :=
              (List.Nodup.get_inj_iff hL_nd).mp hab
            have hval : (⟨a.1, by omega⟩ : Fin L.length).1 =
                (⟨b.1, by omega⟩ : Fin L.length).1 :=
              congrArg Fin.val hfin
            exact Fin.ext hval
          have hsub_ch : ∀ k : Fin (idx.1 + 1), L.get ⟨k.1, by omega⟩ ∈ T.children p₀ := by
            intro k
            have hk_lt_idx := k.2
            obtain ⟨hm, hlen_k⟩ := (hL_mem _).mp (List.get_mem L ⟨k.1, by omega⟩)
            have hne : L.get ⟨k.1, by omega⟩ ≠ [] := fun h ↦ by
              have := congrArg List.length h; simp only [List.length_nil] at this; omega
            have hd := h_all_eq ⟨k.1, by omega⟩ (by dsimp; omega)
            exact (T.mem_children_iff).mpr ⟨hm, (L.get ⟨k.1, by omega⟩).getLast hne,
              by rw [← hd]; exact List.dropLast_append_getLast hne⟩
          let g' : Fin (idx.1 + 1) → T.children p₀ :=
            fun k ↦ ⟨L.get ⟨k.1, by omega⟩, hsub_ch k⟩
          have hg'_inj : Function.Injective g' := fun a b h ↦ hex_inj (congrArg Subtype.val h)
          have hcard_le := Fintype.card_le_of_injective g' hg'_inj
          simp [hp₀_card] at hcard_le
          omega
        rw [← hidx]
        exact List.mem_iff_getElem.mpr
          ⟨idx.1, by rw [List.length_take, Nat.min_eq_left hD_le_L]; omega, by simp⟩
    have hL_le_outside : ∀ w ∈ L, ∀ i : Fin n, T.leaf i ∉ L → T.nodeProb P w ≤ P i := by
      intro w hw i hi_not
      obtain ⟨hw_mem, hw_len⟩ := (hL_mem w).mp hw
      have hi_lt : (T.leaf i).length < T.maxLevel := by
        have hle := T.length_le_maxLevel (T.leaf_isLeaf i).1
        by_contra hge
        exact hi_not ((hL_mem (T.leaf i)).mpr ⟨(T.leaf_isLeaf i).1, by omega⟩)
      have hle := hP1 (T.leaf i) (T.leaf_isLeaf i).1 w hw_mem (by omega)
      rwa [T.nodeProb_leaf] at hle
    have hL_take_le : ∀ w ∈ L.take D, ∀ v ∈ T.nodes, T.isLeaf v → v ∉ L.take D →
        T.nodeProb P w ≤ T.nodeProb P v := by
      intro w hw v _ hv_leaf hv_not
      obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp hv_leaf
      by_cases hi_L : T.leaf i ∈ L
      · obtain ⟨idx_w, hidx_w, hw_eq⟩ := List.mem_iff_getElem.mp hw
        rw [List.length_take, Nat.min_eq_left hD_le_L] at hidx_w
        obtain ⟨idx_i, hi_eq⟩ := List.mem_iff_get.mp hi_L
        have hidx_i_lt_L := idx_i.2
        have hi_ge : D ≤ idx_i.1 := by
          by_contra hlt_D
          exact hv_not (List.mem_iff_getElem.mpr ⟨idx_i.1,
            by rw [List.length_take, Nat.min_eq_left hD_le_L]; omega,
            by rw [List.getElem_take]; exact hi_eq⟩)
        have hw_eq' : L.get ⟨idx_w, by omega⟩ = w := by
          have htk : (L.take D)[idx_w] = L.get ⟨idx_w, by omega⟩ := List.getElem_take
          exact htk.symm.trans hw_eq
        rw [← hw_eq', ← hi_eq]
        exact List.pairwise_iff_get.mp hL_pair ⟨idx_w, by omega⟩ idx_i
          (Fin.lt_def.mpr (by dsimp; omega))
      · rw [T.nodeProb_leaf]
        exact hL_le_outside w (List.mem_of_mem_take hw) i hi_L
    have hp₀_mult : (T.children p₀).val.map (T.nodeProb P) =
        (Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1)).val.map P := by
      have hall_leaf_p₀ : ∀ c ∈ T.children p₀, T.isLeaf c := by
        intro c hc
        obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
        exact T.isLeaf_of_length_eq_maxLevel hc_mem (by simp [hp₀_max])
      let Sp₀ := T.childLeafIndices p₀
      have hm_le_D := huffmanFirstMergeSize_le hD n
      have hD_le_n : D ≤ n := by
        have hcard_le : (T.children p₀).card ≤ n := by
          rw [← T.card_childLeafIndices hall_leaf_p₀]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        omega
      have hSp₀_card : Sp₀.card = huffmanFirstMergeSize D n := by
        rw [T.card_childLeafIndices hall_leaf_p₀, hp₀_card, ← hu₀_card, hu₀_eq_D]
      have hSp₀_le : ∀ i ∈ Sp₀, ∀ j ∉ Sp₀, P i ≤ P j := by
        intro i hi j hj
        have hi_ch : T.leaf i ∈ T.children p₀ := (Finset.mem_filter.mp hi).2
        have hi_take : T.leaf i ∈ L.take D := hL_take_perm.mem_iff.mpr (Finset.mem_toList.mpr hi_ch)
        have hj_not_take : T.leaf j ∉ L.take D := fun hmem ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            Finset.mem_toList.mp (hL_take_perm.mem_iff.mp hmem)⟩)
        have hle := hL_take_le (T.leaf i) hi_take (T.leaf j) (T.leaf_isLeaf j).1
          (T.leaf_isLeaf j) hj_not_take
        rwa [T.nodeProb_leaf, T.nodeProb_leaf] at hle
      let tailIdx := Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1)
      have htail_card : tailIdx.card = huffmanFirstMergeSize D n := by
        have hbij : tailIdx = (Finset.range (huffmanFirstMergeSize D n)).attach.image
            (fun k ↦ (⟨n - huffmanFirstMergeSize D n + k.1,
              by have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) := by
          ext i
          have hi := i.2
          simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro h
            exact ⟨i.1 - (n - huffmanFirstMergeSize D n), by omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, hk, rfl⟩; dsimp; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))]
        simp
      have hsum_eq : ∑ i ∈ Sp₀, P i = ∑ i ∈ tailIdx, P i := by
        have hcard_d : (tailIdx \ Sp₀).card = (Sp₀ \ tailIdx).card := by
          have h1 := Finset.card_sdiff_add_card_inter tailIdx Sp₀
          have h2 := Finset.card_sdiff_add_card_inter Sp₀ tailIdx
          rw [Finset.inter_comm] at h1
          omega
        let e : ↥(tailIdx \ Sp₀) ≃ ↥(Sp₀ \ tailIdx) :=
          (Finset.equivFinOfCardEq hcard_d).trans (Finset.equivFin (Sp₀ \ tailIdx)).symm
        have hdiff_eq : ∑ i ∈ tailIdx \ Sp₀, P i = ∑ i ∈ Sp₀ \ tailIdx, P i := by
          have hle1 : ∑ x : ↥(tailIdx \ Sp₀), P x.1 ≤ ∑ x : ↥(tailIdx \ Sp₀), P (e x).1 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hx := (Finset.mem_sdiff.mp x.2).1
            have hex := (Finset.mem_sdiff.mp (e x).2).2
            simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx hex
            exact P.antitone (Fin.le_def.mpr (by omega))
          have hle2 : ∑ x : ↥(tailIdx \ Sp₀), P (e x).1 ≤ ∑ x : ↥(tailIdx \ Sp₀), P x.1 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            exact hSp₀_le (e x).1 (Finset.mem_sdiff.mp (e x).2).1 x.1 (Finset.mem_sdiff.mp x.2).2
          have heq_sub : ∑ x : ↥(tailIdx \ Sp₀), P x.1 = ∑ x : ↥(tailIdx \ Sp₀), P (e x).1 :=
            le_antisymm hle1 hle2
          rw [Equiv.sum_comp e (fun y : ↥(Sp₀ \ tailIdx) ↦ P y.1), Finset.sum_coe_sort,
            Finset.sum_coe_sort] at heq_sub
          exact heq_sub
        have h1 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := tailIdx) (s₂ := Sp₀))
        have h2 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := Sp₀) (s₂ := tailIdx))
        rw [Finset.sdiff_inter_self_left] at h1 h2
        rw [Finset.inter_comm] at h1
        linarith
      have hSp₀_mult := multiset_eq_tail_of_sum_eq P (by omega) hSp₀_card hsum_eq
      have hbij_ch : (T.children p₀).val.map (T.nodeProb P) = Sp₀.val.map P := by
        have hSp₀_eq_img : T.children p₀ = Sp₀.image T.leaf := by
          ext c
          have hmem_Sp₀ : ∀ i : Fin n, i ∈ Sp₀ ↔ T.leaf i ∈ T.children p₀ := fun i ↦
            Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
          simp only [Finset.mem_image, hmem_Sp₀]
          constructor
          · intro hc
            obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp (hall_leaf_p₀ c hc)
            exact ⟨i, hc, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact hi
        rw [hSp₀_eq_img, Finset.image_val_of_injOn (fun a _ b _ h ↦ T.leaf.injective h),
          Multiset.map_map]
        simp only [Function.comp_def, T.nodeProb_leaf]
      exact hbij_ch.trans hSp₀_mult
    exact ⟨p₀, hp₀_mem, hp₀_int, hp₀_max, by rw [hp₀_card, ← hu₀_card, hu₀_eq_D],
      hp₀_mult, fun v hv hint _ ↦ hall_D v hv hint⟩

end Papers.arxiv_1903_03755
