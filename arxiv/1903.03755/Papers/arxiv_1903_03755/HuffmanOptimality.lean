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

public import Papers.arxiv_1903_03755.HuffmanCharacterize

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching Structure and Leaf-Count Identity for Optimal Code Trees

This module proves the branching structure of optimal $D$-ary code trees for positive PMFs
(`IsOptimalTree.two_le_children_card` and `IsOptimalTree.children_card_eq_D_of_lt_sub_one`)
together with the tree leaf-count identity `CodeTree.sum_children_sub_one_eq`, used in the
inductive characterization of Huffman trees.

## Main declarations

- `Papers.arxiv_1903_03755.IsOptimalTree.two_le_children_card`: every internal node of an
  optimal tree for a positive PMF has at least $2$ children.
- `Papers.arxiv_1903_03755.IsOptimalTree.children_card_eq_D_of_lt_sub_one`: every internal
  node strictly above `T.maxLevel - 1` has full branching degree `D`.
- `Papers.arxiv_1903_03755.CodeTree.sum_children_sub_one_eq`: leaf-count identity
  $\sum_{v \text{ internal}} (\lvert T.\mathrm{children}(v) \rvert - 1) = n - 1$.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 2.2 (Theorem 1 prerequisites, ):
  `IsOptimalTree.two_le_children_card`, `IsOptimalTree.children_card_eq_D_of_lt_sub_one`,
  `CodeTree.sum_children_sub_one_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Branching structure of optimal code trees -/

/-- Every internal node of an optimal tree for a positive PMF has at least $2$ children. -/
theorem IsOptimalTree.two_le_children_card {D n : ℕ} {P : SortedProbDist n}
    (hP_pos : ∀ i : Fin n, 0 < P i) {T : CodeTree D n} (hopt : IsOptimalTree D P T)
    {u : List (Fin D)} (hu : u ∈ T.nodes) (hint : T.isInternal u) :
    2 ≤ (T.children u).card := by
  classical
  by_contra hlt
  obtain ⟨_, a₀, ha₀_mem⟩ := hint
  have ha₀_child : u ++ [a₀] ∈ T.children u :=
    (T.mem_children_iff).mpr ⟨ha₀_mem, a₀, rfl⟩
  have hcard1 : (T.children u).card = 1 := by
    have hpos : 1 ≤ (T.children u).card := Finset.card_pos.mpr ⟨u ++ [a₀], ha₀_child⟩
    omega
  have hall_eq : ∀ a : Fin D, u ++ [a] ∈ T.nodes → a = a₀ := by
    intro a ha
    have hmem : u ++ [a] ∈ T.children u := (T.mem_children_iff).mpr ⟨ha, a, rfl⟩
    have hsing := Finset.card_eq_one.mp hcard1
    obtain ⟨w, hw⟩ := hsing
    rw [hw, Finset.mem_singleton] at hmem ha₀_child
    have heq : u ++ [a] = u ++ [a₀] := hmem.trans ha₀_child.symm
    exact List.singleton_injective (List.append_cancel_left heq)
  have hleaf_ne_u : ∀ i : Fin n, T.leaf i ≠ u := by
    intro i heq
    subst heq
    exact (T.leaf_isLeaf i).2 a₀ ha₀_mem
  let contract : List (Fin D) → List (Fin D) := fun w ↦
    if u ++ [a₀] <+: w then u ++ w.drop (u.length + 1) else w
  let c' : Fin n → List (Fin D) := fun i ↦ contract (T.leaf i)
  have hc'_pf : IsPrefixFreeCode c' := by
    rw [isPrefixFreeCode_iff_forall_prefix]
    intro i j hpref
    by_cases hpi : u ++ [a₀] <+: T.leaf i <;> by_cases hpj : u ++ [a₀] <+: T.leaf j
    · obtain ⟨qi, hqi⟩ := hpi
      obtain ⟨qj, hqj⟩ := hpj
      have hci : c' i = u ++ qi := by
        simp only [c', contract, ← hqi, List.prefix_append, ↓reduceIte]
        have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
        rw [← hlen, List.drop_left]
      have hcj : c' j = u ++ qj := by
        simp only [c', contract, ← hqj, List.prefix_append, ↓reduceIte]
        have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
        rw [← hlen, List.drop_left]
      rw [hci, hcj, List.prefix_append_right_inj] at hpref
      have hleaf_pref : T.leaf i <+: T.leaf j := by
        rw [← hqi, ← hqj]
        exact (List.prefix_append_right_inj (u ++ [a₀])).mpr hpref
      exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hleaf_pref
    · obtain ⟨qi, hqi⟩ := hpi
      have hci : c' i = u ++ qi := by
        simp only [c', contract, ← hqi, List.prefix_append, ↓reduceIte]
        have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
        rw [← hlen, List.drop_left]
      have hcj : c' j = T.leaf j := by simp [c', contract, hpj]
      rw [hci, hcj] at hpref
      exfalso
      obtain ⟨t, ht⟩ := (List.prefix_append u qi).trans hpref
      cases t with
      | nil => exact absurd (by simpa using ht.symm) (hleaf_ne_u j)
      | cons a rest =>
        have ha_mem : u ++ [a] ∈ T.nodes :=
          T.prefix_closed (T.leaf_isLeaf j).1 ⟨rest, by simpa [List.append_assoc] using ht⟩
        have ha_eq := hall_eq a ha_mem
        subst ha_eq
        exact hpj ⟨rest, by simpa [List.append_assoc] using ht⟩
    · obtain ⟨qj, hqj⟩ := hpj
      have hci : c' i = T.leaf i := by simp [c', contract, hpi]
      have hcj : c' j = u ++ qj := by
        simp only [c', contract, ← hqj, List.prefix_append, ↓reduceIte]
        have hlen : (u ++ [a₀]).length = u.length + 1 := by simp
        rw [← hlen, List.drop_left]
      rw [hci, hcj] at hpref
      exfalso
      rcases List.prefix_or_prefix_of_prefix hpref (List.prefix_append u qj) with h | h
      · obtain ⟨t, ht⟩ := h
        cases t with
        | nil => exact absurd (by simpa using ht) (hleaf_ne_u i)
        | cons a rest =>
          have ha_mem : T.leaf i ++ [a] ∈ T.nodes :=
            T.prefix_closed hu ⟨rest, by simpa [List.append_assoc] using ht⟩
          exact (T.leaf_isLeaf i).2 a ha_mem
      · obtain ⟨t, ht⟩ := h
        cases t with
        | nil => exact absurd (by simpa using ht.symm) (hleaf_ne_u i)
        | cons a rest =>
          have ha_mem : u ++ [a] ∈ T.nodes :=
            T.prefix_closed (T.leaf_isLeaf i).1 ⟨rest, by simpa [List.append_assoc] using ht⟩
          have ha_eq := hall_eq a ha_mem
          subst ha_eq
          exact hpi ⟨rest, by simpa [List.append_assoc] using ht⟩
    · have hci : c' i = T.leaf i := by simp [c', contract, hpi]
      have hcj : c' j = T.leaf j := by simp [c', contract, hpj]
      rw [hci, hcj] at hpref
      exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hpref
  obtain ⟨i₀, hi₀⟩ := T.exists_leaf_prefix ha₀_mem
  have hlen_le : ∀ i : Fin n, (c' i).length ≤ (T.leaf i).length := by
    intro i
    by_cases hpi : u ++ [a₀] <+: T.leaf i
    · have hle := hpi.length_le
      simp only [c', contract, hpi, ↓reduceIte, List.length_append, List.length_drop,
        List.length_singleton] at hle ⊢
      omega
    · simp [c', contract, hpi]
  have hlen_lt : (c' i₀).length < (T.leaf i₀).length := by
    have hle := hi₀.length_le
    simp only [c', contract, hi₀, ↓reduceIte, List.length_append, List.length_drop,
      List.length_singleton] at hle ⊢
    omega
  have hexp_lt : expectedCodeLength P.toPMF (fun i ↦ (c' i).length) < T.expectedLength P := by
    rw [T.expectedLength_eq_expectedCodeLength, expectedCodeLength_def, expectedCodeLength_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hto : (P.toPMF i).toReal = P i := P.isProbDist.toReal_toPMF_apply i
      rw [hto]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen_le i)) (P.nonneg i)
    · have hto : (P.toPMF i₀).toReal = P i₀ := P.isProbDist.toReal_toPMF_apply i₀
      rw [hto]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlen_lt) (hP_pos i₀)
  have hle_min := minExpectedLength_le_expectedCodeLength P hc'_pf
  linarith [hopt.symm]

/-- Every internal node of an optimal tree at level strictly less than `T.maxLevel - 1` has
full branching `D`. -/
theorem IsOptimalTree.children_card_eq_D_of_lt_sub_one {D n : ℕ} {P : SortedProbDist n}
    (hP_pos : ∀ i : Fin n, 0 < P i) {T : CodeTree D n} (hopt : IsOptimalTree D P T)
    {u : List (Fin D)} (hu : u ∈ T.nodes) (hint : T.isInternal u)
    (hlt : u.length + 1 < T.maxLevel) :
    (T.children u).card = D := by
  classical
  have hleD : (T.children u).card ≤ D := T.card_children_le u
  by_contra hneD
  have hltD : (T.children u).card < D := lt_of_le_of_ne hleD hneD
  have hcard_filt : (Finset.univ.filter (fun a : Fin D ↦ u ++ [a] ∈ T.nodes)).card <
      (Finset.univ : Finset (Fin D)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hbij : T.children u =
        (Finset.univ.filter (fun a : Fin D ↦ u ++ [a] ∈ T.nodes)).image (fun a ↦ u ++ [a]) := by
      ext w
      simp only [T.mem_children_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hw, a, rfl⟩; exact ⟨a, hw, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦
      List.singleton_injective (List.append_cancel_left h))] at hltD
    exact hltD
  obtain ⟨a₀, _, ha₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_filt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₀_not
  have hnodes_ne : T.nodes.Nonempty := ⟨[], T.root_mem⟩
  obtain ⟨w_max, hw_max_mem, hw_max_len⟩ := Finset.exists_mem_eq_sup T.nodes hnodes_ne List.length
  have hmax_w : T.maxLevel = w_max.length := hw_max_len
  rw [hmax_w] at hlt
  have hw_max_leaf : T.isLeaf w_max :=
    T.isLeaf_of_length_eq_maxLevel hw_max_mem hw_max_len.symm
  obtain ⟨i₀, hi₀⟩ := (T.isLeaf_iff_mem_range).mp hw_max_leaf
  let c' : Fin n → List (Fin D) := Function.update T.leaf i₀ (u ++ [a₀])
  have hc'_pf : IsPrefixFreeCode c' := by
    rw [isPrefixFreeCode_iff_forall_prefix]
    intro i j hpref
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · subst hi
      simp only [c', Function.update_self, Function.update_of_ne hj] at hpref
      exfalso
      rcases hpref with ⟨t, ht⟩
      cases t with
      | nil =>
        simp only [List.append_nil] at ht
        exact ha₀_not (ht ▸ (T.leaf_isLeaf j).1)
      | cons b rest =>
        have hb_mem : u ++ [a₀] ∈ T.nodes :=
          T.prefix_closed (T.leaf_isLeaf j).1 ⟨b :: rest, by simpa [List.append_assoc] using ht⟩
        exact ha₀_not hb_mem
    · subst hj
      simp only [c', Function.update_self, Function.update_of_ne hi] at hpref
      exfalso
      have hlen_le := hpref.length_le
      simp only [List.length_append, List.length_singleton] at hlen_le
      by_cases heq_u : T.leaf i = u
      · obtain ⟨_, a, ha⟩ := hint
        rw [← heq_u] at ha
        exact (T.leaf_isLeaf i).2 a ha
      · by_cases heq_ua : T.leaf i = u ++ [a₀]
        · exact ha₀_not (heq_ua ▸ (T.leaf_isLeaf i).1)
        · have hpref_u : T.leaf i <+: u := by
            obtain ⟨r, hr⟩ := hpref
            cases r with
            | nil => exact absurd (by simpa using hr) heq_ua
            | cons b r' =>
              have hlen_r : (T.leaf i ++ b :: r').length = (u ++ [a₀]).length :=
                congrArg List.length hr
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen_r
              have htake : T.leaf i = (u ++ [a₀]).take (T.leaf i).length := by
                rw [← hr, List.take_left]
              rw [htake, List.take_append_of_le_length (by omega)]
              exact List.take_prefix _ _
          obtain ⟨s, hs⟩ := hpref_u
          cases s with
          | nil => exact heq_u (by simpa using hs)
          | cons b' rest' =>
            have hb'_mem : T.leaf i ++ [b'] ∈ T.nodes :=
              T.prefix_closed hu ⟨rest', by simpa [List.append_assoc] using hs⟩
            exact (T.leaf_isLeaf i).2 b' hb'_mem
    · simp only [c', Function.update_of_ne hi, Function.update_of_ne hj] at hpref
      exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hpref
  have hlen_le : ∀ i : Fin n, (c' i).length ≤ (T.leaf i).length := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [c', Function.update_self, List.length_append, List.length_singleton, hi₀]
      omega
    · simp [c', hi]
  have hlen_lt : (c' i₀).length < (T.leaf i₀).length := by
    simp only [c', Function.update_self, List.length_append, List.length_singleton, hi₀]
    omega
  have hexp_lt : expectedCodeLength P.toPMF (fun i ↦ (c' i).length) < T.expectedLength P := by
    rw [T.expectedLength_eq_expectedCodeLength, expectedCodeLength_def, expectedCodeLength_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hto : (P.toPMF i).toReal = P i := P.isProbDist.toReal_toPMF_apply i
      rw [hto]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen_le i)) (P.nonneg i)
    · have hto : (P.toPMF i₀).toReal = P i₀ := P.isProbDist.toReal_toPMF_apply i₀
      rw [hto]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlen_lt) (hP_pos i₀)
  have hle_min := minExpectedLength_le_expectedCodeLength P hc'_pf
  linarith [hopt.symm]

/-- Leaf-count identity for any `CodeTree D n` ($n \ge 1$):
$\sum_{v \text{ internal}} (\lvert T.\mathrm{children}(v) \rvert - 1) = n - 1$. -/
theorem CodeTree.sum_children_sub_one_eq {D n : ℕ} (hn : 1 ≤ n) (T : CodeTree D n) :
    ∑ v ∈ by classical exact T.nodes.filter (fun v ↦ T.isInternal v),
      ((T.children v).card - 1) = n - 1 := by
  classical
  let intNodes := T.nodes.filter (fun v ↦ T.isInternal v)
  let leafSet := Finset.univ.image T.leaf
  have hdisj_li : Disjoint leafSet intNodes := by
    rw [Finset.disjoint_left]
    intro w hwl hwi
    rw [Finset.mem_image] at hwl
    obtain ⟨i, _, rfl⟩ := hwl
    rw [Finset.mem_filter] at hwi
    rcases T.isLeaf_xor_isInternal (T.leaf_isLeaf i).1 with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hwi.2
    · exact hnot (T.leaf_isLeaf i)
  have hunion_li : leafSet ∪ intNodes = T.nodes := by
    ext w
    simp only [leafSet, intNodes, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨hw, _⟩)
      · exact (T.leaf_isLeaf i).1
      · exact hw
    · intro hw
      by_cases hi : T.isInternal w
      · exact Or.inr ⟨hw, hi⟩
      · obtain ⟨i, hi_eq⟩ := T.isLeaf_mem_range w hw fun a ha ↦ hi ⟨hw, a, ha⟩
        exact Or.inl ⟨i, hi_eq⟩
  have hcard_nodes : T.nodes.card = n + intNodes.card := by
    rw [← hunion_li, Finset.card_union_of_disjoint hdisj_li,
      Finset.card_image_of_injective _ T.leaf.injective, Finset.card_univ, Fintype.card_fin]
  have hunion_ch : intNodes.biUnion T.children = T.nodes.erase [] := by
    ext w
    simp only [intNodes, Finset.mem_biUnion, Finset.mem_filter, T.mem_children_iff,
      Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨v, ⟨_, _⟩, hw, a, rfl⟩
      exact ⟨by simp, hw⟩
    · rintro ⟨hw_ne, hw_mem⟩
      have hw_eq : w.dropLast ++ [w.getLast hw_ne] = w := List.dropLast_append_getLast hw_ne
      have hp_mem : w.dropLast ∈ T.nodes :=
        T.prefix_closed hw_mem ⟨[w.getLast hw_ne], hw_eq⟩
      exact ⟨w.dropLast, ⟨hp_mem, hp_mem, w.getLast hw_ne, by rwa [hw_eq]⟩,
        hw_mem, w.getLast hw_ne, hw_eq⟩
  have hdisj_ch : (intNodes : Set (List (Fin D))).PairwiseDisjoint T.children := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨_, a₁, ha₁⟩ := (T.mem_children_iff).mp hw₁
    obtain ⟨_, a₂, ha₂⟩ := (T.mem_children_iff).mp hw₂
    have h1 : w.dropLast = v₁ := by rw [← ha₁]; simp
    have h2 : w.dropLast = v₂ := by rw [← ha₂]; simp
    exact hne (h1.symm.trans h2)
  have hcard_erase : (T.nodes.erase []).card = ∑ v ∈ intNodes, (T.children v).card := by
    rw [← hunion_ch, Finset.card_biUnion hdisj_ch]
  have hcard_erase' : (T.nodes.erase []).card + 1 = T.nodes.card :=
    Finset.card_erase_add_one T.root_mem
  have hsum_add : ∑ v ∈ intNodes, ((T.children v).card - 1) + intNodes.card =
      ∑ v ∈ intNodes, (T.children v).card := by
    have hcard_int : intNodes.card = ∑ _v ∈ intNodes, 1 := by simp
    rw [hcard_int, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_filter] at hv
    obtain ⟨_, a, ha⟩ := hv.2
    have hpos : 1 ≤ (T.children v).card :=
      Finset.card_pos.mpr ⟨v ++ [a], (T.mem_children_iff).mpr ⟨ha, a, rfl⟩⟩
    exact Nat.sub_add_cancel hpos
  change ∑ v ∈ intNodes, ((T.children v).card - 1) = n - 1
  omega

end Papers.arxiv_1903_03755
