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

public import Papers.arxiv_1903_03755.BalancedCodeTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of a Huffman Tree with Any Optimal Length Sequence (Lemma 3)

This module formalizes Lemma 3 ( of `arXiv:1903.03755v1`): for
every positive sorted probability mass function $P \in \mathcal{P}_n$ ($D \ge 2$, $n \ge 2$) and
every optimal $D$-ary code tree $T$ (or optimal prefix-free code $c$), there exists a $D$-ary
Huffman tree $T'$ for $P$ having the exact same nondecreasing codeword length sequence.

## Main declarations

- `exists_huffmanTree_of_isOptimalTree`: Lemma 3 stated for an optimal `CodeTree D n`.
- `exists_huffmanTree_of_optimalCode`: Lemma 3 stated for an optimal prefix-free code
  `c : Fin n → List (Fin D)`.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Lemma 3: `exists_huffmanTree_of_isOptimalTree`,
  `exists_huffmanTree_of_optimalCode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Arithmetic, list-prefix, partition, and invariance helpers -/

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private lemma eq_of_div_eq_of_mod_eq {a b D : ℕ} (hd : a / D = b / D) (hm : a % D = b % D) :
    a = b := by
  have h1 := Nat.div_add_mod a D
  have h2 := Nat.div_add_mod b D
  rw [hd, hm] at h1
  exact h1.symm.trans h2

private lemma div_eq_of_le_of_le {a b c D : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hac : a / D = c / D) : b / D = a / D := by
  have h1 := Nat.div_le_div_right (c := D) hab
  have h2 := Nat.div_le_div_right (c := D) hbc
  omega

private lemma append_eq_of_prefix_of_len_eq {α : Type*} {u₁ u₂ t₁ t₂ : List α}
    (hp : u₁ ++ t₁ <+: u₂ ++ t₂) (hlen : u₁.length = u₂.length) : u₁ = u₂ ∧ t₁ <+: t₂ := by
  have htake := List.IsPrefix.take hp u₁.length
  rw [List.take_append_of_le_length le_rfl, List.take_length,
    hlen, List.take_append_of_le_length le_rfl, List.take_length] at htake
  have hu : u₁ = u₂ := List.IsPrefix.eq_of_length htake hlen
  subst hu; exact ⟨rfl, (List.prefix_append_right_inj u₁).mp hp⟩

private lemma prefix_of_prefix_append_of_le {α : Type*} {u v t : List α}
    (hp : u <+: v ++ t) (hlen : u.length ≤ v.length) : u <+: v := by
  have htake := List.IsPrefix.take hp v.length
  rwa [List.take_append_of_le_length le_rfl, List.take_length, List.take_of_length_le hlen] at htake

private lemma take_eq_and_drop_prefix_of_prefix {α : Type*} {u v : List α} {l : ℕ}
    (hp : u <+: v) (hl : l ≤ u.length) : u.take l = v.take l ∧ u.drop l <+: v.drop l := by
  have hv : l ≤ v.length := hl.trans hp.length_le
  have ht : u.take l = v.take l := by
    have h := List.IsPrefix.take hp l
    exact List.IsPrefix.eq_of_length h
      (by simp [List.length_take, Nat.min_eq_left hl, Nat.min_eq_left hv])
  have hd : u.take l ++ u.drop l <+: v.take l ++ v.drop l := by
    rwa [List.take_append_drop, List.take_append_drop]
  rw [ht, List.prefix_append_right_inj] at hd
  exact ⟨ht, hd⟩

private lemma not_leaf_prefix_of_internal {D n : ℕ} (T : CodeTree D n) (i : Fin n)
    {u : List (Fin D)} (hu_mem : u ∈ T.nodes) (hu_int : T.isInternal u)
    (hpref : T.leaf i <+: u) : False := by
  by_cases heq : T.leaf i = u
  · obtain ⟨_, a, ha⟩ := hu_int; rw [← heq] at ha; exact (T.leaf_isLeaf i).2 a ha
  · obtain ⟨_, a, ha⟩ := T.isInternal_of_strict_prefix hu_mem hpref heq
    exact (T.leaf_isLeaf i).2 a ha

private lemma card_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter (fun r : Fin N ↦ r.1 < m)).card = m := by
  have hbij : Finset.univ.filter (fun r : Fin N ↦ r.1 < m) =
      (Finset.range m).attach.image
        (fun x ↦ (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin N)) := by
    ext r; have hr := r.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun h ↦ ⟨r.1, h, Fin.ext rfl⟩, fun ⟨x, hx, h⟩ ↦ h ▸ hx⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
  simp

private lemma multiset_eq_tail_of_le_compl {n m : ℕ} (P : SortedProbDist n) (hm : m ≤ n)
    {S : Finset (Fin n)} (hS_card : S.card = m) (hS_le : ∀ i ∈ S, ∀ j ∉ S, P i ≤ P j) :
    S.val.map P = (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P := by
  classical
  let tailIdx := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
  have htail_card : tailIdx.card = m := by
    have hbij : tailIdx = (Finset.range m).attach.image
        (fun x ↦ (⟨n - m + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
      ext i; have hi := i.2
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨i.1 - (n - m), by omega, Fin.ext (by dsimp; omega)⟩,
        fun ⟨x, hx, h⟩ ↦ by rw [← h]; dsimp; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))]
    simp
  have hcard_d : (tailIdx \ S).card = (S \ tailIdx).card := by
    have h1 := Finset.card_sdiff_add_card_inter tailIdx S
    have h2 := Finset.card_sdiff_add_card_inter S tailIdx
    rw [Finset.inter_comm] at h1; omega
  let e : ↥(tailIdx \ S) ≃ ↥(S \ tailIdx) :=
    (Finset.equivFinOfCardEq hcard_d).trans (Finset.equivFin (S \ tailIdx)).symm
  have hle1 : ∑ x : ↥(tailIdx \ S), P x.1 ≤ ∑ x : ↥(tailIdx \ S), P (e x).1 :=
    Finset.sum_le_sum fun x _ ↦ by
      have hx := (Finset.mem_sdiff.mp x.2).1; have hex := (Finset.mem_sdiff.mp (e x).2).2
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx hex
      exact P.antitone (Fin.le_def.mpr (by omega))
  have hle2 : ∑ x : ↥(tailIdx \ S), P (e x).1 ≤ ∑ x : ↥(tailIdx \ S), P x.1 :=
    Finset.sum_le_sum fun x _ ↦
      hS_le (e x).1 (Finset.mem_sdiff.mp (e x).2).1 x.1 (Finset.mem_sdiff.mp x.2).2
  have h1 : ∑ x : ↥(tailIdx \ S), P (e x).1 = ∑ j ∈ S \ tailIdx, P j := by
    rw [Equiv.sum_comp e (fun y : ↥(S \ tailIdx) ↦ P y.1), Finset.sum_coe_sort]
  have h2 : ∑ x : ↥(tailIdx \ S), P x.1 = ∑ j ∈ tailIdx \ S, P j := Finset.sum_coe_sort _ P
  have hs1 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := tailIdx) (s₂ := S))
  have hs2 := Finset.sum_sdiff (f := P) (Finset.inter_subset_left (s₁ := S) (s₂ := tailIdx))
  rw [Finset.sdiff_inter_self_left] at hs1 hs2; rw [Finset.inter_comm] at hs1
  exact multiset_eq_tail_of_sum_eq P hm hS_card (by linarith)

private lemma level_nodes_card_eq_sum_children {D n : ℕ} (T : CodeTree D n) {l : ℕ}
    (hl : 1 ≤ l) :
    (by classical exact (T.nodes.filter (fun v ↦ v.length = l)).card) =
      ∑ u ∈ (by classical exact T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = l)),
        (T.children u).card := by
  classical
  let V := T.nodes.filter (fun v ↦ v.length = l)
  let U := T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = l)
  have hpart : V = U.biUnion T.children := by
    ext w; simp only [V, U, Finset.mem_filter, Finset.mem_biUnion, T.mem_children_iff]
    refine ⟨fun ⟨hw_mem, hw_len⟩ ↦ ?_, fun ⟨u, ⟨_, _, hu_len⟩, hm, a, ha⟩ ↦
      ⟨hm, by rw [← ha]; simp [hu_len]⟩⟩
    have hw_ne : w ≠ [] := fun h ↦ by simp [h] at hw_len; omega
    have hw_eq : w.dropLast ++ [w.getLast hw_ne] = w := List.dropLast_append_getLast hw_ne
    have hu_len : w.dropLast.length + 1 = l := by
      have := congrArg List.length hw_eq
      simp only [List.length_append, List.length_singleton] at this
      omega
    exact ⟨w.dropLast, ⟨T.prefix_closed hw_mem ⟨[w.getLast hw_ne], hw_eq⟩,
      ⟨T.prefix_closed hw_mem ⟨[w.getLast hw_ne], hw_eq⟩, w.getLast hw_ne, by rwa [hw_eq]⟩,
      hu_len⟩, hw_mem, w.getLast hw_ne, hw_eq⟩
  have hdisj : (U : Set (List (Fin D))).PairwiseDisjoint T.children := by
    intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
    obtain ⟨_, _, ha₁⟩ := (T.mem_children_iff).mp hw₁
    obtain ⟨_, _, ha₂⟩ := (T.mem_children_iff).mp hw₂
    exact hne (by simpa [← ha₁, ← ha₂] using congrArg List.dropLast (ha₁.trans ha₂.symm))
  change V.card = ∑ u ∈ U, (T.children u).card
  rw [hpart, Finset.card_biUnion hdisj]

private lemma one_le_maxLevel {D n : ℕ} (hn : 2 ≤ n) (T : CodeTree D n) : 1 ≤ T.maxLevel := by
  by_contra h0
  have hl0 := T.length_le_maxLevel (T.leaf_isLeaf ⟨0, by omega⟩).1
  have hl1 := T.length_le_maxLevel (T.leaf_isLeaf ⟨1, by omega⟩).1
  have heq : T.leaf ⟨0, by omega⟩ = T.leaf ⟨1, by omega⟩ :=
    (List.length_eq_zero_iff.mp (by omega)).trans (List.length_eq_zero_iff.mp (by omega)).symm
  have hv := congrArg Fin.val (T.leaf.injective heq); dsimp at hv; omega

private lemma lengthSeq_eq_of_length_eq {D n : ℕ} {T₁ T₂ : CodeTree D n}
    (hlen : ∀ i : Fin n, (T₁.leaf i).length = (T₂.leaf i).length) :
    T₁.lengthSeq = T₂.lengthSeq :=
  congrArg (fun f : Fin n → ℕ ↦ f ∘ Tuple.sort f) (funext hlen)

private lemma isOptimalTree_of_length_eq {D n : ℕ} {P : SortedProbDist n}
    {T₁ T₂ : CodeTree D n} (hopt : IsOptimalTree D P T₁)
    (hlen : ∀ i : Fin n, (T₁.leaf i).length = (T₂.leaf i).length) :
    IsOptimalTree D P T₂ := by
  refine le_antisymm ?_ (minExpectedLength_le_expectedLength T₂ P)
  rw [← hopt, T₂.expectedLength_def, T₁.expectedLength_def]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hlen i])

private lemma maxLevel_eq_of_length_eq {D n : ℕ} {T₁ T₂ : CodeTree D n}
    (hlen : ∀ i : Fin n, (T₁.leaf i).length = (T₂.leaf i).length) :
    T₁.maxLevel = T₂.maxLevel := by
  refine le_antisymm (Finset.sup_le fun v hv ↦ ?_) (Finset.sup_le fun v hv ↦ ?_)
  · obtain ⟨i, hi⟩ := T₁.exists_leaf_prefix hv
    exact hi.length_le.trans ((hlen i).le.trans (T₂.length_le_maxLevel (T₂.leaf_isLeaf i).1))
  · obtain ⟨i, hi⟩ := T₂.exists_leaf_prefix hv
    exact hi.length_le.trans ((hlen i).symm.le.trans (T₁.length_le_maxLevel (T₁.leaf_isLeaf i).1))

/-! ### Bottom-level leaf count identity and base step at `T.maxLevel` -/

private lemma optimal_maxLevel_leaf_card {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hopt : IsOptimalTree D P T) :
    1 ≤ (by classical exact
      (T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = T.maxLevel)).card) ∧
    (by classical exact (T.nodes.filter (fun v ↦ v.length = T.maxLevel)).card) =
      huffmanFirstMergeSize D n +
        ((by classical exact
          (T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = T.maxLevel)).card) - 1) * D := by
  classical
  obtain ⟨L, hL_eq⟩ : ∃ L, L = T.maxLevel := ⟨_, rfl⟩
  have hL_pos : 1 ≤ L := hL_eq ▸ one_le_maxLevel hn T
  let V_L := T.nodes.filter (fun v ↦ v.length = L)
  let U := T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = L)
  have hVL_card : V_L.card = ∑ u ∈ U, (T.children u).card :=
    level_nodes_card_eq_sum_children T hL_pos
  obtain ⟨w_max, hw_max_mem, hw_max_len⟩ :=
    Finset.exists_mem_eq_sup T.nodes ⟨[], T.root_mem⟩ List.length
  have hVL_pos : 1 ≤ V_L.card :=
    Finset.card_pos.mpr
      ⟨w_max, Finset.mem_filter.mpr ⟨hw_max_mem, hw_max_len.symm.trans hL_eq.symm⟩⟩
  have hU_pos : 1 ≤ U.card := by
    by_contra h0; have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hVL_card, hU0, Finset.sum_empty] at hVL_pos; omega
  have hVL_le_DU : V_L.card ≤ D * U.card := by
    rw [hVL_card]
    exact (Finset.sum_le_sum fun u _ ↦ T.card_children_le u).trans_eq (by simp [Nat.mul_comm])
  have hVL_ge_2U : 2 * U.card ≤ V_L.card := by
    rw [hVL_card]; calc 2 * U.card = ∑ _u ∈ U, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ U, (T.children u).card := Finset.sum_le_sum fun u hu ↦ by
        obtain ⟨hm, hi, _⟩ := Finset.mem_filter.mp hu
        exact hopt.two_le_children_card hP_pos hm hi
  have hVL_ge_lower : D * (U.card - 1) + 2 ≤ V_L.card := by
    by_contra hlt; push Not at hlt
    have hU_ge2 : 2 ≤ U.card := by
      by_contra hU1
      have hU_eq : U.card = 1 := by omega
      rw [hU_eq] at hlt hVL_ge_2U
      omega
    let L_idx := Finset.univ.filter (fun i : Fin n ↦ (T.leaf i).length = L)
    have hVL_eq_img : V_L = L_idx.image T.leaf := by
      ext w; simp only [V_L, L_idx, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hm, hl⟩ ↦ ?_, fun ⟨i, hl, h⟩ ↦ h ▸ ⟨(T.leaf_isLeaf i).1, hl⟩⟩
      obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp
        (T.isLeaf_of_length_eq_maxLevel hm (hl.trans hL_eq))
      exact ⟨i, hl, rfl⟩
    have hN_eq : L_idx.card = V_L.card := by
      rw [hVL_eq_img, Finset.card_image_of_injective _ T.leaf.injective]
    obtain ⟨N, hN_eq'⟩ : ∃ N, N = L_idx.card := ⟨_, rfl⟩
    obtain ⟨k, hk_eq⟩ : ∃ k, k = U.card := ⟨_, rfl⟩
    have hN_le_kD : N ≤ k * D := by rw [hN_eq', hN_eq, hk_eq, Nat.mul_comm]; exact hVL_le_DU
    let e_idx : Fin N ≃ ↥L_idx := (hN_eq' ▸ L_idx.equivFin).symm
    let e_U : Fin k ≃ ↥U := (hk_eq ▸ U.equivFin).symm
    let parentIdx : Fin N → Fin k := fun t ↦
      if ht : t.1 < N - 1 then ⟨t.1 / D, div_lt_of_lt_mul_right (by omega)⟩
      else ⟨k - 1, by omega⟩
    let suffixWord : Fin N → List (Fin D) := fun t ↦
      if ht : t.1 < N - 1 then [⟨t.1 % D, Nat.mod_lt _ (by omega)⟩] else []
    let c' : Fin n → List (Fin D) := fun i ↦
      if hi : i ∈ L_idx then
        let t := e_idx.symm ⟨i, hi⟩; (e_U (parentIdx t)).1 ++ suffixWord t
      else T.leaf i
    have hc'_pf : IsPrefixFreeCode c' := by
      rw [isPrefixFreeCode_iff_forall_prefix]; intro i j hpref; dsimp only [c'] at hpref
      by_cases hi : i ∈ L_idx <;> by_cases hj : j ∈ L_idx
      · simp only [hi, hj, ↓reduceDIte] at hpref
        let ti := e_idx.symm ⟨i, hi⟩; let tj := e_idx.symm ⟨j, hj⟩
        change (e_U (parentIdx ti)).1 ++ suffixWord ti <+:
          (e_U (parentIdx tj)).1 ++ suffixWord tj at hpref
        have hu1 := (Finset.mem_filter.mp (e_U (parentIdx ti)).2).2.2
        have hu2 := (Finset.mem_filter.mp (e_U (parentIdx tj)).2).2.2
        obtain ⟨hu_eq, hsuf_pref⟩ := append_eq_of_prefix_of_len_eq hpref (by omega)
        have hp_eq : parentIdx ti = parentIdx tj := e_U.injective (Subtype.ext hu_eq)
        change (if ht : ti.1 < N - 1 then _ else _) =
          (if ht : tj.1 < N - 1 then _ else _) at hp_eq
        change (if ht : ti.1 < N - 1 then _ else _) <+:
          (if ht : tj.1 < N - 1 then _ else _) at hsuf_pref
        have hti_eq : ti = tj := by
          by_cases hti : ti.1 < N - 1 <;> by_cases htj : tj.1 < N - 1
          · simp only [hti, htj, ↓reduceDIte] at hp_eq hsuf_pref
            exact Fin.ext (eq_of_div_eq_of_mod_eq (congrArg Fin.val hp_eq)
              (congrArg Fin.val (List.singleton_injective
                (List.IsPrefix.eq_of_length hsuf_pref (by simp)))))
          · simp only [hti, htj, ↓reduceDIte] at hsuf_pref
            have := hsuf_pref.length_le; simp at this
          · simp only [hti, htj, ↓reduceDIte] at hp_eq
            have hval := congrArg Fin.val hp_eq; simp only at hval
            have hcomm : D * (U.card - 1) = (k - 1) * D := by rw [← hk_eq, Nat.mul_comm]
            have : tj.1 / D < k - 1 := div_lt_of_lt_mul_right (by omega)
            omega
          · exact Fin.ext (by omega)
        exact congrArg Subtype.val (e_idx.symm.injective hti_eq)
      · exfalso; simp only [hi, hj, ↓reduceDIte] at hpref
        have hj_lt : (T.leaf j).length < L := by
          have := T.length_le_maxLevel (T.leaf_isLeaf j).1
          simp only [L_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
        let ti := e_idx.symm ⟨i, hi⟩
        change (e_U (parentIdx ti)).1 ++ suffixWord ti <+: T.leaf j at hpref
        have hu_mem := (e_U (parentIdx ti)).2
        have hu_len := (Finset.mem_filter.mp hu_mem).2.2; have hlen_le := hpref.length_le
        have hsuf_nil : suffixWord ti = [] := by
          dsimp only [suffixWord]; split_ifs with hti
          · exfalso; dsimp only [suffixWord] at hlen_le
            simp only [hti, ↓reduceDIte, List.length_append, List.length_singleton] at hlen_le
            omega
          · rfl
        rw [hsuf_nil, List.append_nil] at hpref
        obtain ⟨hu_nodes, hu_int, _⟩ := Finset.mem_filter.mp hu_mem
        have hlen_eq : (e_U (parentIdx ti)).1.length = (T.leaf j).length :=
          le_antisymm hpref.length_le (by omega)
        have heq_leaf := List.IsPrefix.eq_of_length hpref hlen_eq
        exact not_leaf_prefix_of_internal T j hu_nodes hu_int (heq_leaf ▸ List.prefix_rfl)
      · exfalso; simp only [hi, hj, ↓reduceDIte] at hpref
        have hi_lt : (T.leaf i).length < L := by
          have := T.length_le_maxLevel (T.leaf_isLeaf i).1
          simp only [L_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        let tj := e_idx.symm ⟨j, hj⟩; have hu_mem := (e_U (parentIdx tj)).2
        have hu_len := (Finset.mem_filter.mp hu_mem).2.2
        obtain ⟨hu_nodes, hu_int, _⟩ := Finset.mem_filter.mp hu_mem
        exact not_leaf_prefix_of_internal T i hu_nodes hu_int
          (prefix_of_prefix_append_of_le hpref (by omega))
      · simp only [hi, hj, ↓reduceDIte] at hpref
        exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hpref
    have hlen_le : ∀ i : Fin n, (c' i).length ≤ (T.leaf i).length := by
      intro i; dsimp only [c']; split_ifs with hi
      · have hi_len := (Finset.mem_filter.mp hi).2
        have hu_len :=
          (Finset.mem_filter.mp (e_U (parentIdx (e_idx.symm ⟨i, hi⟩))).2).2.2
        have hsuf_le : (suffixWord (e_idx.symm ⟨i, hi⟩)).length ≤ 1 := by
          dsimp only [suffixWord]; split_ifs <;> simp
        simp only [List.length_append]; omega
      · exact le_rfl
    let i₀ : Fin n := (e_idx ⟨N - 1, by omega⟩).1
    have hi₀_mem : i₀ ∈ L_idx := (e_idx ⟨N - 1, by omega⟩).2
    have hlen_lt : (c' i₀).length < (T.leaf i₀).length := by
      have hi₀_len : (T.leaf i₀).length = L := (Finset.mem_filter.mp hi₀_mem).2
      have hsymm : e_idx.symm ⟨i₀, hi₀_mem⟩ = ⟨N - 1, by omega⟩ := e_idx.symm_apply_apply _
      dsimp only [c']; simp only [hi₀_mem, ↓reduceDIte]
      have hu_len := (Finset.mem_filter.mp (e_U ⟨k - 1, by omega⟩).2).2.2
      have hp_eq : parentIdx (e_idx.symm ⟨i₀, hi₀_mem⟩) = ⟨k - 1, by omega⟩ := by
        dsimp only [parentIdx]; rw [hsymm]; simp
      have hsuf_nil : suffixWord (e_idx.symm ⟨i₀, hi₀_mem⟩) = [] := by
        dsimp only [suffixWord]; rw [hsymm]; simp
      rw [hp_eq, hsuf_nil, List.append_nil]; omega
    have hexp_lt : expectedCodeLength P.toPMF (fun i ↦ (c' i).length) < T.expectedLength P := by
      rw [T.expectedLength_eq_expectedCodeLength, expectedCodeLength_def, expectedCodeLength_def]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have hto : (P.toPMF i).toReal = P i := P.isProbDist.toReal_toPMF_apply i; rw [hto]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen_le i)) (P.nonneg i)
      · have hto : (P.toPMF i₀).toReal = P i₀ := P.isProbDist.toReal_toPMF_apply i₀; rw [hto]
        exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlen_lt) (hP_pos i₀)
    linarith [minExpectedLength_le_expectedCodeLength P hc'_pf, hopt.symm]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, V_L.card = D * (U.card - 1) + c₀ :=
    ⟨V_L.card - D * (U.card - 1), by omega⟩
  have hc₀_ge2 : 2 ≤ c₀ := by omega
  have hc₀_leD : c₀ ≤ D := by
    have hmul : D * (U.card - 1) + D = D * U.card := by
      cases hU : U.card with | zero => omega | succ k => simp [Nat.mul_succ]
    omega
  let intAll := T.nodes.filter (fun v ↦ T.isInternal v)
  let U_above := T.nodes.filter (fun v ↦ T.isInternal v ∧ v.length + 1 < L)
  have hint_union : U ∪ U_above = intAll := by
    ext v; simp only [U, U_above, intAll, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with ⟨hv, hi, _⟩ | ⟨hv, hi, _⟩ <;> exact ⟨hv, hi⟩, ?_⟩
    rintro ⟨hv, hi⟩; rcases id hi with ⟨_, a, ha⟩
    have hle := T.length_le_maxLevel ha
    simp only [List.length_append, List.length_singleton] at hle
    rcases lt_or_eq_of_le (hle.trans hL_eq.symm.le) with hlt | heq
    · exact Or.inr ⟨hv, hi, hlt⟩
    · exact Or.inl ⟨hv, hi, heq⟩
  have hint_disj : Disjoint U U_above := by
    rw [Finset.disjoint_left]; intro v hvU hvA
    have := (Finset.mem_filter.mp hvU).2.2; have := (Finset.mem_filter.mp hvA).2.2; omega
  have hsum_all := T.sum_children_sub_one_eq (by omega : 1 ≤ n)
  change ∑ v ∈ intAll, ((T.children v).card - 1) = n - 1 at hsum_all
  rw [← hint_union, Finset.sum_union hint_disj] at hsum_all
  have hsum_above : ∑ v ∈ U_above, ((T.children v).card - 1) = U_above.card * (D - 1) := by
    calc ∑ v ∈ U_above, ((T.children v).card - 1) = ∑ _v ∈ U_above, (D - 1) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          obtain ⟨hm, hi, hlt⟩ := Finset.mem_filter.mp hv
          rw [hopt.children_card_eq_D_of_lt_sub_one hP_pos hm hi (hlt.trans_eq hL_eq)]
      _ = U_above.card * (D - 1) := by simp
  have hsum_U : ∑ u ∈ U, ((T.children u).card - 1) + U.card = V_L.card := by
    have h1 : U.card = ∑ _u ∈ U, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib, hVL_card]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hm, hi, _⟩ := Finset.mem_filter.mp hu
    have h2 := hopt.two_le_children_card hP_pos hm hi; omega
  have hD_sub : D * (U.card - 1) = (D - 1) * (U.card - 1) + (U.card - 1) := by
    have : D = (D - 1) + 1 := by omega
    calc D * (U.card - 1) = ((D - 1) + 1) * (U.card - 1) := by rw [← this]
      _ = (D - 1) * (U.card - 1) + (U.card - 1) := by ring
  have hmul_comm : U_above.card * (D - 1) = (D - 1) * U_above.card := Nat.mul_comm _ _
  have hdistrib : (D - 1) * (U.card - 1 + U_above.card) =
      (D - 1) * (U.card - 1) + (D - 1) * U_above.card := Nat.mul_add _ _ _
  have hdvd_nat : n - c₀ = (D - 1) * (U.card - 1 + U_above.card) := by omega
  have hdvd_int : ((D - 1 : ℤ)) ∣ ((n : ℤ) - (c₀ : ℤ)) := by
    refine ⟨((U.card - 1 + U_above.card : ℕ) : ℤ), ?_⟩
    zify [show c₀ ≤ n by omega, show 1 ≤ D by omega] at hdvd_nat; exact hdvd_nat
  have hc₀_eq : c₀ = huffmanFirstMergeSize D n :=
    eq_huffmanFirstMergeSize hD hn hc₀_ge2 hc₀_leD hdvd_int
  refine ⟨by simpa [U, hL_eq] using hU_pos, ?_⟩
  simpa [V_L, U, hL_eq] using
    (by rw [hc₀, hc₀_eq]; ring : V_L.card = huffmanFirstMergeSize D n + (U.card - 1) * D)

private def HasSiblingPropertyAt {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) (l : ℕ) :
    Prop :=
  ∃ L : List (List (Fin D)), L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ T.nodes ∧ v.length = l) ∧
    L.Pairwise (fun u v ↦ T.nodeProb P u ≤ T.nodeProb P v) ∧
    (∀ i j k : Fin L.length, i ≤ j → j ≤ k →
      (L.get i).dropLast = (L.get k).dropLast → (L.get j).dropLast = (L.get i).dropLast)

private lemma exists_optimal_maxLevel_properties {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hopt : IsOptimalTree D P T) :
    ∃ T' : CodeTree D n, IsOptimalTree D P T' ∧ T'.lengthSeq = T.lengthSeq ∧
      HasMaxLevelSiblingProperty T' P ∧
      ∀ d : ℕ, T'.maxLevel ≤ d → HasSiblingPropertyAt T' P d := by
  classical
  obtain ⟨L, hL_eq⟩ : ∃ L, L = T.maxLevel := ⟨_, rfl⟩
  have hL_pos : 1 ≤ L := hL_eq ▸ one_le_maxLevel hn T
  obtain ⟨m, hm_eq⟩ : ∃ m, m = huffmanFirstMergeSize D n := ⟨_, rfl⟩
  have hm_ge2 : 2 ≤ m := hm_eq ▸ two_le_huffmanFirstMergeSize D n
  have hm_leD : m ≤ D := hm_eq ▸ huffmanFirstMergeSize_le hD n
  let V_L := T.nodes.filter (fun v ↦ v.length = L)
  let U := T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = L)
  obtain ⟨hU_pos, hVL_card⟩ := optimal_maxLevel_leaf_card hD hn hP_pos hopt
  obtain ⟨N, hN_eq⟩ : ∃ N, N = V_L.card := ⟨_, rfl⟩
  obtain ⟨k, hk_eq⟩ : ∃ k, k = U.card := ⟨_, rfl⟩
  have hNk : N = m + (k - 1) * D := by simpa [V_L, U, hL_eq, hN_eq, hk_eq, hm_eq] using hVL_card
  have hk_pos : 1 ≤ k := by simpa [U, hL_eq, hk_eq] using hU_pos
  let e_V : Fin N ≃ ↥V_L := (hN_eq ▸ V_L.equivFin).symm
  let e_U : Fin k ≃ ↥U := (hk_eq ▸ U.equivFin).symm
  let σ_sort : Equiv.Perm (Fin N) := Tuple.sort (fun r : Fin N ↦ T.nodeProb P (e_V r).1)
  let sortedNode : Fin N ≃ ↥V_L := σ_sort.trans e_V
  have hsorted_mono : Monotone (fun r : Fin N ↦ T.nodeProb P (sortedNode r).1) :=
    Tuple.monotone_sort (fun r : Fin N ↦ T.nodeProb P (e_V r).1)
  let leafOfNode : ↥V_L → Fin n := fun v ↦
    Classical.choose ((T.isLeaf_iff_mem_range).mp (T.isLeaf_of_length_eq_maxLevel
      (Finset.mem_filter.mp v.2).1 ((Finset.mem_filter.mp v.2).2.trans hL_eq)))
  have hleafOfNode_spec : ∀ v : ↥V_L, T.leaf (leafOfNode v) = v.1 := fun v ↦
    Classical.choose_spec ((T.isLeaf_iff_mem_range).mp (T.isLeaf_of_length_eq_maxLevel
      (Finset.mem_filter.mp v.2).1 ((Finset.mem_filter.mp v.2).2.trans hL_eq)))
  have hleafOfNode_inj : Function.Injective leafOfNode := fun _ _ h ↦
    Subtype.ext (by rw [← hleafOfNode_spec _, ← hleafOfNode_spec _, h])
  let assignWord : Fin N → List (Fin D) := fun r ↦
    if hr : r.1 < m then (e_U ⟨0, hk_pos⟩).1 ++ [⟨r.1, by omega⟩]
    else (e_U ⟨(r.1 - m) / D + 1, by
      have : (r.1 - m) / D < k - 1 := div_lt_of_lt_mul_right (by omega); omega⟩).1 ++
      [⟨(r.1 - m) % D, Nat.mod_lt _ (by omega)⟩]
  have hassign_len : ∀ r : Fin N, (assignWord r).length = L := by
    intro r; dsimp only [assignWord]; split_ifs with hr
    · have := (Finset.mem_filter.mp (e_U ⟨0, hk_pos⟩).2).2.2; simp [this]
    · have hq : (r.1 - m) / D + 1 < k := by
        have : (r.1 - m) / D < k - 1 := div_lt_of_lt_mul_right (by omega); omega
      have := (Finset.mem_filter.mp (e_U ⟨(r.1 - m) / D + 1, hq⟩).2).2.2; simp [this]
  have hassign_drop : ∀ r : Fin N, (assignWord r).dropLast =
      if hr : r.1 < m then (e_U ⟨0, hk_pos⟩).1
      else (e_U ⟨(r.1 - m) / D + 1, by
        have : (r.1 - m) / D < k - 1 := div_lt_of_lt_mul_right (by omega); omega⟩).1 := by
    intro r; dsimp only [assignWord]; split_ifs <;> simp
  have hassign_inj : Function.Injective assignWord := by
    intro r₁ r₂ heq
    have hdrop := congrArg List.dropLast heq; rw [hassign_drop r₁, hassign_drop r₂] at hdrop
    by_cases hr₁ : r₁.1 < m <;> by_cases hr₂ : r₂.1 < m
    · dsimp only [assignWord] at heq; simp only [hr₁, hr₂, ↓reduceDIte, List.append_cancel_left_eq,
        List.cons.injEq, and_true] at heq
      have hv := congrArg Fin.val heq; simp only at hv; exact Fin.ext hv
    · exfalso; simp only [hr₁, hr₂, ↓reduceDIte] at hdrop
      have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop))
      exact Nat.zero_ne_add_one _ hval
    · exfalso; simp only [hr₁, hr₂, ↓reduceDIte] at hdrop
      have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop))
      exact Nat.succ_ne_zero _ hval
    · simp only [hr₁, hr₂, ↓reduceDIte] at hdrop
      have hdiv : (r₁.1 - m) / D = (r₂.1 - m) / D := by
        have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop))
        simp only at hval; omega
      dsimp only [assignWord] at heq; simp only [hr₁, hr₂, ↓reduceDIte] at heq
      rw [hdrop, List.append_cancel_left_eq] at heq
      have hsub := eq_of_div_eq_of_mod_eq hdiv (congrArg Fin.val (List.singleton_injective heq))
      exact Fin.ext (by omega)
  let c' : Fin n → List (Fin D) := fun i ↦
    if hL : (T.leaf i).length = L then
      assignWord (sortedNode.symm ⟨T.leaf i, Finset.mem_filter.mpr ⟨(T.leaf_isLeaf i).1, hL⟩⟩)
    else T.leaf i
  have hc'_len : ∀ i : Fin n, (c' i).length = (T.leaf i).length := by
    intro i; by_cases hL : (T.leaf i).length = L <;> simp [c', hL, hassign_len]
  have hc'_pf : IsPrefixFreeCode c' := by
    rw [isPrefixFreeCode_iff_forall_prefix]; intro i j hpref; dsimp only [c'] at hpref
    by_cases hi : (T.leaf i).length = L <;> by_cases hj : (T.leaf j).length = L
    · simp only [hi, hj, ↓reduceDIte] at hpref
      have heq := List.IsPrefix.eq_of_length hpref ((hassign_len _).trans (hassign_len _).symm)
      exact T.leaf.injective (congrArg Subtype.val (sortedNode.symm.injective (hassign_inj heq)))
    · exfalso; have hlen_le := hpref.length_le
      simp only [hi, hj, ↓reduceDIte, hassign_len] at hlen_le
      have := T.length_le_maxLevel (T.leaf_isLeaf j).1; omega
    · exfalso; simp only [hi, hj, ↓reduceDIte] at hpref
      have hi_lt : (T.leaf i).length < L := by
        have := T.length_le_maxLevel (T.leaf_isLeaf i).1; omega
      let rj := sortedNode.symm ⟨T.leaf j, Finset.mem_filter.mpr ⟨(T.leaf_isLeaf j).1, hj⟩⟩
      have hu_mem : (assignWord rj).dropLast ∈ U := by
        rw [hassign_drop]; split_ifs <;> exact (e_U _).2
      have hu_len := (Finset.mem_filter.mp hu_mem).2.2
      have hne : assignWord rj ≠ [] := fun h ↦ by
        have := hassign_len rj; simp [h] at this; omega
      have hpref' : T.leaf i <+: (assignWord rj).dropLast ++ [assignWord rj |>.getLast hne] := by
        rwa [List.dropLast_append_getLast hne]
      obtain ⟨hu_nodes, hu_int, _⟩ := Finset.mem_filter.mp hu_mem
      exact not_leaf_prefix_of_internal T i hu_nodes hu_int
        (prefix_of_prefix_append_of_le hpref' (by omega))
    · simp only [hi, hj, ↓reduceDIte] at hpref
      exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hpref
  let T' := CodeTree.ofPrefixFreeCode (by omega : 1 ≤ n) c' hc'_pf
  have hT'_len : ∀ i : Fin n, (T.leaf i).length = (T'.leaf i).length := fun i ↦ (hc'_len i).symm
  have hopt' : IsOptimalTree D P T' := isOptimalTree_of_length_eq hopt hT'_len
  have hlenSeq' : T'.lengthSeq = T.lengthSeq := (lengthSeq_eq_of_length_eq hT'_len).symm
  have hmax' : T'.maxLevel = L := (maxLevel_eq_of_length_eq hT'_len).symm.trans hL_eq.symm
  have hsorted_leaf_len : ∀ r : Fin N, (T.leaf (leafOfNode (sortedNode r))).length = L := fun r ↦ by
    rw [hleafOfNode_spec]; exact (Finset.mem_filter.mp (sortedNode r).2).2
  have hc'_sorted : ∀ r : Fin N, c' (leafOfNode (sortedNode r)) = assignWord r := by
    intro r; dsimp only [c']; split_ifs with hL
    · congr 1
      have hsub : (⟨T.leaf (leafOfNode (sortedNode r)),
          Finset.mem_filter.mpr ⟨(T.leaf_isLeaf _).1, hL⟩⟩ : ↥V_L) = sortedNode r :=
        Subtype.ext (hleafOfNode_spec (sortedNode r))
      rw [hsub, sortedNode.symm_apply_apply]
    · exact absurd (hsorted_leaf_len r) hL
  have hch_u0 : T'.children (e_U ⟨0, hk_pos⟩).1 =
      (Finset.univ.filter (fun r : Fin N ↦ r.1 < m)).image
        (fun r ↦ c' (leafOfNode (sortedNode r))) := by
    ext w; rw [T'.mem_children_iff, Finset.mem_image]; constructor
    · rintro ⟨hw_mem, a, rfl⟩
      rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf] at hw_mem
      obtain ⟨i, hi_pref⟩ := hw_mem
      have hu0_len := (Finset.mem_filter.mp (e_U ⟨0, hk_pos⟩).2).2.2
      have hci_len : (c' i).length = L := by
        have h1 := hi_pref.length_le; have := T.length_le_maxLevel (T.leaf_isLeaf i).1
        rw [hc'_len i] at h1 ⊢; simp only [List.length_append, List.length_singleton] at h1; omega
      have hw_eq : (e_U ⟨0, hk_pos⟩).1 ++ [a] = c' i :=
        List.IsPrefix.eq_of_length hi_pref (by simp [hu0_len, hci_len])
      have hi_L : (T.leaf i).length = L := by rwa [← hc'_len i]
      let r : Fin N := sortedNode.symm ⟨T.leaf i, Finset.mem_filter.mpr ⟨(T.leaf_isLeaf i).1, hi_L⟩⟩
      have hi_eq_leaf : leafOfNode (sortedNode r) = i := T.leaf.injective
        ((hleafOfNode_spec _).trans (congrArg Subtype.val (sortedNode.apply_symm_apply _)))
      rw [← hi_eq_leaf, hc'_sorted r] at hw_eq
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, (hc'_sorted r).trans hw_eq.symm⟩
      have hdrop := congrArg List.dropLast hw_eq; rw [hassign_drop r] at hdrop
      by_contra hge; simp only [List.dropLast_concat, hge, ↓reduceDIte] at hdrop
      have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop))
      exact Nat.zero_ne_add_one _ hval
    · rintro ⟨r, hr, rfl⟩; have hr_lt : r.1 < m := (Finset.mem_filter.mp hr).2
      rw [hc'_sorted r]; dsimp only [assignWord]; simp only [hr_lt, ↓reduceDIte]
      refine ⟨?_, ⟨r.1, by omega⟩, rfl⟩
      rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf]
      refine ⟨leafOfNode (sortedNode r), ?_⟩
      rw [hc'_sorted r]; dsimp only [assignWord]; simp only [hr_lt, ↓reduceDIte]
      exact List.prefix_rfl
  have hu0_card : (T'.children (e_U ⟨0, hk_pos⟩).1).card = m := by
    rw [hch_u0, Finset.card_image_of_injective _ (fun _ _ h ↦
      sortedNode.injective (hleafOfNode_inj (hc'_pf.1 h))), card_filter_lt (by omega)]
  have hu0_int : T'.isInternal (e_U ⟨0, hk_pos⟩).1 := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T'.children (e_U ⟨0, hk_pos⟩).1).card)
    obtain ⟨hw_mem, a, rfl⟩ := (T'.mem_children_iff).mp hw
    exact ⟨T'.prefix_closed hw_mem ⟨[a], rfl⟩, a, hw_mem⟩
  have hothers_D : ∀ v ∈ T'.nodes, T'.isInternal v → v ≠ (e_U ⟨0, hk_pos⟩).1 →
      (T'.children v).card = D := by
    intro v hv hint hne; obtain ⟨_, a, ha⟩ := hint
    have hle := T'.length_le_maxLevel ha
    simp only [List.length_append, List.length_singleton, hmax'] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hopt'.children_card_eq_D_of_lt_sub_one hP_pos hv ⟨hv, a, ha⟩ (by omega)
    · rw [CodeTree.mem_ofPrefixFreeCode_nodes (by omega : 1 ≤ n) c' hc'_pf] at ha
      obtain ⟨i, hi_pref⟩ := ha
      have hci_len : (c' i).length = L := by
        have h1 := hi_pref.length_le; have := T.length_le_maxLevel (T.leaf_isLeaf i).1
        rw [hc'_len i] at h1 ⊢; simp only [List.length_append, List.length_singleton] at h1; omega
      have hw_eq : v ++ [a] = c' i := List.IsPrefix.eq_of_length hi_pref (by simp [heq, hci_len])
      have hi_L : (T.leaf i).length = L := by rwa [← hc'_len i]
      let r : Fin N := sortedNode.symm ⟨T.leaf i, Finset.mem_filter.mpr ⟨(T.leaf_isLeaf i).1, hi_L⟩⟩
      have hi_eq_leaf : leafOfNode (sortedNode r) = i := T.leaf.injective
        ((hleafOfNode_spec _).trans (congrArg Subtype.val (sortedNode.apply_symm_apply _)))
      rw [← hi_eq_leaf, hc'_sorted r] at hw_eq
      have hv_drop := congrArg List.dropLast hw_eq; rw [hassign_drop r] at hv_drop
      simp only [List.dropLast_concat] at hv_drop
      by_cases hr : r.1 < m
      · exfalso; simp only [hr, ↓reduceDIte] at hv_drop; exact hne hv_drop
      · simp only [hr, ↓reduceDIte] at hv_drop
        obtain ⟨q0, hq0_eq⟩ : ∃ q0, q0 = (r.1 - m) / D := ⟨_, rfl⟩
        have hq0_lt : q0 < k - 1 := hq0_eq ▸ div_lt_of_lt_mul_right (by omega)
        let f_d : Fin D → T'.children v := fun d ↦
          have hd_lt : d.1 < D := d.2
          have hcomm : q0 * D = D * q0 := Nat.mul_comm q0 D
          let hbound : m + q0 * D + d.1 < N := by
            have : (q0 + 1) * D ≤ (k - 1) * D := Nat.mul_le_mul_right D (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          let r_d : Fin N := ⟨m + q0 * D + d.1, hbound⟩
          have hr_d_val : r_d.1 = m + q0 * D + d.1 := rfl
          have hnot_d : ¬ (r_d.1 < m) := by omega
          have hsub_d : r_d.1 - m = d.1 + D * q0 := by omega
          have hdiv_d : (r_d.1 - m) / D = q0 := by
            rw [hsub_d, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd_lt, zero_add]
          have hmod_d : (r_d.1 - m) % D = d.1 := by
            rw [hsub_d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
          have heq_w : v ++ [d] = c' (leafOfNode (sortedNode r_d)) := by
            rw [hc'_sorted r_d]; dsimp only [assignWord]; simp only [hnot_d, ↓reduceDIte]; congr 1
            · rw [hv_drop]; congr 2; exact Fin.ext (by dsimp; omega)
            · congr 1; exact Fin.ext hmod_d.symm
          ⟨v ++ [d], (T'.mem_children_iff).mpr ⟨by rw [heq_w]; exact (T'.leaf_isLeaf _).1, d, rfl⟩⟩
        have hle1 := Fintype.card_le_of_injective f_d fun _ _ h ↦
          List.singleton_injective (List.append_cancel_left (congrArg Subtype.val h))
        simp only [Fintype.card_fin, Fintype.card_coe] at hle1
        exact le_antisymm (T'.card_children_le v) hle1
  let S_low : Finset (Fin n) :=
    (Finset.univ.filter (fun r : Fin N ↦ r.1 < m)).image (fun r ↦ leafOfNode (sortedNode r))
  have hSlow_card : S_low.card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      sortedNode.injective (hleafOfNode_inj h)), card_filter_lt (by omega)]
  have hSlow_le : ∀ i ∈ S_low, ∀ j ∉ S_low, P i ≤ P j := by
    intro i hi j hj; obtain ⟨ri, hri, rfl⟩ := Finset.mem_image.mp hi
    have hri_lt : ri.1 < m := (Finset.mem_filter.mp hri).2
    by_cases hj_L : (T.leaf j).length = L
    · let rj : Fin N :=
        sortedNode.symm ⟨T.leaf j, Finset.mem_filter.mpr ⟨(T.leaf_isLeaf j).1, hj_L⟩⟩
      have hj_eq : leafOfNode (sortedNode rj) = j := T.leaf.injective
        ((hleafOfNode_spec _).trans (congrArg Subtype.val (sortedNode.apply_symm_apply _)))
      have hrj_ge : m ≤ rj.1 := by
        by_contra hlt; exact hj (hj_eq ▸ Finset.mem_image.mpr
          ⟨rj, Finset.mem_filter.mpr ⟨Finset.mem_univ rj, by omega⟩, rfl⟩)
      have hmono := hsorted_mono (Fin.le_def.mpr (by omega : ri.1 ≤ rj.1)); dsimp only at hmono
      rw [← hleafOfNode_spec (sortedNode ri), ← hleafOfNode_spec (sortedNode rj),
        T.nodeProb_leaf, T.nodeProb_leaf, hj_eq] at hmono; exact hmono
    · have hj_lt : (T.leaf j).length < L := by
        have := T.length_le_maxLevel (T.leaf_isLeaf j).1; omega
      have hP1 := hopt.levelProperty (T.leaf j) (T.leaf_isLeaf j).1
        (sortedNode ri).1 (Finset.mem_filter.mp (sortedNode ri).2).1
        (by rw [(Finset.mem_filter.mp (sortedNode ri).2).2]; exact hj_lt)
      rw [T.nodeProb_leaf, ← hleafOfNode_spec (sortedNode ri), T.nodeProb_leaf] at hP1; exact hP1
  have hm_le_n : m ≤ n := by
    have hle := Finset.card_le_univ S_low; rw [hSlow_card, Fintype.card_fin] at hle; exact hle
  have hu0_mult : (T'.children (e_U ⟨0, hk_pos⟩).1).val.map (T'.nodeProb P) =
      (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P := by
    have hch_img : T'.children (e_U ⟨0, hk_pos⟩).1 = S_low.image T'.leaf := by
      rw [hch_u0]; ext w
      simp only [S_low, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨leafOfNode (sortedNode r), ⟨r, hr, rfl⟩, h⟩,
        fun ⟨x, ⟨r, hr, hx⟩, h⟩ ↦ ⟨r, hr, hx ▸ h⟩⟩
    have hmap_eq : S_low.val.map (fun i ↦ T'.nodeProb P (T'.leaf i)) = S_low.val.map P :=
      Multiset.map_congr rfl fun i _ ↦ T'.nodeProb_leaf P i
    rw [hch_img, Finset.image_val_of_injOn (fun _ _ _ _ h ↦ T'.leaf.injective h), Multiset.map_map]
    exact hmap_eq.trans (multiset_eq_tail_of_le_compl P hm_le_n hSlow_card hSlow_le)
  have hP2' : HasMaxLevelSiblingProperty T' P := by
    have hu0_len := (Finset.mem_filter.mp (e_U ⟨0, hk_pos⟩).2).2.2
    exact ⟨(e_U ⟨0, hk_pos⟩).1, hu0_int.1, hu0_int,
      by rw [hmax']; exact hu0_len, hm_eq ▸ hu0_card, hm_eq ▸ hu0_mult, hothers_D⟩
  let L_bot : List (List (Fin D)) := List.ofFn (fun r : Fin N ↦ c' (leafOfNode (sortedNode r)))
  have hLbot_nd : L_bot.Nodup := (List.nodup_ofFn).mpr fun _ _ h ↦
    sortedNode.injective (hleafOfNode_inj (hc'_pf.1 h))
  have hLbot_mem : ∀ w, w ∈ L_bot ↔ w ∈ T'.nodes ∧ w.length = T'.maxLevel := by
    intro w; simp only [L_bot, List.mem_ofFn, hmax']
    refine ⟨fun ⟨r, h⟩ ↦ h ▸ ⟨(T'.leaf_isLeaf _).1, (hc'_len _).trans (hsorted_leaf_len r)⟩, ?_⟩
    rintro ⟨hw_mem, hw_len⟩
    obtain ⟨i, rfl⟩ := (T'.isLeaf_iff_mem_range).mp
      (T'.isLeaf_of_length_eq_maxLevel hw_mem (by rw [hmax']; exact hw_len))
    have hi_L : (T.leaf i).length = L := by rwa [← hc'_len i]
    let r : Fin N := sortedNode.symm ⟨T.leaf i, Finset.mem_filter.mpr ⟨(T.leaf_isLeaf i).1, hi_L⟩⟩
    refine ⟨r, congrArg c' (T.leaf.injective
      ((hleafOfNode_spec _).trans (congrArg Subtype.val (sortedNode.apply_symm_apply _))))⟩
  have hLbot_pair : L_bot.Pairwise (fun u v ↦ T'.nodeProb P u ≤ T'.nodeProb P v) := by
    rw [List.pairwise_ofFn]; intro r₁ r₂ hlt
    change T'.nodeProb P (T'.leaf _) ≤ T'.nodeProb P (T'.leaf _)
    rw [T'.nodeProb_leaf, T'.nodeProb_leaf]
    have hmono := hsorted_mono (le_of_lt hlt); dsimp only at hmono
    rw [← hleafOfNode_spec (sortedNode r₁), ← hleafOfNode_spec (sortedNode r₂),
      T.nodeProb_leaf, T.nodeProb_leaf] at hmono; exact hmono
  have hP3_bot : HasSiblingPropertyAt T' P T'.maxLevel := by
    refine ⟨L_bot, hLbot_nd, hLbot_mem, hLbot_pair, ?_⟩
    intro i j k_idx hij hjk hdrop_ik
    have hlen_Lbot : L_bot.length = N := List.length_ofFn
    obtain ⟨ri, hri_eq⟩ : ∃ ri : Fin N, ri.1 = i.1 := ⟨⟨i.1, hlen_Lbot ▸ i.2⟩, rfl⟩
    obtain ⟨rj, hrj_eq⟩ : ∃ rj : Fin N, rj.1 = j.1 := ⟨⟨j.1, hlen_Lbot ▸ j.2⟩, rfl⟩
    obtain ⟨rk, hrk_eq⟩ : ∃ rk : Fin N, rk.1 = k_idx.1 := ⟨⟨k_idx.1, hlen_Lbot ▸ k_idx.2⟩, rfl⟩
    have hri_fn : (⟨i.1, hlen_Lbot ▸ i.2⟩ : Fin N) = ri := Fin.ext hri_eq.symm
    have hrj_fn : (⟨j.1, hlen_Lbot ▸ j.2⟩ : Fin N) = rj := Fin.ext hrj_eq.symm
    have hrk_fn : (⟨k_idx.1, hlen_Lbot ▸ k_idx.2⟩ : Fin N) = rk := Fin.ext hrk_eq.symm
    have hget_i : L_bot.get i = assignWord ri := by
      simp only [L_bot, List.get_eq_getElem, List.getElem_ofFn, hc'_sorted, hri_fn]
    have hget_j : L_bot.get j = assignWord rj := by
      simp only [L_bot, List.get_eq_getElem, List.getElem_ofFn, hc'_sorted, hrj_fn]
    have hget_k : L_bot.get k_idx = assignWord rk := by
      simp only [L_bot, List.get_eq_getElem, List.getElem_ofFn, hc'_sorted, hrk_fn]
    rw [hget_i, hget_k, hassign_drop ri, hassign_drop rk] at hdrop_ik
    rw [hget_j, hget_i, hassign_drop rj, hassign_drop ri]
    by_cases hri : ri.1 < m <;> by_cases hrk : rk.1 < m
    · have hrj : rj.1 < m := by omega
      simp only [hrj, hri, ↓reduceDIte]
    · simp only [hri, hrk, ↓reduceDIte] at hdrop_ik; exfalso
      have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop_ik))
      exact Nat.succ_ne_zero _ hval.symm
    · simp only [hri, hrk, ↓reduceDIte] at hdrop_ik; exfalso
      have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop_ik))
      exact Nat.succ_ne_zero _ hval
    · simp only [hri, hrk, ↓reduceDIte] at hdrop_ik
      have hrj : ¬ (rj.1 < m) := by omega
      have hdiv_ik : (ri.1 - m) / D = (rk.1 - m) / D := by
        have hval := congrArg Fin.val (e_U.injective (Subtype.ext hdrop_ik))
        simp only at hval; omega
      have hdiv_ij := div_eq_of_le_of_le (by omega : ri.1 - m ≤ rj.1 - m)
        (by omega : rj.1 - m ≤ rk.1 - m) hdiv_ik
      simp only [hrj, hri, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
  refine ⟨T', hopt', hlenSeq', hP2', fun d hd ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hgt
  · exact hP3_bot
  · refine ⟨[], List.nodup_nil, fun v ↦ ?_, List.Pairwise.nil, fun i ↦ Fin.elim0 i⟩
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hv _; have := T'.length_le_maxLevel hv; omega

/-! ### Level-`l` child-assignment permutation `CodeTree.permuteLevel` -/

private abbrev LevelNode {D n : ℕ} (T : CodeTree D n) (l : ℕ) :=
  {v : List (Fin D) // v ∈ T.nodes ∧ v.length = l}

private def levelTake {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    {w : List (Fin D)} (hw : w ∈ T.nodes) (hl : l ≤ w.length) : LevelNode T l :=
  ⟨w.take l, T.prefix_closed hw (List.take_prefix l w),
    by simp [List.length_take, Nat.min_eq_left hl]⟩

private def permuteWord {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) (w : List (Fin D)) : List (Fin D) :=
  if h : w ∈ T.nodes ∧ l ≤ w.length then (π (levelTake T l h.1 h.2)).1 ++ w.drop l else w

private lemma permuteWord_length {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) (w : List (Fin D)) :
    (permuteWord T l π w).length = w.length := by
  dsimp only [permuteWord]; split_ifs with h
  · have := (π (levelTake T l h.1 h.2)).2.2; simp [this]; omega
  · rfl

private lemma permuteWord_of_ge {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) {w : List (Fin D)} (hw : w ∈ T.nodes) (hl : l ≤ w.length) :
    permuteWord T l π w = (π (levelTake T l hw hl)).1 ++ w.drop l := by
  dsimp only [permuteWord]; rw [dite_eq_left ⟨hw, hl⟩]

private lemma permuteWord_of_lt {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) {w : List (Fin D)} (hl : w.length < l) :
    permuteWord T l π w = w := by
  dsimp only [permuteWord]; split_ifs with h
  · exfalso; omega
  · rfl

private lemma permuteWord_injOn {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) :
    Set.InjOn (permuteWord T l π) (T.nodes : Set (List (Fin D))) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hlen : w₁.length = w₂.length := by
    have := congrArg List.length heq; rwa [permuteWord_length, permuteWord_length] at this
  by_cases hl : l ≤ w₁.length
  · have hl₂ : l ≤ w₂.length := by omega
    rw [permuteWord_of_ge T l π hw₁ hl, permuteWord_of_ge T l π hw₂ hl₂] at heq
    obtain ⟨hp_eq, hdrop_eq⟩ := append_eq_of_prefix_of_len_eq ⟨[], by simpa using heq⟩
      ((π (levelTake T l hw₁ hl)).2.2.trans (π (levelTake T l hw₂ hl₂)).2.2.symm)
    have htake_eq : w₁.take l = w₂.take l :=
      congrArg Subtype.val (π.injective (Subtype.ext hp_eq))
    rw [← List.take_append_drop l w₁, ← List.take_append_drop l w₂, htake_eq,
      List.IsPrefix.eq_of_length hdrop_eq (by simp only [List.length_drop]; omega)]
  · rw [permuteWord_of_lt T l π (by omega), permuteWord_of_lt T l π (by omega)] at heq; exact heq

private lemma permuteWord_isPrefixFreeCode {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) :
    IsPrefixFreeCode (fun i : Fin n ↦ permuteWord T l π (T.leaf i)) := by
  rw [isPrefixFreeCode_iff_forall_prefix]; intro i j hpref
  by_cases hi : l ≤ (T.leaf i).length <;> by_cases hj : l ≤ (T.leaf j).length
  · rw [permuteWord_of_ge T l π (T.leaf_isLeaf i).1 hi,
      permuteWord_of_ge T l π (T.leaf_isLeaf j).1 hj] at hpref
    obtain ⟨hp_eq, hdrop_pref⟩ := append_eq_of_prefix_of_len_eq hpref
      ((π (levelTake T l (T.leaf_isLeaf i).1 hi)).2.2.trans
        (π (levelTake T l (T.leaf_isLeaf j).1 hj)).2.2.symm)
    have htake_eq : (T.leaf i).take l = (T.leaf j).take l :=
      congrArg Subtype.val (π.injective (Subtype.ext hp_eq))
    have hleaf_pref : T.leaf i <+: T.leaf j := by
      rw [← List.take_append_drop l (T.leaf i), ← List.take_append_drop l (T.leaf j), htake_eq]
      exact (List.prefix_append_right_inj _).mpr hdrop_pref
    exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hleaf_pref
  · exfalso; have hlen_le := hpref.length_le
    rw [permuteWord_length, permuteWord_length] at hlen_le; omega
  · exfalso; rw [permuteWord_of_lt T l π (by omega),
      permuteWord_of_ge T l π (T.leaf_isLeaf j).1 hj] at hpref
    let vj := π (levelTake T l (T.leaf_isLeaf j).1 hj)
    have hv_len : vj.1.length = l := vj.2.2
    have hpref_vj : T.leaf i <+: vj.1 := prefix_of_prefix_append_of_le hpref (by omega)
    have hi_int := T.isInternal_of_strict_prefix vj.2.1 hpref_vj
      (fun h ↦ by have := congrArg List.length h; omega)
    obtain ⟨_, a, ha⟩ := hi_int
    exact (T.leaf_isLeaf i).2 a ha
  · rw [permuteWord_of_lt T l π (by omega), permuteWord_of_lt T l π (by omega)] at hpref
    exact isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j hpref

private def CodeTree.permuteLevel {D n : ℕ} (hn : 1 ≤ n) (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) : CodeTree D n :=
  CodeTree.ofPrefixFreeCode hn (fun i ↦ permuteWord T l π (T.leaf i))
    (permuteWord_isPrefixFreeCode T l π)

private lemma permuteLevel_nodes {D n : ℕ} (hn : 1 ≤ n) (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) :
    (T.permuteLevel hn l π).nodes = T.nodes.image (permuteWord T l π) := by
  classical
  ext x; dsimp only [CodeTree.permuteLevel]
  rw [CodeTree.mem_ofPrefixFreeCode_nodes hn, Finset.mem_image]; constructor
  · rintro ⟨i, hi_pref⟩
    by_cases hx : l ≤ x.length
    · have hi_ge : l ≤ (T.leaf i).length := by
        have := hi_pref.length_le; rw [permuteWord_length] at this; omega
      rw [permuteWord_of_ge T l π (T.leaf_isLeaf i).1 hi_ge] at hi_pref
      let vi := π (levelTake T l (T.leaf_isLeaf i).1 hi_ge)
      obtain ⟨htake_eq, hdrop_pref⟩ := append_eq_of_prefix_of_len_eq
        (by rwa [List.take_append_drop] : x.take l ++ x.drop l <+: vi.1 ++ (T.leaf i).drop l)
        (by simp [List.length_take, Nat.min_eq_left hx, vi.2.2])
      let w := (T.leaf i).take l ++ x.drop l
      have hw_mem : w ∈ T.nodes := T.prefix_closed (T.leaf_isLeaf i).1 (by
        have : w <+: (T.leaf i).take l ++ (T.leaf i).drop l :=
          (List.prefix_append_right_inj _).mpr hdrop_pref
        rwa [List.take_append_drop] at this)
      have hw_len : w.length = x.length := by
        simp only [w, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left hi_ge]; omega
      have hlen_t : ((T.leaf i).take l).length = l := by
        simp [List.length_take, Nat.min_eq_left hi_ge]
      have hw_take : w.take l = (T.leaf i).take l := by
        dsimp only [w]; rw [List.take_append_of_le_length hlen_t.symm.le]; simp
      have hw_drop : w.drop l = x.drop l := by
        dsimp only [w]; rw [List.drop_append_of_le_length hlen_t.symm.le]; simp
      refine ⟨w, hw_mem, ?_⟩
      rw [permuteWord_of_ge T l π hw_mem (by omega),
        show levelTake T l hw_mem (by omega) = levelTake T l (T.leaf_isLeaf i).1 hi_ge from
          Subtype.ext hw_take]
      change vi.1 ++ w.drop l = x
      rw [← htake_eq, hw_drop, List.take_append_drop]
    · by_cases hi_ge : l ≤ (T.leaf i).length
      · rw [permuteWord_of_ge T l π (T.leaf_isLeaf i).1 hi_ge] at hi_pref
        let vi := π (levelTake T l (T.leaf_isLeaf i).1 hi_ge)
        have hv_len : (π (levelTake T l (T.leaf_isLeaf i).1 hi_ge)).1.length = l := vi.2.2
        exact ⟨x, T.prefix_closed vi.2.1 (prefix_of_prefix_append_of_le hi_pref (by omega)),
          permuteWord_of_lt T l π (by omega)⟩
      · rw [permuteWord_of_lt T l π (by omega)] at hi_pref
        exact ⟨x, T.prefix_closed (T.leaf_isLeaf i).1 hi_pref, permuteWord_of_lt T l π (by omega)⟩
  · rintro ⟨w, hw, rfl⟩
    by_cases hw_ge : l ≤ w.length
    · obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hw
      have hi_ge : l ≤ (T.leaf i).length := hw_ge.trans hi_pref.length_le
      obtain ⟨htake_eq, hdrop_pref⟩ := take_eq_and_drop_prefix_of_prefix hi_pref hw_ge
      refine ⟨i, ?_⟩
      rw [permuteWord_of_ge T l π hw hw_ge, permuteWord_of_ge T l π (T.leaf_isLeaf i).1 hi_ge,
        show levelTake T l hw hw_ge = levelTake T l (T.leaf_isLeaf i).1 hi_ge from
          Subtype.ext htake_eq]
      exact (List.prefix_append_right_inj _).mpr hdrop_pref
    · rw [permuteWord_of_lt T l π (by omega)]
      obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hw
      by_cases hi_ge : l ≤ (T.leaf i).length
      · have hw_take : w <+: (T.leaf i).take l := by
          have := List.IsPrefix.take hi_pref l; rwa [List.take_of_length_le (by omega)] at this
        let v₀ : LevelNode T l := π.symm (levelTake T l (T.leaf_isLeaf i).1 hi_ge)
        obtain ⟨i₀, hi₀_pref⟩ := T.exists_leaf_prefix v₀.2.1
        have hi₀_ge : l ≤ (T.leaf i₀).length := v₀.2.2 ▸ hi₀_pref.length_le
        have hi₀_take : (T.leaf i₀).take l = v₀.1 := by
          have := List.IsPrefix.take hi₀_pref l; rw [List.take_of_length_le (by omega)] at this
          exact (List.IsPrefix.eq_of_length this
            (by simp [List.length_take, Nat.min_eq_left hi₀_ge, v₀.2.2])).symm
        refine ⟨i₀, ?_⟩
        rw [permuteWord_of_ge T l π (T.leaf_isLeaf i₀).1 hi₀_ge,
          show levelTake T l (T.leaf_isLeaf i₀).1 hi₀_ge = v₀ from Subtype.ext hi₀_take,
          π.apply_symm_apply]
        exact hw_take.trans (List.prefix_append _ _)
      · refine ⟨i, ?_⟩; rw [permuteWord_of_lt T l π (by omega)]; exact hi_pref

private lemma permuteLevel_nodeProb {D n : ℕ} (hn : 1 ≤ n) (T : CodeTree D n)
    (P : SortedProbDist n) (l : ℕ) (π : Equiv.Perm (LevelNode T l))
    {w : List (Fin D)} (hw : w ∈ T.nodes) (hl : l ≤ w.length) :
    (T.permuteLevel hn l π).nodeProb P (permuteWord T l π w) = T.nodeProb P w := by
  rw [CodeTree.nodeProb_def, CodeTree.nodeProb_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change permuteWord T l π w <+: permuteWord T l π (T.leaf i) ↔ w <+: T.leaf i; constructor
  · intro hpref
    have hi_ge : l ≤ (T.leaf i).length := by
      have := hpref.length_le; rw [permuteWord_length, permuteWord_length] at this; omega
    rw [permuteWord_of_ge T l π hw hl, permuteWord_of_ge T l π (T.leaf_isLeaf i).1 hi_ge] at hpref
    obtain ⟨hp_eq, hdrop_pref⟩ := append_eq_of_prefix_of_len_eq hpref
      ((π (levelTake T l hw hl)).2.2.trans (π (levelTake T l (T.leaf_isLeaf i).1 hi_ge)).2.2.symm)
    have htake_eq : w.take l = (T.leaf i).take l :=
      congrArg Subtype.val (π.injective (Subtype.ext hp_eq))
    rw [← List.take_append_drop l w, ← List.take_append_drop l (T.leaf i), htake_eq]
    exact (List.prefix_append_right_inj _).mpr hdrop_pref
  · intro hpref
    have hi_ge : l ≤ (T.leaf i).length := hl.trans hpref.length_le
    obtain ⟨htake_eq, hdrop_pref⟩ := take_eq_and_drop_prefix_of_prefix hpref hl
    rw [permuteWord_of_ge T l π hw hl, permuteWord_of_ge T l π (T.leaf_isLeaf i).1 hi_ge,
      show levelTake T l hw hl = levelTake T l (T.leaf_isLeaf i).1 hi_ge from Subtype.ext htake_eq]
    exact (List.prefix_append_right_inj _).mpr hdrop_pref

private lemma permuteWord_dropLast {D n : ℕ} (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) {w : List (Fin D)} (hw : w ∈ T.nodes) (hl : l < w.length) :
    (permuteWord T l π w).dropLast = permuteWord T l π w.dropLast := by
  have hdrop_mem : w.dropLast ∈ T.nodes := T.prefix_closed hw (List.dropLast_prefix w)
  have hdrop_len : w.dropLast.length = w.length - 1 := List.length_dropLast
  rw [permuteWord_of_ge T l π hw (by omega), permuteWord_of_ge T l π hdrop_mem (by omega)]
  have hne_drop : w.drop l ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
  rw [List.dropLast_append_of_ne_nil hne_drop]
  have htake_eq : w.dropLast.take l = w.take l :=
    (take_eq_and_drop_prefix_of_prefix (List.dropLast_prefix w) (by omega)).1
  rw [show levelTake T l hdrop_mem (by omega) = levelTake T l hw (by omega) from
    Subtype.ext htake_eq]
  congr 1
  have hw_eq : w.dropLast ++ [w.getLast (by intro h; simp [h] at hl)] = w :=
    List.dropLast_append_getLast _
  have h1 : (w.dropLast ++ [w.getLast (by intro h; simp [h] at hl)]).drop l =
      w.dropLast.drop l ++ [w.getLast (by intro h; simp [h] at hl)] :=
    List.drop_append_of_le_length (by omega)
  rw [hw_eq] at h1; rw [h1]; simp

private lemma permuteLevel_children {D n : ℕ} (hn : 1 ≤ n) (T : CodeTree D n) (l : ℕ)
    (π : Equiv.Perm (LevelNode T l)) {u : List (Fin D)} (hu : u ∈ T.nodes) (hl : l ≤ u.length) :
    (T.permuteLevel hn l π).children (permuteWord T l π u) =
      (T.children u).image (permuteWord T l π) := by
  classical
  ext x; simp only [CodeTree.mem_children_iff, permuteLevel_nodes, Finset.mem_image]; constructor
  · rintro ⟨⟨w, hw_mem, hw_eq⟩, a, rfl⟩
    have hw_len : w.length = u.length + 1 := by
      have := congrArg List.length hw_eq
      rw [permuteWord_length, List.length_append, List.length_singleton, permuteWord_length] at this
      exact this
    have hw_drop_u : w.dropLast = u := permuteWord_injOn T l π
      (T.prefix_closed hw_mem (List.dropLast_prefix w)) hu
      (by rw [← permuteWord_dropLast T l π hw_mem (by omega), hw_eq]; simp)
    have hw_ne : w ≠ [] := fun h ↦ by simp [h] at hw_len
    refine ⟨w, ⟨hw_mem, w.getLast hw_ne, ?_⟩, hw_eq⟩
    rw [← hw_drop_u]; exact List.dropLast_append_getLast hw_ne
  · rintro ⟨w, ⟨hw_mem, a, rfl⟩, rfl⟩
    refine ⟨⟨u ++ [a], hw_mem, rfl⟩, a, ?_⟩
    rw [permuteWord_of_ge T l π hw_mem (by simp; omega), permuteWord_of_ge T l π hu hl,
      show levelTake T l hw_mem (by simp; omega) = levelTake T l hu hl from
        Subtype.ext (List.take_append_of_le_length hl),
      List.drop_append_of_le_length hl, List.append_assoc]

private lemma permuteLevel_hasSiblingPropertyAt_of_gt {D n : ℕ} (hn : 1 ≤ n)
    (T : CodeTree D n) (P : SortedProbDist n) (l d : ℕ) (hld : l < d)
    (π : Equiv.Perm (LevelNode T l)) (hP3d : HasSiblingPropertyAt T P d) :
    HasSiblingPropertyAt (T.permuteLevel hn l π) P d := by
  obtain ⟨L_d, hnd, hmem, hpair, hsib⟩ := hP3d
  refine ⟨L_d.map (permuteWord T l π), ?_, ?_, ?_, ?_⟩
  · exact hnd.map_on fun u hu v hv heq ↦
      permuteWord_injOn T l π ((hmem u).mp hu).1 ((hmem v).mp hv).1 heq
  · intro x; rw [List.mem_map, permuteLevel_nodes, Finset.mem_image]
    refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun ⟨⟨w, hw_mem, h⟩, hx_len⟩ ↦ ?_⟩
    · obtain ⟨hw_mem, hw_len⟩ := (hmem w).mp hw
      exact ⟨⟨w, hw_mem, h⟩, by rwa [← h, permuteWord_length]⟩
    · rw [← h, permuteWord_length] at hx_len
      exact ⟨w, (hmem w).mpr ⟨hw_mem, hx_len⟩, h⟩
  · rw [List.pairwise_map]; refine hpair.imp_of_mem fun {u v} hu hv huv ↦ ?_
    obtain ⟨hu_mem, hu_len⟩ := (hmem u).mp hu; obtain ⟨hv_mem, hv_len⟩ := (hmem v).mp hv
    rw [permuteLevel_nodeProb hn T P l π hu_mem (by omega),
      permuteLevel_nodeProb hn T P l π hv_mem (by omega)]; exact huv
  · intro i j k hij hjk hdrop_ik
    let i' : Fin L_d.length := ⟨i.1, by simpa using i.2⟩
    let j' : Fin L_d.length := ⟨j.1, by simpa using j.2⟩
    let k' : Fin L_d.length := ⟨k.1, by simpa using k.2⟩
    have hi_mem := (hmem (L_d.get i')).mp (List.get_mem L_d i')
    have hj_mem := (hmem (L_d.get j')).mp (List.get_mem L_d j')
    have hk_mem := (hmem (L_d.get k')).mp (List.get_mem L_d k')
    have hget_i : (L_d.map (permuteWord T l π)).get i =
        permuteWord T l π (L_d.get i') := by simp [i']
    have hget_j : (L_d.map (permuteWord T l π)).get j =
        permuteWord T l π (L_d.get j') := by simp [j']
    have hget_k : (L_d.map (permuteWord T l π)).get k =
        permuteWord T l π (L_d.get k') := by simp [k']
    rw [hget_i, hget_k, permuteWord_dropLast T l π hi_mem.1 (by omega),
      permuteWord_dropLast T l π hk_mem.1 (by omega)] at hdrop_ik
    rw [hget_j, hget_i, permuteWord_dropLast T l π hj_mem.1 (by omega),
      permuteWord_dropLast T l π hi_mem.1 (by omega)]
    exact congrArg (permuteWord T l π) (hsib i' j' k' hij hjk (permuteWord_injOn T l π
      (T.prefix_closed hi_mem.1 (List.dropLast_prefix _))
      (T.prefix_closed hk_mem.1 (List.dropLast_prefix _)) hdrop_ik))

private lemma permuteLevel_hasMaxLevelSiblingProperty {D n : ℕ} (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hopt : IsOptimalTree D P T)
    (hP2 : HasMaxLevelSiblingProperty T P) {l : ℕ} (hlt_max : l < T.maxLevel)
    (π : Equiv.Perm (LevelNode T l)) :
    HasMaxLevelSiblingProperty (T.permuteLevel (by omega : 1 ≤ n) l π) P := by
  classical
  let T' := T.permuteLevel (by omega : 1 ≤ n) l π
  have hT'_len : ∀ i : Fin n, (T.leaf i).length = (T'.leaf i).length := fun i ↦
    (permuteWord_length T l π (T.leaf i)).symm
  have hopt' : IsOptimalTree D P T' := isOptimalTree_of_length_eq hopt hT'_len
  have hmax' : T'.maxLevel = T.maxLevel := (maxLevel_eq_of_length_eq hT'_len).symm
  obtain ⟨u, hu_mem, hu_int, hu_len, hu_card, hu_mult, hothers⟩ := hP2
  have hl_le_u : l ≤ u.length := by omega
  let u' := permuteWord T l π u
  have hu'_mem : u' ∈ T'.nodes := by
    rw [permuteLevel_nodes]; exact Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
  have hch_u' : T'.children u' = (T.children u).image (permuteWord T l π) :=
    permuteLevel_children (by omega) T l π hu_mem hl_le_u
  have hinj_ch : Set.InjOn (permuteWord T l π) (T.children u : Set (List (Fin D))) :=
    (permuteWord_injOn T l π).mono fun c hc ↦ ((T.mem_children_iff).mp hc).1
  have hu'_card : (T'.children u').card = huffmanFirstMergeSize D n := by
    rw [hch_u', Finset.card_image_of_injOn hinj_ch, hu_card]
  have hu'_int : T'.isInternal u' := by
    have hpos : 0 < (T'.children u').card := by
      have := two_le_huffmanFirstMergeSize D n; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨hw_mem, a, rfl⟩ := (T'.mem_children_iff).mp hw
    exact ⟨hu'_mem, a, hw_mem⟩
  have hu'_mult : (T'.children u').val.map (T'.nodeProb P) =
      (Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1)).val.map P := by
    rw [hch_u', Finset.image_val_of_injOn hinj_ch, Multiset.map_map, ← hu_mult]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    obtain ⟨hc_mem, a, rfl⟩ := (T.mem_children_iff).mp hc
    exact permuteLevel_nodeProb (by omega) T P l π hc_mem (by simp; omega)
  refine ⟨u', hu'_mem, hu'_int, by rw [hmax', permuteWord_length]; exact hu_len,
    hu'_card, hu'_mult, ?_⟩
  intro v' hv' hint' hv'_ne
  rw [permuteLevel_nodes, Finset.mem_image] at hv'
  obtain ⟨v, hv_mem, rfl⟩ := hv'
  by_cases hlv : l ≤ v.length
  · have hv_ne_u : v ≠ u := fun h ↦ hv'_ne (by rw [h])
    obtain ⟨_, a, ha⟩ := hint'
    rw [permuteLevel_nodes, Finset.mem_image] at ha
    obtain ⟨w, hw_mem, hw_eq⟩ := ha
    have hw_len : w.length = v.length + 1 := by
      have := congrArg List.length hw_eq
      rw [permuteWord_length, List.length_append, List.length_singleton, permuteWord_length] at this
      exact this
    have hw_drop_v : w.dropLast = v := permuteWord_injOn T l π
      (T.prefix_closed hw_mem (List.dropLast_prefix w)) hv_mem
      (by rw [← permuteWord_dropLast T l π hw_mem (by omega), hw_eq]; simp)
    have hw_ne : w ≠ [] := fun h ↦ by simp [h] at hw_len
    have hv_int : T.isInternal v := ⟨hv_mem, w.getLast hw_ne, by
      rw [← List.dropLast_append_getLast hw_ne, hw_drop_v] at hw_mem; exact hw_mem⟩
    have hch_v' : T'.children (permuteWord T l π v) = (T.children v).image (permuteWord T l π) :=
      permuteLevel_children (by omega) T l π hv_mem hlv
    have hinj_v : Set.InjOn (permuteWord T l π) (T.children v : Set (List (Fin D))) :=
      (permuteWord_injOn T l π).mono fun c hc ↦ ((T.mem_children_iff).mp hc).1
    rw [hch_v', Finset.card_image_of_injOn hinj_v, hothers v hv_mem hv_int hv_ne_u]
  · exact hopt'.children_card_eq_D_of_lt_sub_one hP_pos
      (by rw [permuteLevel_nodes]; exact Finset.mem_image.mpr ⟨v, hv_mem, rfl⟩)
      hint' (by rw [hmax', permuteWord_length]; omega)

/-! ### Downward step at level `l` (`1 ≤ l < T.maxLevel`) and Lemma 3 -/

private lemma exists_optimal_step_down {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hopt : IsOptimalTree D P T)
    (hP2 : HasMaxLevelSiblingProperty T P)
    {l : ℕ} (hl_pos : 1 ≤ l) (hlt_max : l < T.maxLevel)
    (hP3_above : ∀ d : ℕ, l < d → HasSiblingPropertyAt T P d) :
    ∃ T' : CodeTree D n, IsOptimalTree D P T' ∧ T'.lengthSeq = T.lengthSeq ∧
      T'.maxLevel = T.maxLevel ∧ HasMaxLevelSiblingProperty T' P ∧
      ∀ d : ℕ, l ≤ d → HasSiblingPropertyAt T' P d := by
  classical
  let V_l := T.nodes.filter (fun v ↦ v.length = l)
  let U := T.nodes.filter (fun u ↦ T.isInternal u ∧ u.length + 1 = l)
  have hU_card_D : ∀ u ∈ U, (T.children u).card = D := by
    intro u hu; obtain ⟨hm, hi, hl⟩ := Finset.mem_filter.mp hu
    exact hopt.children_card_eq_D_of_lt_sub_one hP_pos hm hi (by omega)
  have hVl_card : V_l.card = U.card * D := by
    rw [level_nodes_card_eq_sum_children T hl_pos]
    exact (Finset.sum_congr rfl hU_card_D).trans (by simp)
  obtain ⟨N, hN_eq⟩ : ∃ N, N = V_l.card := ⟨_, rfl⟩
  obtain ⟨k, hk_eq⟩ : ∃ k, k = U.card := ⟨_, rfl⟩
  have hNk : N = k * D := by simpa [hN_eq, hk_eq] using hVl_card
  let e_U : Fin k ≃ ↥U := (hk_eq ▸ U.equivFin).symm
  let e_ch : ∀ q : Fin k, Fin D ≃ ↥(T.children (e_U q).1) := fun q ↦
    (Finset.equivFinOfCardEq (hU_card_D (e_U q).1 (e_U q).2)).symm
  have hch_in_Vl : ∀ (q : Fin k) (d : Fin D), (e_ch q d).1 ∈ V_l := by
    intro q d; obtain ⟨hc_mem, a, ha⟩ := (T.mem_children_iff).mp (e_ch q d).2
    have hu_len := (Finset.mem_filter.mp (e_U q).2).2.2
    exact Finset.mem_filter.mpr ⟨hc_mem, by rw [← ha]; simp [hu_len]⟩
  let groupedFn : Fin N → ↥V_l := fun r ↦
    let q : Fin k := ⟨r.1 / D, div_lt_of_lt_mul_right (by have := r.2; omega)⟩
    ⟨(e_ch q ⟨r.1 % D, Nat.mod_lt _ (by omega)⟩).1,
      hch_in_Vl q ⟨r.1 % D, Nat.mod_lt _ (by omega)⟩⟩
  have hdrop_fn : ∀ r : Fin N, (groupedFn r).1.dropLast =
      (e_U ⟨r.1 / D, div_lt_of_lt_mul_right (by have := r.2; omega)⟩).1 := by
    intro r; obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp (e_ch _ _).2
    dsimp only [groupedFn]; rw [← ha]; simp
  have hgrouped_inj : Function.Injective groupedFn := by
    intro r₁ r₂ h
    have hval : (groupedFn r₁).1 = (groupedFn r₂).1 := congrArg Subtype.val h
    have hdrop := congrArg List.dropLast hval; rw [hdrop_fn r₁, hdrop_fn r₂] at hdrop
    have hdiv_eq : r₁.1 / D = r₂.1 / D := by
      have hv := congrArg Fin.val (e_U.injective (Subtype.ext hdrop)); dsimp at hv; exact hv
    have hq_eq : (⟨r₁.1 / D, div_lt_of_lt_mul_right (by have := r₁.2; omega)⟩ : Fin k) =
        ⟨r₂.1 / D, div_lt_of_lt_mul_right (by have := r₂.2; omega)⟩ := Fin.ext hdiv_eq
    have hch_eq : e_ch ⟨r₁.1 / D, div_lt_of_lt_mul_right (by have := r₁.2; omega)⟩
        ⟨r₁.1 % D, Nat.mod_lt _ (by omega)⟩ =
        e_ch ⟨r₁.1 / D, div_lt_of_lt_mul_right (by have := r₁.2; omega)⟩
        ⟨r₂.1 % D, Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [groupedFn] at hval; revert hval
      have hq₁_bound : r₁.1 / D < k := div_lt_of_lt_mul_right (by have := r₁.2; omega)
      have hq₂_bound : r₂.1 / D < k := div_lt_of_lt_mul_right (by have := r₂.2; omega)
      generalize (⟨r₁.1 / D, hq₁_bound⟩ : Fin k) = q₁ at hq_eq ⊢
      generalize (⟨r₂.1 / D, hq₂_bound⟩ : Fin k) = q₂ at hq_eq ⊢
      subst hq_eq; intro hval; exact Subtype.ext hval
    exact Fin.ext (eq_of_div_eq_of_mod_eq hdiv_eq
      (congrArg Fin.val ((e_ch _).injective hch_eq)))
  let groupedNode : Fin N ≃ ↥V_l := Equiv.ofBijective groupedFn
    ((Fintype.bijective_iff_injective_and_card groupedFn).mpr
      ⟨hgrouped_inj, by simp [Fintype.card_coe, hN_eq]⟩)
  let e_V : Fin N ≃ ↥V_l := (hN_eq ▸ V_l.equivFin).symm
  let σ_sort : Equiv.Perm (Fin N) := Tuple.sort (fun r : Fin N ↦ T.nodeProb P (e_V r).1)
  let sortedNode : Fin N ≃ ↥V_l := σ_sort.trans e_V
  have hsorted_mono : Monotone (fun r : Fin N ↦ T.nodeProb P (sortedNode r).1) :=
    Tuple.monotone_sort (fun r : Fin N ↦ T.nodeProb P (e_V r).1)
  let equivLN : LevelNode T l ≃ ↥V_l :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_filter.mpr v.2⟩
      invFun := fun v ↦ ⟨v.1, Finset.mem_filter.mp v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let π : Equiv.Perm (LevelNode T l) :=
    (equivLN.trans sortedNode.symm).trans (groupedNode.trans equivLN.symm)
  let T' := T.permuteLevel (by omega : 1 ≤ n) l π
  have hT'_len : ∀ i : Fin n, (T.leaf i).length = (T'.leaf i).length := fun i ↦
    (permuteWord_length T l π (T.leaf i)).symm
  have hopt' : IsOptimalTree D P T' := isOptimalTree_of_length_eq hopt hT'_len
  have hlenSeq' : T'.lengthSeq = T.lengthSeq := (lengthSeq_eq_of_length_eq hT'_len).symm
  have hmax' : T'.maxLevel = T.maxLevel := (maxLevel_eq_of_length_eq hT'_len).symm
  have hP2' : HasMaxLevelSiblingProperty T' P :=
    permuteLevel_hasMaxLevelSiblingProperty hn hP_pos hopt hP2 hlt_max π
  have hmap_sorted : ∀ r : Fin N,
      permuteWord T l π (sortedNode r).1 = (groupedNode r).1 := by
    intro r; obtain ⟨hm, hl⟩ := Finset.mem_filter.mp (sortedNode r).2
    rw [permuteWord_of_ge T l π hm hl.ge,
      show levelTake T l hm hl.ge = equivLN.symm (sortedNode r) from
        Subtype.ext (List.take_of_length_le hl.le),
      List.drop_eq_nil_of_le hl.le]
    simp [π, equivLN]
  let L_l : List (List (Fin D)) := List.ofFn (fun r : Fin N ↦ (groupedNode r).1)
  have hLl_nd : L_l.Nodup := (List.nodup_ofFn).mpr fun _ _ h ↦ groupedNode.injective (Subtype.ext h)
  have hLl_mem : ∀ w, w ∈ L_l ↔ w ∈ T'.nodes ∧ w.length = l := by
    intro w; simp only [L_l, List.mem_ofFn]; rw [permuteLevel_nodes, Finset.mem_image]; constructor
    · rintro ⟨r, rfl⟩; have hmem := Finset.mem_filter.mp (sortedNode r).2
      exact ⟨⟨(sortedNode r).1, hmem.1, hmap_sorted r⟩, (Finset.mem_filter.mp (groupedNode r).2).2⟩
    · rintro ⟨⟨v, hv_mem, rfl⟩, hv_len⟩; rw [permuteWord_length] at hv_len
      let r := sortedNode.symm ⟨v, Finset.mem_filter.mpr ⟨hv_mem, hv_len⟩⟩
      refine ⟨r, ?_⟩; rw [← hmap_sorted r]
      exact congrArg (permuteWord T l π) (congrArg Subtype.val (sortedNode.apply_symm_apply _))
  have hLl_pair : L_l.Pairwise (fun u v ↦ T'.nodeProb P u ≤ T'.nodeProb P v) := by
    rw [List.pairwise_ofFn]; intro r₁ r₂ hlt
    rw [← hmap_sorted r₁, ← hmap_sorted r₂]
    have h1 := Finset.mem_filter.mp (sortedNode r₁).2
    have h2 := Finset.mem_filter.mp (sortedNode r₂).2
    rw [permuteLevel_nodeProb (by omega) T P l π h1.1 (by omega),
      permuteLevel_nodeProb (by omega) T P l π h2.1 (by omega)]
    exact hsorted_mono (le_of_lt hlt)
  have hP3_l : HasSiblingPropertyAt T' P l := by
    refine ⟨L_l, hLl_nd, hLl_mem, hLl_pair, ?_⟩
    intro i j k_idx hij hjk hdrop_ik
    have hlen_Ll : L_l.length = N := List.length_ofFn
    obtain ⟨ri, hri_eq⟩ : ∃ ri : Fin N, ri.1 = i.1 := ⟨⟨i.1, hlen_Ll ▸ i.2⟩, rfl⟩
    obtain ⟨rj, hrj_eq⟩ : ∃ rj : Fin N, rj.1 = j.1 := ⟨⟨j.1, hlen_Ll ▸ j.2⟩, rfl⟩
    obtain ⟨rk, hrk_eq⟩ : ∃ rk : Fin N, rk.1 = k_idx.1 := ⟨⟨k_idx.1, hlen_Ll ▸ k_idx.2⟩, rfl⟩
    have hri_fn : (⟨i.1, hlen_Ll ▸ i.2⟩ : Fin N) = ri := Fin.ext hri_eq.symm
    have hrj_fn : (⟨j.1, hlen_Ll ▸ j.2⟩ : Fin N) = rj := Fin.ext hrj_eq.symm
    have hrk_fn : (⟨k_idx.1, hlen_Ll ▸ k_idx.2⟩ : Fin N) = rk := Fin.ext hrk_eq.symm
    have hget_i : L_l.get i = (groupedFn ri).1 := by
      simp only [L_l, List.get_eq_getElem, List.getElem_ofFn, groupedNode,
        Equiv.ofBijective_apply, hri_fn]
    have hget_j : L_l.get j = (groupedFn rj).1 := by
      simp only [L_l, List.get_eq_getElem, List.getElem_ofFn, groupedNode,
        Equiv.ofBijective_apply, hrj_fn]
    have hget_k : L_l.get k_idx = (groupedFn rk).1 := by
      simp only [L_l, List.get_eq_getElem, List.getElem_ofFn, groupedNode,
        Equiv.ofBijective_apply, hrk_fn]
    rw [hget_i, hget_k, hdrop_fn ri, hdrop_fn rk] at hdrop_ik
    rw [hget_j, hget_i, hdrop_fn rj, hdrop_fn ri]
    have hdiv_ik : ri.1 / D = rk.1 / D :=
      congrArg Fin.val (e_U.injective (Subtype.ext hdrop_ik))
    have hdiv_ij := div_eq_of_le_of_le (by omega : ri.1 ≤ rj.1) (by omega : rj.1 ≤ rk.1) hdiv_ik
    congr 2; exact Fin.ext hdiv_ij
  refine ⟨T', hopt', hlenSeq', hmax', hP2', fun d hd ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hgt
  · exact hP3_l
  · exact permuteLevel_hasSiblingPropertyAt_of_gt (by omega) T P l d hgt π (hP3_above d hgt)

/-- For every positive sorted PMF $P \in \mathcal{P}_n$ ($D \ge 2$, $n \ge 2$) and any optimal
$D$-ary code tree $T$ for $P$, there exists a $D$-ary Huffman tree $T'$ for $P$ with the exact
same nondecreasing length sequence. -/
theorem exists_huffmanTree_of_isOptimalTree {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {T : CodeTree D n} (hopt : IsOptimalTree D P T) :
    ∃ T' : CodeTree D n, IsHuffmanTree T' P ∧ T'.lengthSeq = T.lengthSeq := by
  obtain ⟨T₀, hopt₀, hlenSeq₀, hP2₀, hP3_top₀⟩ :=
    exists_optimal_maxLevel_properties hD hn hP_pos hopt
  have hmax_pos : 1 ≤ T₀.maxLevel := one_le_maxLevel hn T₀
  have hind : ∀ k : ℕ, k ≤ T₀.maxLevel - 1 →
      ∃ T_k : CodeTree D n,
        IsOptimalTree D P T_k ∧ T_k.lengthSeq = T₀.lengthSeq ∧ T_k.maxLevel = T₀.maxLevel ∧
        HasMaxLevelSiblingProperty T_k P ∧
        ∀ d : ℕ, T₀.maxLevel - k ≤ d → HasSiblingPropertyAt T_k P d := by
    intro k; induction k with
    | zero => intro _; exact ⟨T₀, hopt₀, rfl, rfl, hP2₀, fun d hd ↦ hP3_top₀ d (by omega)⟩
    | succ k ih =>
      intro hk; obtain ⟨T_k, hopt_k, hlen_k, hmax_k, hP2_k, hP3_k⟩ := ih (by omega)
      let l := T₀.maxLevel - (k + 1)
      have hl_pos : 1 ≤ l := by dsimp [l]; omega
      have hlt_max : l < T_k.maxLevel := by rw [hmax_k]; dsimp [l]; omega
      obtain ⟨T_next, hopt_n, hlen_n, hmax_n, hP2_n, hP3_n⟩ :=
        exists_optimal_step_down hD hn hP_pos hopt_k hP2_k hl_pos hlt_max
          (fun d hd ↦ hP3_k d (by dsimp [l] at hd; omega))
      exact ⟨T_next, hopt_n, hlen_n.trans hlen_k, hmax_n.trans hmax_k, hP2_n, hP3_n⟩
  obtain ⟨T', hopt', hlen', _, hP2', hP3_ge1⟩ := hind (T₀.maxLevel - 1) le_rfl
  have hP3_0 : HasSiblingPropertyAt T' P 0 := by
    refine ⟨[[]], List.nodup_singleton [], fun v ↦ ?_, List.pairwise_singleton _ _, ?_⟩
    · simp only [List.mem_singleton]
      exact ⟨fun h ↦ h ▸ ⟨T'.root_mem, rfl⟩, fun ⟨_, hlen⟩ ↦ List.length_eq_zero_iff.mp hlen⟩
    · intro i j k _ _ _
      have hi := i.2; have hj := j.2
      simp only [List.length_singleton] at hi hj
      have hij : j = i := Fin.ext (by omega)
      rw [hij]
  have hP3' : HasSiblingProperty T' P := by
    intro d; rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact hP3_0
    · exact hP3_ge1 d (by omega)
  exact ⟨T', isHuffmanTree_of_properties hD hn hP_pos hopt'.levelProperty hP2' hP3',
    hlen'.trans hlenSeq₀⟩

/-- For every positive sorted PMF $P \in \mathcal{P}_n$ ($D \ge 2$, $n \ge 2$) and any optimal
$D$-ary prefix-free code $c$ attaining $\mathcal{L}_D(P)$, there exists a $D$-ary Huffman tree
$T'$ for $P$ whose sorted codeword length sequence agrees with that of $c$. -/
theorem exists_huffmanTree_of_optimalCode {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    {c : Fin n → List (Fin D)} (hc : IsPrefixFreeCode c)
    (hopt : expectedCodeLength P.toPMF (fun i ↦ (c i).length) = minExpectedLength D P) :
    ∃ T' : CodeTree D n, IsHuffmanTree T' P ∧
      T'.lengthSeq = (fun i ↦ (c i).length) ∘ Tuple.sort (fun i ↦ (c i).length) := by
  let T := CodeTree.ofPrefixFreeCode (by omega : 1 ≤ n) c hc
  have hopt_T : IsOptimalTree D P T := by
    rw [isOptimalTree_iff, T.expectedLength_eq_expectedCodeLength]
    exact hopt
  exact exists_huffmanTree_of_isOptimalTree hD hn hP_pos hopt_T

end Papers.arxiv_1903_03755
