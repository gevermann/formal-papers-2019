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

public import Papers.arxiv_1903_03755.HuffmanOptimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf-Sibling Contraction and Base Case for Huffman Trees

This module handles the base case $2 \le n \le D$ for Huffman and optimal $D$-ary code trees
(`isOptimalTree_of_all_length_one`, `IsHuffmanTree.length_eq_one_of_le`) and constructs the
probability contraction (`contractProbDist`) and leaf-sibling tree contraction
(`CodeTree.contractSiblings`), proving the exact expected-length reduction
`CodeTree.expectedLength_contractSiblings`.

## Main declarations

- `Papers.arxiv_1903_03755.isOptimalTree_of_all_length_one`,
  `Papers.arxiv_1903_03755.IsHuffmanTree.length_eq_one_of_le`: depth-$1$ optimality and
  Huffman-tree leaf-length characterization when $2 \le n \le D$.
- `Papers.arxiv_1903_03755.contractProbDist`: sorted probability contraction of a subset of
  leaves.
- `Papers.arxiv_1903_03755.CodeTree.childLeafIndices`,
  `Papers.arxiv_1903_03755.CodeTree.contractSiblings`,
  `Papers.arxiv_1903_03755.CodeTree.expectedLength_contractSiblings`: leaf-sibling contraction
  of a `CodeTree` and its exact expected-length formula $L(T) = L(T') + p(u)$.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 2.2 (Theorem 1 prerequisites, ): base case $2 \le n \le D$
  and sibling-contraction reduction (`contractProbDist`, `CodeTree.contractSiblings`,
  `CodeTree.expectedLength_contractSiblings`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Base case $2 \le n \le D$ for Huffman trees and optimal trees -/

/-- When $2 \le n \le D$, a `CodeTree D n` with all leaves at depth $1$ has expected length $1$,
which is optimal for every `P : SortedProbDist n`. -/
lemma isOptimalTree_of_all_length_one {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (P : SortedProbDist n) {T : CodeTree D n} (hlen1 : ∀ i : Fin n, (T.leaf i).length = 1) :
    IsOptimalTree D P T := by
  have hexp1 : T.expectedLength P = 1 := by
    rw [T.expectedLength_def]
    simp [hlen1, P.sum_eq_one]
  refine le_antisymm ?_ (minExpectedLength_le_expectedLength T P)
  rw [hexp1, minExpectedLength_def]
  refine le_csInf (achievableExpectedLengths_nonempty hD P) ?_
  rintro L ⟨c, hc_pf, rfl⟩
  rw [expectedCodeLength_def]
  have hge1 : ∀ i : Fin n, 1 ≤ (c i).length := by
    intro i
    by_contra hlt1
    have hnil : c i = [] := List.length_eq_zero_iff.mp (by omega)
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [j] at hval
      have hi_lt := i.2
      by_cases hi1 : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hi1] at hval; omega
      · have hwrap : i.1 + 1 = n := by omega
        rw [hwrap, Nat.mod_self] at hval; omega
    have hpref : c i <+: c j := by rw [hnil]; exact List.nil_prefix
    exact hij (isPrefixFreeCode_iff_forall_prefix.mp hc_pf i j hpref)
  calc
    (1 : ℝ) = ∑ i : Fin n, P i * 1 := by simp [P.sum_eq_one]
    _ ≤ ∑ i : Fin n, (P.toPMF i).toReal * ((c i).length : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hto : (P.toPMF i).toReal = P i := P.isProbDist.toReal_toPMF_apply i
      rw [hto]
      exact mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr (hge1 i)) (P.nonneg i)

/-- When $2 \le n \le D$, every Huffman tree `T` for `P` has all leaves at depth $1$. -/
lemma IsHuffmanTree.length_eq_one_of_le {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n) (hnD : n ≤ D)
    {P : SortedProbDist n} {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    ∀ i : Fin n, (T.leaf i).length = 1 := by
  classical
  obtain ⟨traceNodes, hnodup, hall_int, hfirst, _⟩ := hh.exists_ordered_internalNodes hD hn
  have hm_eq : huffmanFirstMergeSize D n = n :=
    (eq_huffmanFirstMergeSize hD hn (by omega) (by omega) (by simp)).symm
  have hroot_int : T.isInternal [] := by
    refine ⟨T.root_mem, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨j, hj⟩ := T.isLeaf_mem_range [] T.root_mem hno
    let i : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [i] at hval
      have hj_lt := j.2
      by_cases hj1 : j.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hj1] at hval; omega
      · have hwrap : j.1 + 1 = n := by omega
        rw [hwrap, Nat.mod_self] at hval; omega
    have hne_nil : T.leaf i ≠ [] := fun h ↦ hij (T.leaf.injective (h.trans hj.symm))
    cases hli : T.leaf i with
    | nil => exact absurd hli hne_nil
    | cons a rest =>
      exact hno a (T.prefix_closed (T.leaf_isLeaf i).1 ⟨rest, by simp [hli]⟩)
  have hroot_mem_tr : [] ∈ traceNodes := (hall_int []).mpr ⟨T.root_mem, hroot_int⟩
  have hpos : 0 < traceNodes.length := List.length_pos_of_mem hroot_mem_tr
  obtain ⟨h0_card, _, hk_card⟩ := hfirst hpos
  rw [hm_eq] at h0_card
  have hlen1 : traceNodes.length = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ traceNodes.length := by omega
    have hsum := T.sum_children_sub_one_eq (by omega : 1 ≤ n)
    let intNodes := T.nodes.filter (fun v ↦ T.isInternal v)
    have hperm_int : traceNodes.Perm intNodes.toList := by
      refine List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _) |>.mpr fun w ↦ ?_
      rw [hall_int, Finset.mem_toList, Finset.mem_filter]
    have hsum_list : ∑ v ∈ intNodes, ((T.children v).card - 1) =
        (traceNodes.map (fun v ↦ (T.children v).card - 1)).sum := by
      rw [← Finset.sum_map_toList]
      exact (hperm_int.map (fun v ↦ (T.children v).card - 1)).sum_eq.symm
    rw [hsum_list] at hsum
    have hge_sum : ((T.children (traceNodes.get ⟨0, hpos⟩)).card - 1) +
        ((T.children (traceNodes.get ⟨1, hge2⟩)).card - 1) ≤
        (traceNodes.map (fun v ↦ (T.children v).card - 1)).sum := by
      have hsub : [traceNodes.get ⟨0, hpos⟩, traceNodes.get ⟨1, hge2⟩].Sublist traceNodes := by
        cases traceNodes with
        | nil => simp at hpos
        | cons a tl =>
          cases tl with
          | nil => simp at hge2
          | cons b tl' => simp
      have hle :=
        (hsub.map (fun v ↦ (T.children v).card - 1)).sum_le_sum (fun _ _ ↦ Nat.zero_le _)
      simpa using hle
    have h1_card := hk_card ⟨1, hge2⟩ le_rfl
    omega
  have htr_eq : traceNodes = [[]] := by
    cases traceNodes with
    | nil => simp at hpos
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hroot_mem_tr
        subst hroot_mem_tr
        rfl
      | cons _ _ => simp at hlen1
  intro i
  obtain ⟨_, a₀, ha₀⟩ := hroot_int
  have hli_ne : T.leaf i ≠ [] := fun h ↦ (T.leaf_isLeaf i).2 a₀ (h ▸ ha₀)
  have hdrop_eq : (T.leaf i).dropLast ++ [(T.leaf i).getLast hli_ne] = T.leaf i :=
    List.dropLast_append_getLast hli_ne
  have hdrop_mem : (T.leaf i).dropLast ∈ T.nodes :=
    T.prefix_closed (T.leaf_isLeaf i).1 ⟨[(T.leaf i).getLast hli_ne], hdrop_eq⟩
  have hdrop_int : T.isInternal (T.leaf i).dropLast :=
    ⟨hdrop_mem, (T.leaf i).getLast hli_ne, by rw [hdrop_eq]; exact (T.leaf_isLeaf i).1⟩
  have hdrop_tr : (T.leaf i).dropLast ∈ traceNodes :=
    (hall_int _).mpr ⟨hdrop_mem, hdrop_int⟩
  rw [htr_eq, List.mem_singleton] at hdrop_tr
  have hlen_tot := congrArg List.length hdrop_eq
  rw [hdrop_tr] at hlen_tot
  simp only [List.nil_append, List.length_singleton] at hlen_tot
  exact hlen_tot.symm

/-! ### Leaf-sibling contraction and expansion -/

/-- Contract a set `S` of `k` elements of `Fin n` (`2 ≤ k ≤ D`, `k < n`) into a single element of
weight `∑ i ∈ S, P i`, sorted into a `SortedProbDist (n - k + 1)`. -/
def contractProbDist {n k : ℕ} (P : SortedProbDist n) (S : Finset (Fin n))
    (hS : S.card = k) (_hkn : k < n) : SortedProbDist (n - k + 1) :=
  let R : Finset (Fin n) := Finset.univ \ S
  have hR_card : R.card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let embR : Fin (n - k) ↪o Fin n := R.orderEmbOfFin hR_card
  SortedProbDist.ofProbDist
    (p := fun j : Fin (n - k + 1) ↦
      if hj : j.1 < n - k then P (embR ⟨j.1, hj⟩) else ∑ i ∈ S, P i)
    ⟨fun j ↦ by
      dsimp only
      split_ifs with hj
      · exact P.nonneg _
      · exact Finset.sum_nonneg fun i _ ↦ P.nonneg i, by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ idx : Fin (n - k),
          (if hj : (idx.castSucc : Fin (n - k + 1)).1 < n - k then
            P (embR ⟨(idx.castSucc : Fin (n - k + 1)).1, hj⟩)
          else ∑ i ∈ S, P i) = P (embR idx) := by
        intro idx
        simp
      have hlast :
          (if hj : (Fin.last (n - k)).1 < n - k then
            P (embR ⟨(Fin.last (n - k)).1, hj⟩)
          else ∑ i ∈ S, P i) = ∑ i ∈ S, P i := by
        simp
      simp_rw [hcast, hlast]
      have hsumR : ∑ idx : Fin (n - k), P (embR idx) = ∑ i ∈ R, P i := by
        refine Finset.sum_nbij embR (fun idx _ ↦ R.orderEmbOfFin_mem hR_card idx)
          (fun a _ b _ hab ↦ embR.injective hab) ?_ (fun _ _ ↦ rfl)
        intro i hi
        have hmem_range : i ∈ Set.range embR := by
          rw [Finset.range_orderEmbOfFin]
          exact hi
        obtain ⟨idx, rfl⟩ := hmem_range
        exact ⟨idx, Finset.mem_univ idx, rfl⟩
      rw [hsumR]
      have hunion : R ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
      have hdisj : Disjoint R S := Finset.sdiff_disjoint
      rw [← Finset.sum_union hdisj, hunion, P.sum_eq_one]⟩

lemma contractProbDist_apply {n k : ℕ} (P : SortedProbDist n) (S : Finset (Fin n))
    (hS : S.card = k) (hkn : k < n) (j : Fin (n - k + 1)) :
    contractProbDist P S hS hkn j =
      TauCeti.decSort (fun j' : Fin (n - k + 1) ↦
        if hj : j'.1 < n - k then
          P ((Finset.univ \ S).orderEmbOfFin
            (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
              Finset.card_univ, Fintype.card_fin, hS]) ⟨j'.1, hj⟩)
        else ∑ i ∈ S, P i) j := rfl

/-- Contraction preserves strict positivity when `2 ≤ k` and `k < n`. -/
lemma contractProbDist_pos {n k : ℕ} {P : SortedProbDist n} (hP : ∀ i, 0 < P i)
    {S : Finset (Fin n)} (hS : S.card = k) (_hk2 : 2 ≤ k) (hkn : k < n)
    (j : Fin (n - k + 1)) : 0 < contractProbDist P S hS hkn j := by
  rw [contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
  dsimp only [Function.comp_apply]
  split_ifs with hj
  · exact hP _
  · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact (hP i₀).trans_le (Finset.single_le_sum (fun i _ ↦ P.nonneg i) hi₀)

/-- Multiset of entries of `contractProbDist P S hS hkn`. -/
lemma contractProbDist_multiset {n k : ℕ} (P : SortedProbDist n) (S : Finset (Fin n))
    (hS : S.card = k) (hkn : k < n) :
    (Finset.univ.val.map (contractProbDist P S hS hkn) : Multiset ℝ) =
      (∑ i ∈ S, P i) ::ₘ ((Finset.univ \ S).val.map P) := by
  let R : Finset (Fin n) := Finset.univ \ S
  have hR_card : R.card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let embR : Fin (n - k) ↪o Fin n := R.orderEmbOfFin hR_card
  let w : Fin (n - k + 1) → ℝ := fun j ↦
    if hj : j.1 < n - k then P (embR ⟨j.1, hj⟩) else ∑ i ∈ S, P i
  have hcomp : (contractProbDist P S hS hkn : Fin (n - k + 1) → ℝ) = w ∘ Tuple.sortDesc w := by
    ext j
    rw [contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
  have hperm : (Finset.univ.val.map (contractProbDist P S hS hkn) : Multiset ℝ) =
      Finset.univ.val.map w := by
    rw [hcomp, ← Multiset.map_map]
    exact congrArg (Multiset.map w) (Multiset.map_univ_val_equiv (Tuple.sortDesc w))
  rw [hperm]
  have huniv_split : (Finset.univ : Finset (Fin (n - k + 1))).val =
      (Fin.last (n - k)) ::ₘ (Finset.univ.val.map Fin.castSucc) := by
    refine (Multiset.Nodup.ext (Finset.nodup _) ?_).mpr fun x ↦ ?_
    · rw [Multiset.nodup_cons]
      refine ⟨?_, (Finset.nodup _).map (@Fin.castSucc_injective (n - k))⟩
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg Fin.val hi
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    · simp only [Finset.mem_val, Finset.mem_univ, Multiset.mem_cons, Multiset.mem_map, true_and,
        true_iff]
      exact Fin.lastCases (motive := fun z : Fin (n - k + 1) ↦
        z = Fin.last (n - k) ∨ ∃ i : Fin (n - k), i.castSucc = z)
        (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) x
  rw [huniv_split, Multiset.map_cons, Multiset.map_map]
  have hlast : w (Fin.last (n - k)) = ∑ i ∈ S, P i := by simp [w]
  rw [hlast]
  congr 1
  have hcast : (w ∘ Fin.castSucc) = (P ∘ embR) := by
    ext idx
    simp [w]
  rw [hcast, ← Multiset.map_map]
  congr 1
  refine (Multiset.Nodup.ext ((Finset.nodup _).map embR.injective)
    (Finset.nodup _)).mpr fun i ↦ ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨idx, rfl⟩
    exact R.orderEmbOfFin_mem hR_card idx
  · intro hi
    have hmem_range : i ∈ Set.range embR := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨idx, rfl⟩ := hmem_range
    exact ⟨idx, rfl⟩

/-- If two subsets `S₁, S₂` of `Fin n` induce the same multiset of probabilities under `P`,
`contractProbDist` produces the identical sorted distribution. -/
lemma contractProbDist_eq_of_multiset_eq {n k : ℕ} (P : SortedProbDist n)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hkn : k < n)
    (hms : S₁.val.map P = S₂.val.map P) :
    contractProbDist P S₁ hS₁ hkn = contractProbDist P S₂ hS₂ hkn := by
  have hsum : ∑ i ∈ S₁, P i = ∑ i ∈ S₂, P i := congrArg Multiset.sum hms
  have hrem_ms : (Finset.univ \ S₁).val.map P = (Finset.univ \ S₂).val.map P := by
    have h1 : S₁.val.map P + (Finset.univ \ S₁).val.map P = Finset.univ.val.map P := by
      rw [← Multiset.map_add, ← Finset.disjUnion_val (h := Finset.disjoint_sdiff),
        Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S₁)]
    have h2 : S₂.val.map P + (Finset.univ \ S₂).val.map P = Finset.univ.val.map P := by
      rw [← Multiset.map_add, ← Finset.disjUnion_val (h := Finset.disjoint_sdiff),
        Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S₂)]
    rw [hms] at h1
    exact add_left_cancel (h1.trans h2.symm)
  have htot_ms :
      (Finset.univ.val.map (contractProbDist P S₁ hS₁ hkn) : Multiset ℝ) =
        Finset.univ.val.map (contractProbDist P S₂ hS₂ hkn) := by
    rw [contractProbDist_multiset, contractProbDist_multiset, hsum, hrem_ms]
  have hperm_list : (List.ofFn (contractProbDist P S₁ hS₁ hkn)).Perm
      (List.ofFn (contractProbDist P S₂ hS₂ hkn)) := by
    rw [← Multiset.coe_eq_coe]
    simpa only [Fin.univ_def, List.ofFn_eq_map, Multiset.map_coe] using htot_ms
  have hlist_eq : List.ofFn (contractProbDist P S₁ hS₁ hkn) =
      List.ofFn (contractProbDist P S₂ hS₂ hkn) :=
    hperm_list.eq_of_pairwise (le := fun x y : ℝ ↦ y ≤ x) (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦
        (contractProbDist P S₁ hS₁ hkn).antitone hij.le)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦
        (contractProbDist P S₂ hS₂ hkn).antitone hij.le)
  ext j
  have hget := congrArg (fun l : List ℝ ↦ l.getD j.1 0) hlist_eq
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_true, j.2,
    Option.getD_some] using hget

/-- Index set of leaves of `T` that are children of `u`. -/
def CodeTree.childLeafIndices {D n : ℕ} (T : CodeTree D n) (u : List (Fin D)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ T.leaf i ∈ T.children u)

/-- When every child of `u` is a leaf, `childLeafIndices u` has cardinality
`(T.children u).card`. -/
lemma CodeTree.card_childLeafIndices {D n : ℕ} (T : CodeTree D n) {u : List (Fin D)}
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c) :
    (T.childLeafIndices u).card = (T.children u).card := by
  have himg : (T.childLeafIndices u).image T.leaf = T.children u := by
    ext c
    simp only [childLeafIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hc
      obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp (hall_leaf c hc)
      exact ⟨i, hc, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ T.leaf.injective]

/-- Sum of leaf probabilities over `T.childLeafIndices u` equals `T.nodeProb P u`. -/
lemma CodeTree.sum_childLeafIndices_eq_nodeProb {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u) (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c) :
    ∑ i ∈ T.childLeafIndices u, P i = T.nodeProb P u := by
  rw [T.nodeProb_eq_sum_children P hint]
  refine Finset.sum_nbij T.leaf (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun a _ b _ hab ↦ T.leaf.injective hab) ?_ (fun i _ ↦ (T.nodeProb_leaf P i).symm)
  intro c hc
  obtain ⟨i, rfl⟩ := (T.isLeaf_iff_mem_range).mp (hall_leaf c hc)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩, rfl⟩

/-- Contract the children of an internal node `u` whose children are all leaves of `T` into a
single leaf `u` in `CodeTree D (n - (T.children u).card + 1)`. -/
def CodeTree.contractSiblings {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    (u : List (Fin D)) (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (_hkn : (T.children u).card < n) : CodeTree D (n - (T.children u).card + 1) :=
  let k := (T.children u).card
  let S : Finset (Fin n) := T.childLeafIndices u
  have hS : S.card = k := T.card_childLeafIndices hall_leaf
  let R : Finset (Fin n) := Finset.univ \ S
  have hR_card : R.card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let embR : Fin (n - k) ↪o Fin n := R.orderEmbOfFin hR_card
  let w : Fin (n - k + 1) → ℝ := fun j ↦
    if hj : j.1 < n - k then P (embR ⟨j.1, hj⟩) else ∑ i ∈ S, P i
  let σ : Fin (n - k + 1) ≃ Fin (n - k + 1) := Tuple.sortDesc w
  let c' : Fin (n - k + 1) → List (Fin D) := fun j ↦
    if hj : (σ j).1 < n - k then T.leaf (embR ⟨(σ j).1, hj⟩) else u
  have hc'_pf : IsPrefixFreeCode c' := by
    rw [isPrefixFreeCode_iff_forall_prefix]
    intro j₁ j₂ hpref
    have hnot_R_S : ∀ idx : Fin (n - k), T.leaf (embR idx) ∉ T.children u := by
      intro idx hmem
      have hR : embR idx ∈ R := R.orderEmbOfFin_mem hR_card idx
      rw [Finset.mem_sdiff] at hR
      exact hR.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    by_cases h1 : (σ j₁).1 < n - k <;> by_cases h2 : (σ j₂).1 < n - k
    · simp only [c', h1, h2, ↓reduceDIte] at hpref
      have heq := isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf _ _ hpref
      have hidx : (σ j₁).1 = (σ j₂).1 :=
        congrArg (fun x : Fin (n - k) ↦ x.1) (embR.injective heq)
      exact σ.injective (Fin.ext hidx)
    · simp only [c', h1, h2, ↓reduceDIte] at hpref
      exfalso
      rcases hpref with ⟨t, ht⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        obtain ⟨_, a, ha⟩ := hint
        exact (T.leaf_isLeaf _).2 a (ht ▸ ha)
      | cons a rest =>
        have ha_mem : T.leaf (embR ⟨(σ j₁).1, h1⟩) ++ [a] ∈ T.nodes :=
          T.prefix_closed hint.1 ⟨rest, by simpa [List.append_assoc] using ht⟩
        exact (T.leaf_isLeaf _).2 a ha_mem
    · simp only [c', h1, h2, ↓reduceDIte] at hpref
      exfalso
      rcases hpref with ⟨t, ht⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        obtain ⟨_, a, ha⟩ := hint
        exact (T.leaf_isLeaf _).2 a (ht.symm ▸ ha)
      | cons a rest =>
        have ha_child : u ++ [a] ∈ T.children u :=
          (T.mem_children_iff).mpr
            ⟨T.prefix_closed (T.leaf_isLeaf _).1 ⟨rest, by simpa [List.append_assoc] using ht⟩,
              a, rfl⟩
        have hleaf_ua := hall_leaf (u ++ [a]) ha_child
        cases rest with
        | nil =>
          exact hnot_R_S ⟨(σ j₂).1, h2⟩ (ht ▸ ha_child)
        | cons b rest' =>
          exact hleaf_ua.2 b (T.prefix_closed (T.leaf_isLeaf _).1
            ⟨rest', by simpa [List.append_assoc] using ht⟩)
    · have hσ1 : (σ j₁).1 = n - k := by omega
      have hσ2 : (σ j₂).1 = n - k := by omega
      exact σ.injective (Fin.ext (hσ1.trans hσ2.symm))
  CodeTree.ofPrefixFreeCode (by omega) c' hc'_pf

/-- Explicit leaf formula for `T.contractSiblings`. -/
lemma CodeTree.contractSiblings_leaf {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hkn : (T.children u).card < n) (j : Fin (n - (T.children u).card + 1)) :
    (T.contractSiblings P u hint hall_leaf hkn).leaf j =
      let k := (T.children u).card
      let S : Finset (Fin n) := T.childLeafIndices u
      have hS : S.card = k := T.card_childLeafIndices hall_leaf
      let R : Finset (Fin n) := Finset.univ \ S
      have hR_card : R.card = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hS]
      let embR : Fin (n - k) ↪o Fin n := R.orderEmbOfFin hR_card
      let w : Fin (n - k + 1) → ℝ := fun j' ↦
        if hj : j'.1 < n - k then P (embR ⟨j'.1, hj⟩) else ∑ i ∈ S, P i
      let σ : Fin (n - k + 1) ≃ Fin (n - k + 1) := Tuple.sortDesc w
      if hj : (σ j).1 < n - k then T.leaf (embR ⟨(σ j).1, hj⟩) else u := rfl

/-- Node membership characterization for `T.contractSiblings`. -/
lemma CodeTree.mem_contractSiblings_nodes {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hkn : (T.children u).card < n) (v : List (Fin D)) :
    v ∈ (T.contractSiblings P u hint hall_leaf hkn).nodes ↔ v ∈ T.nodes ∧ v ∉ T.children u := by
  rw [CodeTree.contractSiblings, CodeTree.mem_ofPrefixFreeCode_nodes]
  let k := (T.children u).card
  let S : Finset (Fin n) := T.childLeafIndices u
  have hS : S.card = k := T.card_childLeafIndices hall_leaf
  let R : Finset (Fin n) := Finset.univ \ S
  have hR_card : R.card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let embR : Fin (n - k) ↪o Fin n := R.orderEmbOfFin hR_card
  let w : Fin (n - k + 1) → ℝ := fun j ↦
    if hj : j.1 < n - k then P (embR ⟨j.1, hj⟩) else ∑ i ∈ S, P i
  let σ : Fin (n - k + 1) ≃ Fin (n - k + 1) := Tuple.sortDesc w
  constructor
  · rintro ⟨j, hpref⟩
    change v <+: (if hj : (σ j).1 < n - k then T.leaf (embR ⟨(σ j).1, hj⟩) else u) at hpref
    split_ifs at hpref with hj
    · refine ⟨T.prefix_closed (T.leaf_isLeaf _).1 hpref, fun hv_ch ↦ ?_⟩
      have hleaf_v := hall_leaf v hv_ch
      rcases hpref with ⟨t, ht⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        subst ht
        have hR : embR ⟨(σ j).1, hj⟩ ∈ R := R.orderEmbOfFin_mem hR_card _
        rw [Finset.mem_sdiff] at hR
        exact hR.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ch⟩)
      | cons a rest =>
        exact hleaf_v.2 a (T.prefix_closed (T.leaf_isLeaf _).1
          ⟨rest, by simpa [List.append_assoc] using ht⟩)
    · refine ⟨T.prefix_closed hint.1 hpref, fun hv_ch ↦ ?_⟩
      obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp hv_ch
      have hlen := hpref.length_le
      have hlen2 := congrArg List.length ha
      simp at hlen2
      omega
  · rintro ⟨hv_mem, hv_not_ch⟩
    obtain ⟨i, hi_pref⟩ := T.exists_leaf_prefix hv_mem
    by_cases hiS : i ∈ S
    · have hleaf_ch : T.leaf i ∈ T.children u := (Finset.mem_filter.mp hiS).2
      obtain ⟨_, a, ha⟩ := (T.mem_children_iff).mp hleaf_ch
      rw [← ha] at hi_pref
      rcases List.prefix_or_prefix_of_prefix hi_pref (List.prefix_append u [a]) with h | h
      · refine ⟨σ.symm (Fin.last (n - k)), ?_⟩
        change v <+: (if hj : (σ (σ.symm (Fin.last (n - k)))).1 < n - k then
          T.leaf (embR ⟨(σ (σ.symm (Fin.last (n - k)))).1, hj⟩) else u)
        simp only [Equiv.apply_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        exact h
      · obtain ⟨t, ht⟩ := h
        cases t with
        | nil =>
          rw [List.append_nil] at ht
          subst ht
          refine ⟨σ.symm (Fin.last (n - k)), ?_⟩
          change u <+: (if hj : (σ (σ.symm (Fin.last (n - k)))).1 < n - k then
            T.leaf (embR ⟨(σ (σ.symm (Fin.last (n - k)))).1, hj⟩) else u)
          simp only [Equiv.apply_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          exact List.prefix_refl u
        | cons b rest =>
          exfalso
          have hb_child : u ++ [b] ∈ T.children u :=
            (T.mem_children_iff).mpr
              ⟨T.prefix_closed hv_mem ⟨rest, by simpa [List.append_assoc] using ht⟩, b, rfl⟩
          have hleaf_ub := hall_leaf (u ++ [b]) hb_child
          cases rest with
          | nil =>
            subst ht
            exact hv_not_ch hb_child
          | cons c rest' =>
            exact hleaf_ub.2 c (T.prefix_closed hv_mem
              ⟨rest', by simpa [List.append_assoc] using ht⟩)
    · have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
      have hmem_range : i ∈ Set.range embR := by
        rw [Finset.range_orderEmbOfFin]
        exact hiR
      obtain ⟨idx, rfl⟩ := hmem_range
      refine ⟨σ.symm idx.castSucc, ?_⟩
      change v <+: (if hj : (σ (σ.symm idx.castSucc)).1 < n - k then
        T.leaf (embR ⟨(σ (σ.symm idx.castSucc)).1, hj⟩) else u)
      simp only [Equiv.apply_symm_apply, Fin.val_castSucc, idx.2, ↓reduceDIte]
      exact hi_pref

/-- Internal-node characterization for `T.contractSiblings`. -/
lemma CodeTree.isInternal_contractSiblings {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hkn : (T.children u).card < n) (v : List (Fin D)) :
    (T.contractSiblings P u hint hall_leaf hkn).isInternal v ↔ T.isInternal v ∧ v ≠ u := by
  simp only [CodeTree.isInternal_iff, T.mem_contractSiblings_nodes P hint hall_leaf hkn]
  constructor
  · rintro ⟨⟨hv_mem, _⟩, a, hva_mem, hva_not⟩
    refine ⟨⟨hv_mem, a, hva_mem⟩, fun hvu ↦ ?_⟩
    subst hvu
    exact hva_not ((T.mem_children_iff).mpr ⟨hva_mem, a, rfl⟩)
  · rintro ⟨⟨hv_mem, a, hva_mem⟩, hne⟩
    have hv_not_ch : v ∉ T.children u := fun hv_ch ↦ (hall_leaf v hv_ch).2 a hva_mem
    have hva_not_ch : v ++ [a] ∉ T.children u := by
      intro hva_ch
      obtain ⟨_, b, hb⟩ := (T.mem_children_iff).mp hva_ch
      have hdrop : (v ++ [a]).dropLast = (u ++ [b]).dropLast := (congrArg List.dropLast hb).symm
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil] at hdrop
      exact hne hdrop
    exact ⟨⟨hv_mem, hv_not_ch⟩, a, hva_mem, hva_not_ch⟩

/-- `T.contractSiblings` preserves the child set of every node `v ≠ u`. -/
lemma CodeTree.children_contractSiblings_of_ne {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hkn : (T.children u).card < n) {v : List (Fin D)} (hv_ne : v ≠ u) :
    (T.contractSiblings P u hint hall_leaf hkn).children v = T.children v := by
  ext w
  simp only [CodeTree.mem_children_iff, T.mem_contractSiblings_nodes P hint hall_leaf hkn]
  constructor
  · rintro ⟨⟨hw_mem, _⟩, h⟩; exact ⟨hw_mem, h⟩
  · rintro ⟨hw_mem, a, rfl⟩
    refine ⟨⟨hw_mem, fun hw_ch ↦ ?_⟩, a, rfl⟩
    obtain ⟨_, b, hb⟩ := hw_ch
    have hdrop : (v ++ [a]).dropLast = (u ++ [b]).dropLast := (congrArg List.dropLast hb).symm
    simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.append_nil] at hdrop
    exact hv_ne hdrop

/-- Contraction preserves `nodeProb P v` at every surviving node `v`. -/
lemma CodeTree.nodeProb_contractSiblings {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hkn : (T.children u).card < n) {v : List (Fin D)}
    (hv : v ∈ (T.contractSiblings P u hint hall_leaf hkn).nodes) :
    (T.contractSiblings P u hint hall_leaf hkn).nodeProb
      (contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf) hkn) v =
      T.nodeProb P v := by
  let T' := T.contractSiblings P u hint hall_leaf hkn
  let P' := contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf) hkn
  have hleaf_case : ∀ j : Fin (n - (T.children u).card + 1),
      T'.nodeProb P' (T'.leaf j) = T.nodeProb P (T'.leaf j) := by
    intro j
    rw [T'.nodeProb_leaf]
    have hj_eq := T.contractSiblings_leaf P hint hall_leaf hkn j
    change T'.leaf j = _ at hj_eq
    rw [hj_eq]
    dsimp only
    split_ifs with hσ
    · rw [T.nodeProb_leaf, contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
      dsimp only [Function.comp_apply]
      simp [hσ]
    · rw [← T.sum_childLeafIndices_eq_nodeProb P hint hall_leaf, contractProbDist_apply,
        TauCeti.decSort_eq_comp_sortDesc]
      dsimp only [Function.comp_apply]
      simp [hσ]
  have hd : ∀ (d : ℕ) (w : List (Fin D)), w ∈ T'.nodes → T'.maxLevel - w.length ≤ d →
      T'.nodeProb P' w = T.nodeProb P w := by
    intro d
    induction d with
    | zero =>
      intro w hw hle
      have hw_max : w.length = T'.maxLevel := by
        have := T'.length_le_maxLevel hw
        omega
      obtain ⟨j, hj⟩ := (T'.isLeaf_iff_mem_range).mp (T'.isLeaf_of_length_eq_maxLevel hw hw_max)
      rw [← hj]
      exact hleaf_case j
    | succ d ih =>
      intro w hw hle
      rcases T'.isLeaf_xor_isInternal hw with ⟨hw_leaf, _⟩ | ⟨hw_int, _⟩
      · obtain ⟨j, hj⟩ := (T'.isLeaf_iff_mem_range).mp hw_leaf
        rw [← hj]
        exact hleaf_case j
      · have hw_int' : (T.contractSiblings P u hint hall_leaf hkn).isInternal w := hw_int
        obtain ⟨hw_int_T, hw_ne_u⟩ :=
          (T.isInternal_contractSiblings P hint hall_leaf hkn w).mp hw_int'
        rw [T'.nodeProb_eq_sum_children P' hw_int, T.nodeProb_eq_sum_children P hw_int_T]
        have hch_eq : T'.children w = T.children w :=
          T.children_contractSiblings_of_ne P hint hall_leaf hkn hw_ne_u
        rw [hch_eq]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc' : c ∈ T'.children w := hch_eq ▸ hc
        obtain ⟨hc_mem, a, rfl⟩ := (T'.mem_children_iff).mp hc'
        exact ih (w ++ [a]) hc_mem
          (by simp only [List.length_append, List.length_singleton]; omega)
  exact hd T'.maxLevel v hv (Nat.sub_le _ _)

/-- Exact expected-length reduction under leaf-sibling contraction:
$L(T) = L(T') + p(u)$. -/
theorem CodeTree.expectedLength_contractSiblings {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n)
    {u : List (Fin D)} (hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    (hkn : (T.children u).card < n) :
    T.expectedLength P =
      (T.contractSiblings P u hint hall_leaf hkn).expectedLength
        (contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf) hkn) +
        T.nodeProb P u := by
  classical
  let T' := T.contractSiblings P u hint hall_leaf hkn
  let P' := contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf) hkn
  rw [T.expectedLength_eq_sum_internal P, T'.expectedLength_eq_sum_internal P']
  let intT := T.nodes.filter (fun v ↦ T.isInternal v)
  let intT' := T'.nodes.filter (fun v ↦ T'.isInternal v)
  change ∑ v ∈ intT, T.nodeProb P v = ∑ v ∈ intT', T'.nodeProb P' v + T.nodeProb P u
  have hint_split : intT = insert u intT' := by
    ext v
    simp only [intT, intT', Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨_, hv_int⟩
      by_cases hvu : v = u
      · exact Or.inl hvu
      · have hv_int' : T'.isInternal v :=
          (T.isInternal_contractSiblings P hint hall_leaf hkn v).mpr ⟨hv_int, hvu⟩
        exact Or.inr ⟨hv_int'.1, hv_int'⟩
    · rintro (rfl | ⟨_, hv_int'⟩)
      · exact ⟨hint.1, hint⟩
      · have hv_int := ((T.isInternal_contractSiblings P hint hall_leaf hkn v).mp hv_int').1
        exact ⟨hv_int.1, hv_int⟩
  have hu_not_intT' : u ∉ intT' := by
    simp only [intT', Finset.mem_filter, not_and]
    intro _ hu_int'
    exact ((T.isInternal_contractSiblings P hint hall_leaf hkn u).mp hu_int').2 rfl
  rw [hint_split, Finset.sum_insert hu_not_intT', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_mem : v ∈ T'.nodes := (Finset.mem_filter.mp hv).1
  exact (T.nodeProb_contractSiblings P hint hall_leaf hkn hv_mem).symm

end Papers.arxiv_1903_03755
