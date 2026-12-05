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

public import Papers.arxiv_1903_03755.HuffmanTheorem1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction of Huffman Trees and `WTree` Relabeling

This module establishes the `WTree` relabeling/expansion operations (`relabelWTree` and
`expandWTree`), the structural trace invariants (`IsHuffmanTrace.nodup` and
`isHuffmanTrace_first_invariant`), and the contraction theorem for Huffman trees
(`exists_contracted_huffmanTree`): any Huffman tree `T` for a probability distribution `P`
with `2 ≤ D < n` possesses an internal node `u` whose children are `huffmanFirstMergeSize D n`
leaves carrying the lowest probabilities of `P`, and contracting those children yields a Huffman
tree for `contractProbDist`.

## Main declarations

- `Papers.arxiv_1903_03755.relabelWTree`: relabel a `WTree` by collapsing a designated
  first-merged subtree `τ₀` into a single leaf.
- `Papers.arxiv_1903_03755.expandWTree`: inverse operation expanding a contracted leaf back
  into `τ₀`.
- `Papers.arxiv_1903_03755.isHuffmanTrace_first_invariant`: every non-initial Huffman trace
  preserves the first-merged subtree `τ₀` and `WTree.ValidAbove`.
- `Papers.arxiv_1903_03755.exists_contracted_huffmanTree`: contracting the lowest leaf-sibling
  set of a Huffman tree yields a Huffman tree for the contracted distribution.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 2.1: inductive contraction of Huffman trees used in
  the proof of Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Uniqueness of realized node and `WTree` subtrees -/

/-- A `WTree` realizes at most one node in a `CodeTree`. -/
lemma WTree.Realizes.unique_node {D n : ℕ} {T : CodeTree D n} {τ : WTree n}
    {v₁ v₂ : List (Fin D)} (h₁ : τ.Realizes T v₁) (h₂ : τ.Realizes T v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | leaf i _ =>
    cases h₂
    rfl
  | node w cs v₁ _ hint₁ e₁ _ ih =>
    cases h₂ with
    | node _ _ v₂ _ _ e₂ he₂ =>
      obtain ⟨_, a, ha⟩ := hint₁
      have ha_ch : v₁ ++ [a] ∈ T.children v₁ := (T.mem_children_iff).mpr ⟨ha, a, rfl⟩
      let idx := e₁.symm ⟨v₁ ++ [a], ha_ch⟩
      have hidx1 : (e₁ idx).1 = v₁ ++ [a] := by simp [idx]
      have hchild_eq := ih idx (he₂ idx)
      obtain ⟨_, b, hb⟩ := (T.mem_children_iff).mp (e₂ idx).2
      have hdrop : (v₁ ++ [a]).dropLast = (v₂ ++ [b]).dropLast := by
        rw [← hidx1, hchild_eq, ← hb]
      simpa using hdrop

/-- Node count of a `WTree n`. -/
def WTree.nodeCount {n : ℕ} : WTree n → ℕ
  | .leaf _ _ => 1
  | .node _ cs => 1 + (cs.map WTree.nodeCount).sum

/-- Strict subtree relation on `WTree n`. -/
inductive WTree.Subtree {n : ℕ} : WTree n → WTree n → Prop
  | child {w : ℝ} {cs : List (WTree n)} {c : WTree n} (hc : c ∈ cs) :
      WTree.Subtree c (.node w cs)
  | trans {t₁ t₂ t₃ : WTree n} (h₁ : WTree.Subtree t₁ t₂) (h₂ : WTree.Subtree t₂ t₃) :
      WTree.Subtree t₁ t₃

/-- Every strict subtree of a `WTree` is distinct from the ambient tree. -/
lemma WTree.Subtree.ne {n : ℕ} {t₁ t₂ : WTree n} (h : WTree.Subtree t₁ t₂) : t₁ ≠ t₂ := by
  have hsz : ∀ {a b : WTree n}, WTree.Subtree a b → a.nodeCount < b.nodeCount := by
    intro a b hab
    induction hab with
    | @child w cs c hc =>
      simp only [WTree.nodeCount]
      have hle : c.nodeCount ≤ (cs.map WTree.nodeCount).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hc)
      omega
    | trans _ _ ih₁ ih₂ => omega
  intro heq
  subst heq
  have := hsz h
  omega

/-- Any strict subtree of `.node w cs` equals or is a strict subtree of some child in `cs`. -/
lemma WTree.Subtree.exists_child_subtree {n : ℕ} {a : WTree n} {w : ℝ} {cs : List (WTree n)}
    (h : WTree.Subtree a (.node w cs)) :
    ∃ c ∈ cs, a = c ∨ WTree.Subtree a c := by
  generalize ht : WTree.node w cs = t at h
  induction h generalizing w cs with
  | child hc =>
    injection ht with _ hcs
    subst hcs
    exact ⟨_, hc, Or.inl rfl⟩
  | trans h₁ h₂ _ ih₂ =>
    obtain ⟨c, hc, h_eq | hsub⟩ := ih₂ ht
    · exact ⟨c, hc, Or.inr (h_eq ▸ h₁)⟩
    · exact ⟨c, hc, Or.inr (h₁.trans hsub)⟩

/-- Every forest along an `IsHuffmanTrace` is duplicate-free. -/
lemma IsHuffmanTrace.nodup {D n : ℕ} (hD : 2 ≤ D) {P : SortedProbDist n}
    {F : List (WTree n)} {trace : List (WTree n × List (WTree n))}
    (htr : IsHuffmanTrace D P F trace) : F.Nodup := by
  have hnot_sub_leaf : ∀ {t : WTree n} {i : Fin n} {w : ℝ},
      ¬ WTree.Subtree t (WTree.leaf i w) := by
    intro t i w hs
    generalize hleaf_def : WTree.leaf i w = t_l at hs
    induction hs with
    | child _ => cases hleaf_def
    | trans _ _ _ ih2 => exact ih2 hleaf_def
  suffices h : F.Nodup ∧ ∀ t₁ ∈ F, ∀ t₂ ∈ F, ¬ WTree.Subtree t₁ t₂ from h.1
  induction htr with
  | init =>
    refine ⟨(List.nodup_ofFn (f := fun i : Fin n ↦ WTree.leaf i (P i))).mpr
      fun a b h ↦ by injection h, ?_⟩
    intro t₁ _ t₂ ht₂
    rw [List.mem_ofFn] at ht₂
    obtain ⟨i, rfl⟩ := ht₂
    exact hnot_sub_leaf
  | @first F₁ chosen rest F₂ hF₁ hperm _ _ hF₂ =>
    have hnd_all : (chosen ++ rest).Nodup :=
      hperm.nodup_iff.mp (hF₁.nodup_iff.mpr
        ((List.nodup_ofFn (f := fun i : Fin n ↦ WTree.leaf i (P i))).mpr
          fun a b h ↦ by injection h))
    rw [List.nodup_append] at hnd_all
    have hnot_mem : WTree.node (chosen.map WTree.weight).sum chosen ∉ rest := by
      intro hmem
      have hmem_all := hF₁.mem_iff.mp (hperm.mem_iff.mpr (List.mem_append_right chosen hmem))
      rw [List.mem_ofFn] at hmem_all
      obtain ⟨i, hi_eq⟩ := hmem_all
      cases hi_eq
    refine ⟨hF₂.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot_mem, hnd_all.2.1⟩), ?_⟩
    intro t₁ ht₁ t₂ ht₂ hsub
    rw [hF₂.mem_iff, List.mem_cons] at ht₁ ht₂
    rcases ht₂ with rfl | ht₂_r
    · rcases ht₁ with h_eq | ht₁_r
      · exact hsub.ne h_eq
      · obtain ⟨c, hc, hrel_c⟩ := hsub.exists_child_subtree
        have hc_all := hF₁.mem_iff.mp (hperm.mem_iff.mpr (List.mem_append_left rest hc))
        rw [List.mem_ofFn] at hc_all
        obtain ⟨i, rfl⟩ := hc_all
        rcases hrel_c with rfl | hsub2
        · exact hnd_all.2.2 _ hc _ ht₁_r rfl
        · exact hnot_sub_leaf hsub2
    · have ht₂_all := hF₁.mem_iff.mp (hperm.mem_iff.mpr (List.mem_append_right chosen ht₂_r))
      rw [List.mem_ofFn] at ht₂_all
      obtain ⟨i, rfl⟩ := ht₂_all
      exact hnot_sub_leaf hsub
  | @step F_cur chosen rest F' tr_cur htr_cur _ _ hperm hlen _ hF' ih =>
    obtain ⟨ih_nd, ih_sub⟩ := ih
    have hnd_all : (chosen ++ rest).Nodup := hperm.nodup_iff.mp ih_nd
    rw [List.nodup_append] at hnd_all
    have hnot_mem : WTree.node (chosen.map WTree.weight).sum chosen ∉ rest := by
      intro hmem
      obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_length_pos (by omega : 0 < chosen.length)
      exact ih_sub c₀ (hperm.mem_iff.mpr (List.mem_append_left rest hc₀))
        (WTree.node (chosen.map WTree.weight).sum chosen)
        (hperm.mem_iff.mpr (List.mem_append_right chosen hmem))
        (WTree.Subtree.child hc₀)
    refine ⟨hF'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot_mem, hnd_all.2.1⟩), ?_⟩
    intro t₁ ht₁ t₂ ht₂ hsub
    rw [hF'.mem_iff, List.mem_cons] at ht₁ ht₂
    rcases ht₂ with rfl | ht₂_r
    · rcases ht₁ with h_eq | ht₁_r
      · exact hsub.ne h_eq
      · obtain ⟨c, hc, hrel_c⟩ := hsub.exists_child_subtree
        rcases hrel_c with rfl | hsub2
        · exact hnd_all.2.2 _ hc _ ht₁_r rfl
        · exact ih_sub t₁ (hperm.mem_iff.mpr (List.mem_append_right chosen ht₁_r))
            c (hperm.mem_iff.mpr (List.mem_append_left rest hc)) hsub2
    · rcases ht₁ with rfl | ht₁_r
      · obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_length_pos (by omega : 0 < chosen.length)
        exact ih_sub c₀ (hperm.mem_iff.mpr (List.mem_append_left rest hc₀))
          t₂ (hperm.mem_iff.mpr (List.mem_append_right chosen ht₂_r))
          ((WTree.Subtree.child hc₀).trans hsub)
      · exact ih_sub t₁ (hperm.mem_iff.mpr (List.mem_append_right chosen ht₁_r))
          t₂ (hperm.mem_iff.mpr (List.mem_append_right chosen ht₂_r)) hsub

/-! ### `WTree` relabeling (contraction) and expansion -/

/-- Structural invariant of trees appearing after the first Huffman merge `τ₀`: every subtree is
either `τ₀` itself or built from leaves in `R`. -/
inductive WTree.ValidAbove {n : ℕ} (P : SortedProbDist n) (R : Finset (Fin n)) (τ₀ : WTree n) :
    WTree n → Prop
  | of_τ₀ : WTree.ValidAbove P R τ₀ τ₀
  | leaf {i : Fin n} (hi : i ∈ R) : WTree.ValidAbove P R τ₀ (.leaf i (P i))
  | node {cs : List (WTree n)} (hne : WTree.node (cs.map WTree.weight).sum cs ≠ τ₀)
      (hcs : ∀ c ∈ cs, WTree.ValidAbove P R τ₀ c) :
      WTree.ValidAbove P R τ₀ (.node (cs.map WTree.weight).sum cs)

/-- Relabel a `WTree n` by replacing a designated first-merged subtree `τ₀` with `WTree.leaf j_u`
and mapping remaining leaves `i ∈ R` via `leafOfR`. -/
def relabelWTree {n m : ℕ} (P' : SortedProbDist (n - m + 1))
    (leafOfR : Fin n → Fin (n - m + 1)) (j_u : Fin (n - m + 1))
    (τ₀ : WTree n) : WTree n → WTree (n - m + 1)
  | .leaf i _ => WTree.leaf (leafOfR i) (P' (leafOfR i))
  | .node w cs => by
    classical
    exact if WTree.node w cs = τ₀ then WTree.leaf j_u (P' j_u)
    else
      let cs' := cs.map (relabelWTree P' leafOfR j_u τ₀)
      WTree.node (cs'.map WTree.weight).sum cs'

/-- Evaluation of `relabelWTree` on a leaf. -/
lemma relabelWTree_leaf {n m : ℕ} (P' : SortedProbDist (n - m + 1))
    (leafOfR : Fin n → Fin (n - m + 1)) (j_u : Fin (n - m + 1))
    (τ₀ : WTree n) (i : Fin n) (w : ℝ) :
    relabelWTree P' leafOfR j_u τ₀ (.leaf i w) = WTree.leaf (leafOfR i) (P' (leafOfR i)) := by
  simp [relabelWTree]

/-- Evaluation of `relabelWTree` on the contracted subtree `τ₀`. -/
lemma relabelWTree_of_eq {n m : ℕ} (P' : SortedProbDist (n - m + 1))
    (leafOfR : Fin n → Fin (n - m + 1)) (j_u : Fin (n - m + 1))
    {w : ℝ} {cs : List (WTree n)} :
    relabelWTree P' leafOfR j_u (.node w cs) (.node w cs) = WTree.leaf j_u (P' j_u) := by
  simp [relabelWTree]

/-- Evaluation of `relabelWTree` on an internal node distinct from `τ₀`. -/
lemma relabelWTree_node_of_ne {n m : ℕ} (P' : SortedProbDist (n - m + 1))
    (leafOfR : Fin n → Fin (n - m + 1)) (j_u : Fin (n - m + 1))
    (τ₀ : WTree n) {w : ℝ} {cs : List (WTree n)} (hne : WTree.node w cs ≠ τ₀) :
    relabelWTree P' leafOfR j_u τ₀ (.node w cs) =
      WTree.node ((cs.map (relabelWTree P' leafOfR j_u τ₀)).map WTree.weight).sum
        (cs.map (relabelWTree P' leafOfR j_u τ₀)) := by
  simp [relabelWTree, hne]

/-- `relabelWTree` preserves node weights on `WTree.ValidAbove` subtrees. -/
lemma relabelWTree_weight {n m : ℕ} {P : SortedProbDist n} {P' : SortedProbDist (n - m + 1)}
    {R : Finset (Fin n)} {leafOfR : Fin n → Fin (n - m + 1)}
    (hleafOfR : ∀ i ∈ R, P' (leafOfR i) = P i)
    {j_u : Fin (n - m + 1)} {w₀ : ℝ} {cs₀ : List (WTree n)}
    (hτ₀ : (WTree.node w₀ cs₀).weight = P' j_u)
    {t : WTree n} (hv : WTree.ValidAbove P R (.node w₀ cs₀) t) :
    (relabelWTree P' leafOfR j_u (.node w₀ cs₀) t).weight = t.weight := by
  induction hv with
  | of_τ₀ =>
    rw [relabelWTree_of_eq]
    exact hτ₀.symm
  | leaf hi =>
    rw [relabelWTree_leaf]
    exact hleafOfR _ hi
  | @node cs hne hcs ih =>
    rw [relabelWTree_node_of_ne P' leafOfR j_u _ hne]
    refine congrArg List.sum (List.ext_getElem ?_ ?_)
    · simp
    · intro idx h1 h2
      simp only [List.length_map] at h2
      simp only [List.getElem_map]
      exact ih cs[idx] (List.getElem_mem h2)

/-- `relabelWTree` transfers `WTree.Realizes` to the contracted code tree `T'`. -/
lemma relabelWTree_realizes {D n m : ℕ} {T : CodeTree D n} {T' : CodeTree D (n - m + 1)}
    {P : SortedProbDist n} {P' : SortedProbDist (n - m + 1)}
    {u : List (Fin D)} (_hint : T.isInternal u)
    (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c)
    {R : Finset (Fin n)} (hR_disj : ∀ i ∈ R, T.leaf i ∉ T.children u)
    {leafOfR : Fin n → Fin (n - m + 1)} (hleafOfR : ∀ i ∈ R, T'.leaf (leafOfR i) = T.leaf i)
    {j_u : Fin (n - m + 1)} (hj_u : T'.leaf j_u = u)
    (hint_T' : ∀ v, T'.isInternal v ↔ T.isInternal v ∧ v ≠ u)
    (hch_T' : ∀ v ≠ u, T'.children v = T.children v)
    {w₀ : ℝ} {cs₀ : List (WTree n)} (hτ₀_real : (WTree.node w₀ cs₀).Realizes T u)
    {t : WTree n} (hv : WTree.ValidAbove P R (.node w₀ cs₀) t) {v : List (Fin D)}
    (hr : t.Realizes T v) :
    (relabelWTree P' leafOfR j_u (.node w₀ cs₀) t).Realizes T' v := by
  induction hv generalizing v with
  | of_τ₀ =>
    have hvu : v = u := hr.unique_node hτ₀_real
    subst v
    rw [relabelWTree_of_eq, ← hj_u]
    exact WTree.Realizes.leaf j_u (P' j_u)
  | @leaf i hi =>
    cases hr
    rw [relabelWTree_leaf, ← hleafOfR i hi]
    exact WTree.Realizes.leaf (leafOfR i) (P' (leafOfR i))
  | @node cs hne hcs ih =>
    cases hr with
    | node _ _ v hv_T hint_T e he =>
      rw [relabelWTree_node_of_ne P' leafOfR j_u _ hne]
      have hvu : v ≠ u := by
        intro hvu
        subst v
        obtain ⟨_, a, ha⟩ := hint_T
        have ha_ch : u ++ [a] ∈ T.children u := (T.mem_children_iff).mpr ⟨ha, a, rfl⟩
        let idx := e.symm ⟨u ++ [a], ha_ch⟩
        have hidx_eq : (e idx).1 = u ++ [a] := by simp [idx]
        have hc_va := hcs (cs.get idx) (List.get_mem cs idx)
        have hc_real := he idx
        rw [hidx_eq] at hc_real
        generalize hcs_idx : cs.get idx = c_sub at hc_va hc_real
        cases hc_va with
        | of_τ₀ =>
          have hlen := congrArg List.length (hc_real.unique_node hτ₀_real)
          simp at hlen
        | @leaf i' hi' =>
          have hleaf_eq : T.leaf i' = u ++ [a] := by
            generalize hv_eq : u ++ [a] = v' at hc_real
            cases hc_real
            rfl
          exact hR_disj i' hi' (hleaf_eq ▸ ha_ch)
        | node _ _ =>
          cases hc_real with
          | node _ _ _ _ hint_ua _ _ =>
            obtain ⟨_, b, hb⟩ := hint_ua
            exact (hall_leaf (u ++ [a]) ha_ch).2 b hb
      have hv_int_T' : T'.isInternal v := (hint_T' v).mpr ⟨hint_T, hvu⟩
      have hch_eq : T'.children v = T.children v := hch_T' v hvu
      let e' : Fin (cs.map (relabelWTree P' leafOfR j_u (.node w₀ cs₀))).length ≃ T'.children v :=
        (Fin.castOrderIso (List.length_map _)).toEquiv.trans
          (e.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hch_eq]))
      refine WTree.Realizes.node _ _ v hv_int_T'.1 hv_int_T' e' fun idx ↦ ?_
      have hget : (cs.map (relabelWTree P' leafOfR j_u (.node w₀ cs₀))).get idx =
          relabelWTree P' leafOfR j_u (.node w₀ cs₀)
            (cs.get ⟨idx.1, by
              have := idx.2
              simp only [List.length_map] at this
              exact this⟩) := by
        simp
      rw [hget]
      exact ih _ (List.get_mem cs _) (he _)

/-- Expand a `WTree (n - m + 1)` by replacing `WTree.leaf j_u` with `τ₀` and mapping remaining
leaves `j ≠ j_u` via `rOfLeaf`. -/
def expandWTree {n m : ℕ} (P : SortedProbDist n)
    (rOfLeaf : Fin (n - m + 1) → Fin n) (j_u : Fin (n - m + 1))
    (τ₀ : WTree n) : WTree (n - m + 1) → WTree n
  | .leaf j _ => by
    classical
    exact if j = j_u then τ₀ else WTree.leaf (rOfLeaf j) (P (rOfLeaf j))
  | .node _ cs =>
    let cs' := cs.map (expandWTree P rOfLeaf j_u τ₀)
    WTree.node (cs'.map WTree.weight).sum cs'

/-- Evaluation of `expandWTree` on a leaf. -/
lemma expandWTree_leaf {n m : ℕ} (P : SortedProbDist n)
    (rOfLeaf : Fin (n - m + 1) → Fin n) (j_u : Fin (n - m + 1))
    (τ₀ : WTree n) (j : Fin (n - m + 1)) (w : ℝ) :
    expandWTree P rOfLeaf j_u τ₀ (.leaf j w) =
      if j = j_u then τ₀ else WTree.leaf (rOfLeaf j) (P (rOfLeaf j)) := by
  simp [expandWTree]

/-- Evaluation of `expandWTree` on an internal node. -/
lemma expandWTree_node {n m : ℕ} (P : SortedProbDist n)
    (rOfLeaf : Fin (n - m + 1) → Fin n) (j_u : Fin (n - m + 1))
    (τ₀ : WTree n) (w : ℝ) (cs : List (WTree (n - m + 1))) :
    expandWTree P rOfLeaf j_u τ₀ (.node w cs) =
      WTree.node ((cs.map (expandWTree P rOfLeaf j_u τ₀)).map WTree.weight).sum
        (cs.map (expandWTree P rOfLeaf j_u τ₀)) := by
  simp [expandWTree]

/-- `expandWTree` preserves node weights when weights agree off `j_u`. -/
lemma expandWTree_weight {n m : ℕ} {P : SortedProbDist n} {P' : SortedProbDist (n - m + 1)}
    {j_u : Fin (n - m + 1)} {rOfLeaf : Fin (n - m + 1) → Fin n}
    (hrOfLeaf : ∀ j ≠ j_u, P (rOfLeaf j) = P' j)
    {τ₀ : WTree n} (hτ₀ : τ₀.weight = P' j_u)
    {t : WTree (n - m + 1)} (hw : t.ValidWeights P') :
    (expandWTree P rOfLeaf j_u τ₀ t).weight = t.weight := by
  induction hw with
  | leaf j =>
    rw [expandWTree]
    split_ifs with hj
    · subst hj; exact hτ₀
    · exact hrOfLeaf j hj
  | node cs hcs ih =>
    rw [expandWTree]
    refine congrArg List.sum (List.ext_getElem ?_ ?_)
    · simp
    · intro idx h1 h2
      simp only [List.length_map] at h2
      simp only [List.getElem_map]
      exact ih cs[idx] (List.getElem_mem h2)

/-- `expandWTree` lifts `WTree.Realizes` from the contracted tree `T'` back to `T`. -/
lemma expandWTree_realizes {D n m : ℕ} {T : CodeTree D n} {T' : CodeTree D (n - m + 1)}
    {P : SortedProbDist n} {P' : SortedProbDist (n - m + 1)}
    {u : List (Fin D)} {j_u : Fin (n - m + 1)}
    {rOfLeaf : Fin (n - m + 1) → Fin n} (hrOfLeaf : ∀ j ≠ j_u, T'.leaf j = T.leaf (rOfLeaf j))
    (hj_u : T'.leaf j_u = u)
    (hint_T' : ∀ v, T'.isInternal v ↔ T.isInternal v ∧ v ≠ u)
    (hch_T' : ∀ v ≠ u, T'.children v = T.children v)
    {τ₀ : WTree n} (hτ₀_real : τ₀.Realizes T u)
    {t : WTree (n - m + 1)} (hw : t.ValidWeights P') {v : List (Fin D)}
    (hr : t.Realizes T' v) :
    (expandWTree P rOfLeaf j_u τ₀ t).Realizes T v := by
  induction hw generalizing v with
  | leaf j =>
    cases hr
    rw [expandWTree]
    split_ifs with hj
    · subst hj; rw [hj_u]; exact hτ₀_real
    · rw [hrOfLeaf j hj]; exact WTree.Realizes.leaf (rOfLeaf j) (P (rOfLeaf j))
  | node cs hcs ih =>
    cases hr with
    | node _ _ v hv_T' hint_T'v e he =>
      rw [expandWTree]
      obtain ⟨hint_T, hvu⟩ := (hint_T' v).mp hint_T'v
      have hch_eq : T'.children v = T.children v := hch_T' v hvu
      let e' : Fin (cs.map (expandWTree P rOfLeaf j_u τ₀)).length ≃ T.children v :=
        (Fin.castOrderIso (List.length_map _)).toEquiv.trans
          (e.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hch_eq.symm]))
      refine WTree.Realizes.node _ _ v hint_T.1 hint_T e' fun idx ↦ ?_
      have hidx_lt : idx.1 < cs.length := by
        have := idx.2
        simp only [List.length_map] at this
        exact this
      have hget : (cs.map (expandWTree P rOfLeaf j_u τ₀)).get idx =
          expandWTree P rOfLeaf j_u τ₀ (cs.get ⟨idx.1, hidx_lt⟩) := by
        simp
      rw [hget]
      exact ih _ (List.get_mem cs _) (he ⟨idx.1, hidx_lt⟩)

/-! ### Trace base-merge extraction -/

/-- Every non-initial `IsHuffmanTrace` (`F.length < n`) preserves the first-merged subtree `τ₀`
and `ValidAbove` invariant across all trees in `F`. -/
lemma isHuffmanTrace_first_invariant {D n : ℕ} (hD : 2 ≤ D) (_hn : 2 ≤ n)
    {P : SortedProbDist n} {F : List (WTree n)} {trace : List (WTree n × List (WTree n))}
    (htr : IsHuffmanTrace D P F trace) (hlt : F.length < n) :
    ∃ (chosen₀ rest₀ : List (WTree n)),
      (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)).Perm (chosen₀ ++ rest₀) ∧
      chosen₀.length = huffmanFirstMergeSize D n ∧
      (∀ t₁ ∈ chosen₀, ∀ t₂ ∈ rest₀, t₁.weight ≤ t₂.weight) ∧
      let τ₀ := WTree.node (chosen₀.map WTree.weight).sum chosen₀
      (∀ t ∈ F, WTree.ValidAbove P
        (by classical exact Finset.univ.filter (fun i : Fin n ↦ WTree.leaf i (P i) ∈ rest₀))
        τ₀ t) ∧
      (∃ t ∈ F, τ₀ = t ∨ WTree.Subtree τ₀ t) := by
  classical
  induction htr with
  | init => simp at hlt
  | @first F₁ chosen₀ rest₀ F₂ hF₁ hperm₀ hlen₀ hle₀ hF₂ =>
    have hperm_all : (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)).Perm (chosen₀ ++ rest₀) :=
      hF₁.symm.trans hperm₀
    let R₀ := Finset.univ.filter (fun i : Fin n ↦ WTree.leaf i (P i) ∈ rest₀)
    let τ₀ := WTree.node (chosen₀.map WTree.weight).sum chosen₀
    refine ⟨chosen₀, rest₀, hperm_all, hlen₀, hle₀, ?_, ?_⟩
    · intro t ht
      rw [hF₂.mem_iff, List.mem_cons] at ht
      rcases ht with rfl | ht_rest
      · exact WTree.ValidAbove.of_τ₀
      · have hmem_all := hperm_all.mem_iff.mpr (List.mem_append_right chosen₀ ht_rest)
        rw [List.mem_ofFn] at hmem_all
        obtain ⟨i, rfl⟩ := hmem_all
        exact WTree.ValidAbove.leaf (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_rest⟩)
    · exact ⟨τ₀, hF₂.mem_iff.mpr (List.mem_cons_self ..), Or.inl rfl⟩
  | @step F_cur chosen rest F' tr_cur htr_cur hnotInit' hgt' hperm' hlen' hle' hF' ih =>
    obtain ⟨chosen₀, rest₀, hperm_all, hlen₀, hle₀, hva_cur, hsub_cur⟩ := ih hnotInit'
    let R₀ := Finset.univ.filter (fun i : Fin n ↦ WTree.leaf i (P i) ∈ rest₀)
    let τ₀ := WTree.node (chosen₀.map WTree.weight).sum chosen₀
    refine ⟨chosen₀, rest₀, hperm_all, hlen₀, hle₀, ?_, ?_⟩
    · intro t ht
      rw [hF'.mem_iff, List.mem_cons] at ht
      rcases ht with rfl | ht_rest
      · have hcs_va : ∀ c ∈ chosen, WTree.ValidAbove P R₀ τ₀ c := fun c hc ↦
          hva_cur c (hperm'.mem_iff.mpr (List.mem_append_left rest hc))
        refine WTree.ValidAbove.node ?_ hcs_va
        intro heq
        have hcs_eq : chosen = chosen₀ := by injection heq
        subst hcs_eq
        have hnodup_all : (chosen ++ rest₀).Nodup :=
          hperm_all.nodup_iff.mp (List.nodup_ofFn.mpr fun a b h ↦ by injection h)
        rw [List.nodup_append] at hnodup_all
        have hm_pos : 0 < chosen.length := by
          have := two_le_huffmanFirstMergeSize D n; omega
        obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_length_pos hm_pos
        have hc₀_cur : c₀ ∈ F_cur := hperm'.mem_iff.mpr (List.mem_append_left rest hc₀)
        cases hva_cur c₀ hc₀_cur with
        | of_τ₀ =>
          have hmem_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hc₀)
          rw [List.mem_ofFn] at hmem_all
          obtain ⟨i, hi_eq⟩ := hmem_all
          cases hi_eq
        | @leaf i hi =>
          rw [Finset.mem_filter] at hi
          exact hnodup_all.2.2 _ hc₀ _ hi.2 rfl
        | node _ _ =>
          have hmem_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hc₀)
          rw [List.mem_ofFn] at hmem_all
          obtain ⟨i, hi_eq⟩ := hmem_all
          cases hi_eq
      · exact hva_cur t (hperm'.mem_iff.mpr (List.mem_append_right chosen ht_rest))
    · obtain ⟨t₀, ht₀_mem, ht₀_rel⟩ := hsub_cur
      have ht₀_split := hperm'.mem_iff.mp ht₀_mem
      rw [List.mem_append] at ht₀_split
      rcases ht₀_split with ht₀_ch | ht₀_rest
      · refine ⟨WTree.node (chosen.map WTree.weight).sum chosen,
          hF'.mem_iff.mpr (List.mem_cons_self ..), Or.inr ?_⟩
        rcases ht₀_rel with rfl | hsub
        · exact WTree.Subtree.child ht₀_ch
        · exact WTree.Subtree.trans hsub (WTree.Subtree.child ht₀_ch)
      · exact ⟨t₀, hF'.mem_iff.mpr (List.mem_cons_of_mem _ ht₀_rest), ht₀_rel⟩

/-! ### Contraction and expansion of Huffman trees -/

/-- Contracting the first-merged leaf-sibling set of a Huffman tree `T` for `P` (`2 ≤ D < n`)
yields a Huffman tree for the contracted distribution `contractProbDist`. -/
lemma exists_contracted_huffmanTree {D n : ℕ} (hD : 2 ≤ D) (hDn : D < n)
    {P : SortedProbDist n} {T : CodeTree D n} (hh : IsHuffmanTree T P) :
    ∃ (u : List (Fin D)) (hint : T.isInternal u)
      (hall_leaf : ∀ c ∈ T.children u, T.isLeaf c) (hkn : (T.children u).card < n),
      (T.children u).card = huffmanFirstMergeSize D n ∧
      T.nodeProb P u =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P i ∧
      IsHuffmanTree (T.contractSiblings P u hint hall_leaf hkn)
        (contractProbDist P (T.childLeafIndices u) (T.card_childLeafIndices hall_leaf) hkn) := by
  classical
  have hn : 2 ≤ n := by omega
  obtain ⟨τ, hF, hreal⟩ := hh
  obtain ⟨trace, htr⟩ := isHuffmanForest_exists_trace hF
  obtain ⟨chosen₀, rest₀, hperm_all, hlen₀, hle₀, hva_τ, hsub_τ⟩ :=
    isHuffmanTrace_first_invariant hD hn htr (by simp; omega)
  let R₀ := Finset.univ.filter (fun i : Fin n ↦ WTree.leaf i (P i) ∈ rest₀)
  let τ₀ := WTree.node (chosen₀.map WTree.weight).sum chosen₀
  have hva_top : WTree.ValidAbove P R₀ τ₀ τ := hva_τ τ (List.mem_singleton.mpr rfl)
  obtain ⟨t₀, ht₀_mem, ht₀_rel⟩ := hsub_τ
  rw [List.mem_singleton] at ht₀_mem
  subst ht₀_mem
  -- Locate the node `u` in `T` realized by `τ₀`
  have hex_u : ∃ u : List (Fin D), τ₀.Realizes T u := by
    have haux : ∀ {a b : WTree n}, WTree.Subtree a b →
        ∀ {v : List (Fin D)}, b.Realizes T v → ∃ u : List (Fin D), a.Realizes T u := by
      intro a b hsub
      induction hsub with
      | @child w cs c hc =>
        intro v hr
        cases hr with
        | node _ _ _ _ _ e he =>
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hc
          rw [← hidx]
          exact ⟨(e idx).1, he idx⟩
      | trans h₁ _ ih₁ ih₂ =>
        intro v hr
        obtain ⟨w, hw⟩ := ih₂ hr
        exact ih₁ hw
    rcases ht₀_rel with h_eq | hsub
    · refine ⟨[], ?_⟩
      dsimp [τ₀]
      rw [h_eq]
      exact hreal
    · exact haux hsub hreal
  obtain ⟨u, hτ₀_real⟩ := hex_u
  have hreal_leaf : ∀ {j : Fin n} {w : ℝ} {v : List (Fin D)},
      WTree.Realizes T (.leaf j w) v → T.leaf j = v := by
    intro j w v hr
    cases hr
    rfl
  cases (show (WTree.node (chosen₀.map WTree.weight).sum chosen₀).Realizes T u from hτ₀_real) with
  | node _ _ _ hu_mem hint e he =>
    have hall_leaf : ∀ c ∈ T.children u, T.isLeaf c := by
      intro c hc
      let idx := e.symm ⟨c, hc⟩
      have hidx_eq : (e idx).1 = c := by simp [idx]
      have hc_real := he idx
      rw [hidx_eq] at hc_real
      have hmem_ch₀ : chosen₀.get idx ∈ chosen₀ := List.get_mem chosen₀ idx
      have hmem_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hmem_ch₀)
      rw [List.mem_ofFn] at hmem_all
      obtain ⟨i, hi_eq⟩ := hmem_all
      rw [← hi_eq] at hc_real
      rw [← hreal_leaf hc_real]
      exact T.leaf_isLeaf i
    have hcard_u : (T.children u).card = huffmanFirstMergeSize D n := by
      have h1 : Fintype.card (T.children u) = Fintype.card (Fin chosen₀.length) :=
        (Fintype.card_congr e).symm
      simp only [Fintype.card_coe, Fintype.card_fin, hlen₀] at h1
      exact h1
    have hkn : (T.children u).card < n := by
      have := huffmanFirstMergeSize_le hD n; omega
    have hS₀_eq : T.childLeafIndices u = Finset.univ \ R₀ := by
      ext i
      have hmem_cli : i ∈ T.childLeafIndices u ↔ T.leaf i ∈ T.children u :=
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
      rw [hmem_cli, Finset.mem_sdiff]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, R₀]
      constructor
      · intro hleaf_ch hrest_mem
        let idx := e.symm ⟨T.leaf i, hleaf_ch⟩
        have hidx_eq : (e idx).1 = T.leaf i := by simp [idx]
        have hc_real := he idx
        rw [hidx_eq] at hc_real
        have hmem_ch₀ : chosen₀.get idx ∈ chosen₀ := List.get_mem chosen₀ idx
        have hmem_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hmem_ch₀)
        rw [List.mem_ofFn] at hmem_all
        obtain ⟨j, hj_eq⟩ := hmem_all
        rw [← hj_eq] at hc_real
        have hij : j = i := T.leaf.injective (hreal_leaf hc_real)
        subst hij
        have hnodup_all : (chosen₀ ++ rest₀).Nodup :=
          hperm_all.nodup_iff.mp
            ((List.nodup_ofFn (f := fun a : Fin n ↦ WTree.leaf a (P a))).mpr
              fun a b h ↦ by injection h)
        rw [List.nodup_append] at hnodup_all
        exact hnodup_all.2.2 _ (hj_eq ▸ hmem_ch₀) _ hrest_mem rfl
      · intro hnot_rest
        have hmem_all : WTree.leaf i (P i) ∈ chosen₀ ++ rest₀ :=
          hperm_all.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
        rw [List.mem_append] at hmem_all
        rcases hmem_all with hch_mem | hrest_mem
        · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hch_mem
          have hc_real := he idx
          rw [hidx] at hc_real
          rw [hreal_leaf hc_real]
          exact (e idx).2
        · exact absurd hrest_mem hnot_rest
    have hR₀_eq : Finset.univ \ T.childLeafIndices u = R₀ := by
      rw [hS₀_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ R₀)]
    have hprob_u : T.nodeProb P u =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P i := by
      have hch_ms : (T.children u).val.map (T.nodeProb P) = ↑(chosen₀.map WTree.weight) := by
        have hchildren_val : (T.children u).val =
            Multiset.ofList (List.ofFn fun idx : Fin chosen₀.length ↦ (e idx).1) := by
          refine (Multiset.Nodup.ext (T.children u).nodup ?_).mpr fun x ↦ ?_
          · rw [Multiset.coe_nodup, List.nodup_ofFn]
            intro a b hab
            exact e.injective (Subtype.ext hab)
          · simp only [Finset.mem_val, Multiset.mem_coe, List.mem_ofFn]
            constructor
            · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
            · rintro ⟨idx, rfl⟩; exact (e idx).2
        rw [hchildren_val, Multiset.map_coe, Multiset.coe_eq_coe]
        apply List.Perm.of_eq
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_map] at h2
          simp only [List.getElem_map, List.getElem_ofFn]
          have hmem_all := hperm_all.mem_iff.mpr
            (List.mem_append_left rest₀ (List.get_mem chosen₀ ⟨idx, h2⟩))
          rw [List.mem_ofFn] at hmem_all
          obtain ⟨i, hi_eq⟩ := hmem_all
          have hc_real := he ⟨idx, h2⟩
          rw [← hi_eq] at hc_real
          simp only [List.get_eq_getElem] at hi_eq
          rw [← hreal_leaf hc_real, T.nodeProb_leaf, ← hi_eq]
          rfl
      rw [T.nodeProb_eq_sum_children P hint]
      have hsum_val : ∑ c ∈ T.children u, T.nodeProb P c =
          ((T.children u).val.map (T.nodeProb P)).sum := rfl
      rw [hsum_val, hch_ms, lowest_multiset_eq_tail P (by omega) hperm_all hlen₀ hle₀]
      rfl
    let k := (T.children u).card
    let S := T.childLeafIndices u
    have hS : S.card = k := T.card_childLeafIndices hall_leaf
    let R := Finset.univ \ S
    have hR_card : R.card = n - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hS]
    let embR : Fin (n - k) ↪o Fin n := R.orderEmbOfFin hR_card
    let isoR : Fin (n - k) ≃o R := R.orderIsoOfFin hR_card
    let w : Fin (n - k + 1) → ℝ := fun j ↦
      if hj : j.1 < n - k then P (embR ⟨j.1, hj⟩) else ∑ i ∈ S, P i
    let σ : Fin (n - k + 1) ≃ Fin (n - k + 1) := Tuple.sortDesc w
    let T' := T.contractSiblings P u hint hall_leaf hkn
    let P' := contractProbDist P S hS hkn
    let j_u : Fin (n - k + 1) := σ.symm (Fin.last (n - k))
    let leafOfR : Fin n → Fin (n - k + 1) := fun i ↦
      if hi : i ∈ R then σ.symm (Fin.castSucc (isoR.symm ⟨i, hi⟩)) else j_u
    have hj_u_leaf : T'.leaf j_u = u := by
      have h := T.contractSiblings_leaf P hint hall_leaf hkn j_u
      change T'.leaf j_u = _ at h
      rw [h]
      dsimp only [k, S, R, embR, w, σ]
      simp [j_u, k, S, R, embR, w, σ]
    have hj_u_prob : P' j_u = τ₀.weight := by
      rw [contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
      dsimp only [Function.comp_apply, k, S, R, embR, w, σ, j_u]
      simp only [Equiv.apply_symm_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [T.sum_childLeafIndices_eq_nodeProb P hint hall_leaf, hprob_u]
      have hms := lowest_multiset_eq_tail P (by omega) hperm_all hlen₀ hle₀
      have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1),
          P i = ((Finset.univ.filter (fun i : Fin n ↦
            n - huffmanFirstMergeSize D n ≤ i.1)).val.map P).sum := rfl
      rw [hsum_eq, ← hms]
      rfl
    have hleafOfR_leaf : ∀ i ∈ R₀, T'.leaf (leafOfR i) = T.leaf i := by
      intro i hi₀
      have hi : i ∈ Finset.univ \ T.childLeafIndices u := by rw [hR₀_eq]; exact hi₀
      have h := T.contractSiblings_leaf P hint hall_leaf hkn (leafOfR i)
      change T'.leaf (leafOfR i) = _ at h
      rw [h]
      dsimp only [k, S, R, embR, w, σ, leafOfR]
      simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply, Fin.val_castSucc, Fin.is_lt, k]
      have hemb_iso : ∀ idx : Fin (n - k), embR idx = (isoR idx).1 := fun _ ↦ rfl
      rw [hemb_iso, isoR.apply_symm_apply]
    have hleafOfR_prob : ∀ i ∈ R₀, P' (leafOfR i) = P i := by
      intro i hi₀
      have hi : i ∈ Finset.univ \ T.childLeafIndices u := by rw [hR₀_eq]; exact hi₀
      rw [contractProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
      dsimp only [Function.comp_apply, k, S, R, embR, w, σ, leafOfR]
      simp only [hi, ↓reduceDIte, Equiv.apply_symm_apply, Fin.val_castSucc, Fin.is_lt, k]
      have hemb_iso : ∀ idx : Fin (n - k), embR idx = (isoR idx).1 := fun _ ↦ rfl
      rw [hemb_iso, isoR.apply_symm_apply]
    have hR₀_disj : ∀ i ∈ R₀, T.leaf i ∉ T.children u := by
      intro i hi₀ hch_i
      have hi : i ∈ Finset.univ \ T.childLeafIndices u := by rw [hR₀_eq]; exact hi₀
      rw [Finset.mem_sdiff] at hi
      exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hch_i⟩)
    let f : WTree n → WTree (n - k + 1) := relabelWTree P' leafOfR j_u τ₀
    have hτ'_real : (f t₀).Realizes T' [] :=
      relabelWTree_realizes hint hall_leaf hR₀_disj hleafOfR_leaf hj_u_leaf
        (T.isInternal_contractSiblings P hint hall_leaf hkn)
        (fun v hv ↦ T.children_contractSiblings_of_ne P hint hall_leaf hkn hv)
        (WTree.Realizes.node _ _ u hu_mem hint e he) hva_top hreal
    have hm_D : huffmanFirstMergeSize D (n - k + 1) = D := by
      refine (eq_huffmanFirstMergeSize hD (by omega) hD le_rfl ?_).symm
      have hnat := dvd_sub_huffmanFirstMergeSize (D := D) hn
      rw [← hcard_u] at hnat
      obtain ⟨q, hq⟩ := hnat
      have hk_eq : #(T.children u) = k := rfl
      rw [hk_eq] at hq
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq_eq0 : q = 0 := by omega
        rw [hq_eq0, mul_zero] at hq
        have := hkn
        omega
      refine ⟨(q : ℤ) - 1, ?_⟩
      have hk_le_n : k ≤ n := le_of_lt hkn
      have hD_le_nk : D ≤ n - k + 1 := by
        have hmul : (D - 1) * 1 ≤ (D - 1) * q := Nat.mul_le_mul_left (D - 1) hq_pos
        omega
      have hD1_le : 1 ≤ D := by omega
      zify [hD1_le, hk_le_n, hD_le_nk, hq_pos] at hq ⊢
      linarith
    have hfor_len_lt : ∀ {L : List (WTree (n - k + 1))},
        IsHuffmanForest D P' L → (∃ w cs, WTree.node w cs ∈ L) → L.length < n - k + 1 := by
      have hfor_len_le : ∀ {L : List (WTree (n - k + 1))},
          IsHuffmanForest D P' L → L.length ≤ n - k + 1 := by
        intro L hL
        induction hL with
        | init => simp
        | @first F₁_p F₂_p hF₁_p hm_p =>
          obtain ⟨ch_p, rs_p, hperm_p, hlen_p, _, hF₂_p⟩ := hm_p
          have h1 := hF₁_p.length_eq
          have h2 := hperm_p.length_eq
          have h3 := hF₂_p.length_eq
          simp only [List.length_ofFn, List.length_append, List.length_cons] at h1 h2 h3
          have := two_le_huffmanFirstMergeSize D (n - k + 1)
          omega
        | @step F₁_p F₂_p hfor_p _ hgt_p hm_p ih_p =>
          obtain ⟨ch_p, rs_p, hperm_p, hlen_p, _, hF₂_p⟩ := hm_p
          have h1 := hperm_p.length_eq
          have h2 := hF₂_p.length_eq
          simp only [List.length_append, List.length_cons] at h1 h2
          omega
      intro L hL hhas_node
      cases hL with
      | init =>
        obtain ⟨w_n, cs_n, hmem_n⟩ := hhas_node
        rw [List.mem_ofFn] at hmem_n
        obtain ⟨j, hj⟩ := hmem_n
        cases hj
      | @first F₁_p F₂_p hF₁_p hm_p =>
        obtain ⟨ch_p, rs_p, hperm_p, hlen_p, _, hF₂_p⟩ := hm_p
        have h1 := hF₁_p.length_eq
        have h2 := hperm_p.length_eq
        have h3 := hF₂_p.length_eq
        simp only [List.length_ofFn, List.length_append, List.length_cons] at h1 h2 h3
        have := two_le_huffmanFirstMergeSize D (n - k + 1)
        omega
      | @step F₁_p F₂_p hfor_p _ hgt_p hm_p =>
        obtain ⟨ch_p, rs_p, hperm_p, hlen_p, _, hF₂_p⟩ := hm_p
        have h1 := hperm_p.length_eq
        have h2 := hF₂_p.length_eq
        have hle_p := hfor_len_le hfor_p
        simp only [List.length_append, List.length_cons] at h1 h2
        omega
    have hforest' : IsHuffmanForest D P' [f t₀] := by
      have hbase_perm : (WTree.leaf j_u (P' j_u) :: rest₀.map f).Perm
          (List.ofFn fun j : Fin (n - k + 1) ↦ WTree.leaf j (P' j)) := by
        have hnd_all := List.nodup_append.mp (hperm_all.nodup_iff.mp
          ((List.nodup_ofFn (f := fun i : Fin n ↦ WTree.leaf i (P i))).mpr
            fun a b h ↦ by injection h))
        refine List.perm_ext_iff_of_nodup ?_
          ((List.nodup_ofFn (f := fun j : Fin (n - k + 1) ↦ WTree.leaf j (P' j))).mpr
            fun a b h ↦ by injection h) |>.mpr fun t ↦ ?_
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨s, hs_rest, hs_eq⟩ := hmem
            have hs_all := hperm_all.mem_iff.mpr (List.mem_append_right chosen₀ hs_rest)
            rw [List.mem_ofFn] at hs_all
            obtain ⟨i, rfl⟩ := hs_all
            have hi₀ : i ∈ R₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs_rest⟩
            have hi : i ∈ Finset.univ \ T.childLeafIndices u := by rw [hR₀_eq]; exact hi₀
            simp only [f, relabelWTree_leaf] at hs_eq
            have hleaf_eq : leafOfR i = j_u := by injection hs_eq
            dsimp only [leafOfR] at hleaf_eq
            rw [dite_eq_left hi] at hleaf_eq
            have hlast := congrArg σ hleaf_eq
            simp only [j_u, Equiv.apply_symm_apply] at hlast
            have hval := congrArg Fin.val hlast
            simp at hval
            have := (isoR.symm ⟨i, hi⟩).2
            omega
          · rw [List.nodup_map_iff_inj_on]
            · intro s₁ hs₁ s₂ hs₂ hseq
              have hs₁_all := hperm_all.mem_iff.mpr (List.mem_append_right chosen₀ hs₁)
              have hs₂_all := hperm_all.mem_iff.mpr (List.mem_append_right chosen₀ hs₂)
              rw [List.mem_ofFn] at hs₁_all hs₂_all
              obtain ⟨i₁, rfl⟩ := hs₁_all
              obtain ⟨i₂, rfl⟩ := hs₂_all
              have hi₁ : i₁ ∈ Finset.univ \ T.childLeafIndices u := by
                rw [hR₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hs₁⟩
              have hi₂ : i₂ ∈ Finset.univ \ T.childLeafIndices u := by
                rw [hR₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hs₂⟩
              simp only [f, relabelWTree_leaf] at hseq
              have hleaf_eq : leafOfR i₁ = leafOfR i₂ := by injection hseq
              dsimp only [leafOfR] at hleaf_eq
              rw [dite_eq_left hi₁, dite_eq_left hi₂] at hleaf_eq
              have hiso_eq : isoR.symm ⟨i₁, hi₁⟩ = isoR.symm ⟨i₂, hi₂⟩ := by
                have h1 := congrArg σ hleaf_eq
                simp only [Equiv.apply_symm_apply] at h1
                exact Fin.ext (congrArg (Fin.val : Fin (n - k + 1) → ℕ) h1)
              have hi_eq := congrArg isoR hiso_eq
              simp only [isoR.apply_symm_apply, Subtype.mk.injEq] at hi_eq
              subst hi_eq
              rfl
            · exact hnd_all.2.1
        · simp only [List.mem_cons, List.mem_map, List.mem_ofFn]
          constructor
          · rintro (rfl | ⟨s, hs_rest, rfl⟩)
            · exact ⟨j_u, rfl⟩
            · have hs_all := hperm_all.mem_iff.mpr (List.mem_append_right chosen₀ hs_rest)
              rw [List.mem_ofFn] at hs_all
              obtain ⟨i, rfl⟩ := hs_all
              exact ⟨leafOfR i, by dsimp only [f]; rw [relabelWTree_leaf]⟩
          · rintro ⟨j, rfl⟩
            by_cases hj : j = j_u
            · exact Or.inl (by subst hj; rfl)
            · right
              have hσj_ne : σ j ≠ Fin.last (n - k) :=
                fun h ↦ hj (σ.injective (by simp [j_u, h]))
              have hσj_lt : (σ j).1 < n - k := by
                have := (σ j).2
                have hne_val : (σ j).1 ≠ n - k := fun h ↦ hσj_ne (Fin.ext h)
                omega
              let i : Fin n := (isoR ⟨(σ j).1, hσj_lt⟩).1
              have hi : i ∈ R := (isoR ⟨(σ j).1, hσj_lt⟩).2
              have hi₀ : i ∈ R₀ := by rw [← hR₀_eq]; exact hi
              refine ⟨WTree.leaf i (P i), (Finset.mem_filter.mp hi₀).2, ?_⟩
              dsimp only [f, leafOfR]
              rw [relabelWTree_leaf, dite_eq_left hi]
              apply congrArg (fun x : Fin (n - k + 1) ↦ WTree.leaf x (P' x))
              have hiso_symm : isoR.symm ⟨i, hi⟩ = ⟨(σ j).1, hσj_lt⟩ := by
                apply isoR.injective
                simp [i]
              have hcast_eq : (⟨(σ j).1, hσj_lt⟩ : Fin (n - k)).castSucc = σ j := Fin.ext rfl
              rw [hiso_symm, hcast_eq, Equiv.symm_apply_apply]
      have hnot_sub_leaf : ∀ {t : WTree n} {i : Fin n} {w : ℝ},
          ¬ WTree.Subtree t (WTree.leaf i w) := by
        intro t i w hs
        generalize hleaf_def : WTree.leaf i w = t_l at hs
        induction hs with
        | child _ => cases hleaf_def
        | trans _ _ _ ih2 => exact ih2 hleaf_def
      have hF_of_tr : ∀ {F_cur : List (WTree n)} {tr_cur : List (WTree n × List (WTree n))},
          IsHuffmanTrace D P F_cur tr_cur → F_cur.length < n →
          (∀ t ∈ F_cur, WTree.ValidAbove P R₀ τ₀ t) →
          (∃ t ∈ F_cur, τ₀ = t ∨ WTree.Subtree τ₀ t) →
          (IsHuffmanForest D P' (F_cur.map f) ∧ ∃ w_n cs_n, WTree.node w_n cs_n ∈ F_cur.map f) ∨
            (F_cur.map f).Perm (List.ofFn fun j : Fin (n - k + 1) ↦ WTree.leaf j (P' j)) := by
        intro F_cur tr_cur htr_cur
        induction htr_cur with
        | init =>
          intro hlt _ _
          simp at hlt
        | @first F₁_a chosen_a rest_a F₂_a hF₁_a hperm_a _ _ hF₂_a =>
          intro _ _ ⟨t_sub, ht_F₂, ht_rel⟩
          right
          have hperm_all_a : (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)).Perm
              (chosen_a ++ rest_a) := hF₁_a.symm.trans hperm_a
          let τ_a := WTree.node (chosen_a.map WTree.weight).sum chosen_a
          rw [hF₂_a.mem_iff, List.mem_cons] at ht_F₂
          have hτa_eq : τ_a = τ₀ := by
            rcases ht_F₂ with rfl | ht_rest_a
            · rcases ht_rel with h_eq | h_sub
              · exact h_eq.symm
              · exfalso
                rcases h_sub.exists_child_subtree with ⟨c, hc, hrel_c⟩
                have hmem_all := hperm_all_a.mem_iff.mpr (List.mem_append_left rest_a hc)
                rw [List.mem_ofFn] at hmem_all
                obtain ⟨i, hi_eq⟩ := hmem_all
                rw [← hi_eq] at hrel_c
                rcases hrel_c with h_eq | h_sub2
                · dsimp [τ₀] at h_eq; cases h_eq
                · exact hnot_sub_leaf h_sub2
            · exfalso
              have hmem_all := hperm_all_a.mem_iff.mpr (List.mem_append_right chosen_a ht_rest_a)
              rw [List.mem_ofFn] at hmem_all
              obtain ⟨i, hi_eq⟩ := hmem_all
              rw [← hi_eq] at ht_rel
              rcases ht_rel with h_eq | h_sub
              · dsimp [τ₀] at h_eq; cases h_eq
              · exact hnot_sub_leaf h_sub
          have hchosen_eq : chosen_a = chosen₀ := by
            have h1 : WTree.node (chosen_a.map WTree.weight).sum chosen_a =
                WTree.node (chosen₀.map WTree.weight).sum chosen₀ := hτa_eq
            injection h1
          subst hchosen_eq
          have hrest_perm : rest_a.Perm rest₀ := by
            have hperm1 : (chosen_a ++ rest_a).Perm (chosen_a ++ rest₀) :=
              hperm_all_a.symm.trans hperm_all
            exact (List.perm_append_left_iff chosen_a).mp hperm1
          have h1 : (F₂_a.map f).Perm ((τ₀ :: rest₀).map f) :=
            (hF₂_a.trans (List.Perm.cons τ₀ hrest_perm)).map f
          refine h1.trans ?_
          simp only [List.map_cons, f]
          rw [relabelWTree_of_eq P' leafOfR j_u]
          exact hbase_perm
        | @step F_cur chosen rest F' tr_cur htr_cur hnotInit' hgt' hperm' hlen' hle' hF' ih =>
          intro _ hva_F' ⟨t_sub, ht_F', ht_rel⟩
          left
          by_cases hnode_ne_τ₀ : WTree.node (chosen.map WTree.weight).sum chosen ≠ τ₀
          · have hsub_cur : ∃ t ∈ F_cur, τ₀ = t ∨ WTree.Subtree τ₀ t := by
              rw [hF'.mem_iff, List.mem_cons] at ht_F'
              rcases ht_F' with rfl | ht_rest
              · rcases ht_rel with h_eq | h_sub
                · exact absurd h_eq.symm hnode_ne_τ₀
                · rcases h_sub.exists_child_subtree with ⟨c, hc, hrel_c⟩
                  exact ⟨c, hperm'.mem_iff.mpr (List.mem_append_left rest hc), hrel_c⟩
              · exact ⟨t_sub, hperm'.mem_iff.mpr (List.mem_append_right chosen ht_rest), ht_rel⟩
            have hva_cur : ∀ t ∈ F_cur, WTree.ValidAbove P R₀ τ₀ t := by
              intro t ht
              have ht_split := hperm'.mem_iff.mp ht
              rw [List.mem_append] at ht_split
              rcases ht_split with ht_ch | ht_rest
              · have hnode_va := hva_F' (WTree.node (chosen.map WTree.weight).sum chosen)
                  (hF'.mem_iff.mpr (List.mem_cons_self ..))
                generalize hnode_def : WTree.node (chosen.map WTree.weight).sum chosen = wnode
                  at hnode_va
                cases hnode_va with
                | of_τ₀ => exact absurd hnode_def hnode_ne_τ₀
                | leaf _ => cases hnode_def
                | node cs' hcs =>
                  injection hnode_def with _ hcs_eq
                  subst hcs_eq
                  exact hcs t ht_ch
              · exact hva_F' t (hF'.mem_iff.mpr (List.mem_cons_of_mem _ ht_rest))
            have hf_node : f (WTree.node (chosen.map WTree.weight).sum chosen) =
                WTree.node ((chosen.map f).map WTree.weight).sum (chosen.map f) :=
              relabelWTree_node_of_ne P' leafOfR j_u _ hnode_ne_τ₀
            have hm' : IsHuffmanMerge D (F_cur.map f) (F'.map f) := by
              refine ⟨chosen.map f, rest.map f, ?_, by simp [hlen'], ?_, ?_⟩
              · rw [← List.map_append]; exact hperm'.map f
              · intro t₁ ht₁ t₂ ht₂
                rw [List.mem_map] at ht₁ ht₂
                obtain ⟨s₁, hs₁, rfl⟩ := ht₁
                obtain ⟨s₂, hs₂, rfl⟩ := ht₂
                rw [relabelWTree_weight hleafOfR_prob hj_u_prob.symm
                  (hva_cur s₁ (hperm'.mem_iff.mpr (List.mem_append_left rest hs₁))),
                  relabelWTree_weight hleafOfR_prob hj_u_prob.symm
                  (hva_cur s₂ (hperm'.mem_iff.mpr (List.mem_append_right chosen hs₂)))]
                exact hle' s₁ hs₁ s₂ hs₂
              · rw [← hf_node, ← List.map_cons]
                exact hF'.map f
            have hnode_F' : ∃ w_n cs_n, WTree.node w_n cs_n ∈ F'.map f := by
              refine ⟨((chosen.map f).map WTree.weight).sum, chosen.map f, ?_⟩
              rw [← hf_node]
              exact List.mem_map_of_mem (hF'.mem_iff.mpr (List.mem_cons_self ..))
            rcases ih hnotInit' hva_cur hsub_cur with ⟨hfor_cur, hnode_cur⟩ | hperm_init
            · exact ⟨IsHuffmanForest.step hfor_cur (hfor_len_lt hfor_cur hnode_cur)
                (by rw [List.length_map]; exact hgt') hm', hnode_F'⟩
            · obtain ⟨ch', rs', hp_ch, hlen_ch, hle_ch, hp_F'⟩ := hm'
              have hm_init : IsHuffmanMerge (huffmanFirstMergeSize D (n - k + 1))
                  (List.ofFn fun j : Fin (n - k + 1) ↦ WTree.leaf j (P' j)) (F'.map f) := by
                rw [hm_D]
                exact ⟨ch', rs', hperm_init.symm.trans hp_ch, hlen_ch, hle_ch, hp_F'⟩
              exact ⟨IsHuffmanForest.first (List.Perm.refl _) hm_init, hnode_F'⟩
          · push Not at hnode_ne_τ₀
            have hchosen_eq : chosen = chosen₀ := by injection hnode_ne_τ₀
            subst hchosen_eq
            have hnodup_all : (chosen ++ rest₀).Nodup :=
              hperm_all.nodup_iff.mp
                ((List.nodup_ofFn (f := fun a : Fin n ↦ WTree.leaf a (P a))).mpr
                  fun a b h ↦ by injection h)
            rw [List.nodup_append] at hnodup_all
            let rem : List (WTree n) → List (WTree n) :=
              fun L ↦ L.filter (fun t ↦ decide (t ∉ chosen))
            have hrem_split : ∀ {L A B : List (WTree n)},
                L.Nodup → L.Perm (A ++ B) → (∀ c ∈ chosen, c ∈ B) →
                (rem L).Perm (A ++ rem B) := by
              intro L A B hndL hpAB hsubB
              have hndAB : (A ++ B).Nodup := hpAB.nodup_iff.mp hndL
              rw [List.nodup_append] at hndAB
              refine List.perm_ext_iff_of_nodup (hndL.filter _) ?_ |>.mpr fun x ↦ ?_
              · rw [List.nodup_append]
                refine ⟨hndAB.1, hndAB.2.1.filter _, fun a ha b hb hab ↦ ?_⟩
                rw [List.mem_filter] at hb
                exact hndAB.2.2 _ ha _ hb.1 hab
              · simp only [rem, List.mem_filter, decide_eq_true_eq, List.mem_append, hpAB.mem_iff]
                constructor
                · rintro ⟨ha | hb, hx_not⟩
                  · exact Or.inl ha
                  · exact Or.inr ⟨hb, hx_not⟩
                · rintro (ha | ⟨hb, hx_not⟩)
                  · refine ⟨Or.inl ha, fun hx_ch ↦ ?_⟩
                    exact hndAB.2.2 _ ha _ (hsubB _ hx_ch) rfl
                  · exact ⟨Or.inr hb, hx_not⟩
            have hrem_rest₀ : ∀ {L : List (WTree n)},
                L.Nodup → L.Perm (chosen ++ rest₀) → (rem L).Perm rest₀ := by
              intro L hndL hp
              have h1 := hrem_split (A := []) (B := chosen ++ rest₀) hndL hp
                (fun c hc ↦ List.mem_append_left rest₀ hc)
              have hrem_ch_rs : rem (chosen ++ rest₀) = rest₀ := by
                simp only [rem, List.filter_append]
                have h1 : chosen.filter (fun t ↦ decide (t ∉ chosen)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx; simp [hx]
                have h2 : rest₀.filter (fun t ↦ decide (t ∉ chosen)) = rest₀ := by
                  rw [List.filter_eq_self]
                  intro x hx; simp only [decide_eq_true_eq]
                  exact fun hxc ↦ hnodup_all.2.2 _ hxc _ hx rfl
                rw [h1, h2, List.nil_append]
              rw [hrem_ch_rs] at h1
              exact h1
            have hrem_valid : ∀ {L : List (WTree n)},
                L.Nodup → L.Perm (chosen ++ rest₀) →
                ∀ t ∈ rem L, WTree.ValidAbove P R₀ τ₀ t := by
              intro L hndL hp t ht
              have ht_rest := (hrem_rest₀ hndL hp).mem_iff.mp ht
              have ht_all := hperm_all.mem_iff.mpr (List.mem_append_right chosen ht_rest)
              rw [List.mem_ofFn] at ht_all
              obtain ⟨i, rfl⟩ := ht_all
              exact WTree.ValidAbove.leaf (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_rest⟩)
            have hreplay : ∀ {F_y : List (WTree n)} {tr_y : List (WTree n × List (WTree n))},
                IsHuffmanTrace D P F_y tr_y → F_y.length < n →
                (∀ t ∈ rem F_y, WTree.ValidAbove P R₀ τ₀ t) →
                (∀ c ∈ chosen, c ∈ F_y) →
                IsHuffmanForest D P' (WTree.leaf j_u (P' j_u) :: (rem F_y).map f) ∧
                  ∃ w_n cs_n, WTree.node w_n cs_n ∈
                    WTree.leaf j_u (P' j_u) :: (rem F_y).map f := by
              intro F_y tr_y htr_y
              induction htr_y with
              | init => intro hlt_y _ _; simp at hlt_y
              | @first F₁_y chosen_y rest_y F₂_y hF₁_y hperm_y hlen_y hle_y hF₂_y =>
                intro _ _ hsub_F₂
                have hnd_F₁ : F₁_y.Nodup :=
                  hF₁_y.nodup_iff.mpr
                    ((List.nodup_ofFn (f := fun i : Fin n ↦ WTree.leaf i (P i))).mpr
                      fun a b h ↦ by injection h)
                have hsub_rest : ∀ c ∈ chosen, c ∈ rest_y := by
                  intro c hc
                  have hc_F₂ := hF₂_y.mem_iff.mp (hsub_F₂ c hc)
                  rw [List.mem_cons] at hc_F₂
                  rcases hc_F₂ with rfl | hc_r
                  · have hc_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hc)
                    rw [List.mem_ofFn] at hc_all; obtain ⟨i, hi_eq⟩ := hc_all; cases hi_eq
                  · exact hc_r
                have hrem_F₁ : (rem F₁_y).Perm (chosen_y ++ rem rest_y) :=
                  hrem_split hnd_F₁ hperm_y hsub_rest
                have hrem_F₂ : (rem F₂_y).Perm
                    (WTree.node (chosen_y.map WTree.weight).sum chosen_y :: rem rest_y) := by
                  have h1 := hrem_split (A := [WTree.node (chosen_y.map WTree.weight).sum chosen_y])
                    (B := rest_y)
                    (hF₂_y.nodup_iff.mpr (by
                      have hnd_yr := (hperm_y.nodup_iff.mp hnd_F₁)
                      rw [List.nodup_append] at hnd_yr
                      refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd_yr.2.1⟩
                      have hm_all := hF₁_y.mem_iff.mp
                        (hperm_y.mem_iff.mpr (List.mem_append_right chosen_y hm))
                      rw [List.mem_ofFn] at hm_all; obtain ⟨i, hi_eq⟩ := hm_all; cases hi_eq))
                    hF₂_y hsub_rest
                  simpa using h1
                have hinit_perm : (WTree.leaf j_u (P' j_u) :: (rem F₁_y).map f).Perm
                    (List.ofFn fun j : Fin (n - k + 1) ↦ WTree.leaf j (P' j)) :=
                  (List.Perm.cons _ ((hrem_rest₀ hnd_F₁ (hF₁_y.trans hperm_all)).map f)).trans
                    hbase_perm
                have hcy_ne_τ₀ : WTree.node (chosen_y.map WTree.weight).sum chosen_y ≠ τ₀ := by
                  intro heq_y
                  have hcy_eq : chosen_y = chosen := by injection heq_y
                  subst hcy_eq
                  have hm_pos : 0 < chosen_y.length := by
                    have := two_le_huffmanFirstMergeSize D n; omega
                  obtain ⟨c₁, hc₁⟩ := List.exists_mem_of_length_pos hm_pos
                  have hc₁_rem := hrem_F₁.mem_iff.mpr (List.mem_append_left (rem rest_y) hc₁)
                  simp only [rem, List.mem_filter, decide_eq_true_eq] at hc₁_rem
                  exact hc₁_rem.2 hc₁
                have hm_eq_D : huffmanFirstMergeSize D n = D := hlen₀.symm.trans hlen'
                have hf_cy : f (WTree.node (chosen_y.map WTree.weight).sum chosen_y) =
                    WTree.node ((chosen_y.map f).map WTree.weight).sum (chosen_y.map f) :=
                  relabelWTree_node_of_ne P' leafOfR j_u _ hcy_ne_τ₀
                have hm_y : IsHuffmanMerge (huffmanFirstMergeSize D (n - k + 1))
                    (WTree.leaf j_u (P' j_u) :: (rem F₁_y).map f)
                    (WTree.leaf j_u (P' j_u) :: (rem F₂_y).map f) := by
                  refine ⟨chosen_y.map f, WTree.leaf j_u (P' j_u) :: (rem rest_y).map f, ?_,
                    by simp [hlen_y, hm_D, hm_eq_D], ?_, ?_⟩
                  · have h1 := List.Perm.cons (WTree.leaf j_u (P' j_u)) (hrem_F₁.map f)
                    rw [List.map_append] at h1
                    exact h1.trans List.perm_middle.symm
                  · intro t₁ ht₁ t₂ ht₂
                    rw [List.mem_map] at ht₁
                    obtain ⟨s₁, hs₁, rfl⟩ := ht₁
                    have hs₁_va := hrem_valid hnd_F₁ (hF₁_y.trans hperm_all) s₁
                      (hrem_F₁.mem_iff.mpr (List.mem_append_left (rem rest_y) hs₁))
                    rw [relabelWTree_weight hleafOfR_prob hj_u_prob.symm hs₁_va]
                    rw [List.mem_cons] at ht₂
                    rcases ht₂ with rfl | ht₂_r
                    · change s₁.weight ≤ P' j_u
                      rw [hj_u_prob]
                      have hm_pos : 0 < chosen.length := by
                        have := two_le_huffmanFirstMergeSize D n; omega
                      obtain ⟨c₁, hc₁⟩ := List.exists_mem_of_length_pos hm_pos
                      have hs₁_le_c₁ : s₁.weight ≤ c₁.weight :=
                        hle_y s₁ hs₁ c₁ (hsub_rest c₁ hc₁)
                      have hc₁_le_sum : c₁.weight ≤ (chosen.map WTree.weight).sum := by
                        refine List.single_le_sum (fun r hr ↦ ?_) _ (List.mem_map_of_mem hc₁)
                        rw [List.mem_map] at hr
                        obtain ⟨c, hc, rfl⟩ := hr
                        have hc_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hc)
                        rw [List.mem_ofFn] at hc_all
                        obtain ⟨i_c, rfl⟩ := hc_all
                        exact P.nonneg i_c
                      exact hs₁_le_c₁.trans hc₁_le_sum
                    · rw [List.mem_map] at ht₂_r
                      obtain ⟨s₂, hs₂, rfl⟩ := ht₂_r
                      have hs₂_va := hrem_valid hnd_F₁ (hF₁_y.trans hperm_all) s₂
                        (hrem_F₁.mem_iff.mpr (List.mem_append_right chosen_y hs₂))
                      rw [relabelWTree_weight hleafOfR_prob hj_u_prob.symm hs₂_va]
                      exact hle_y s₁ hs₁ s₂ (List.mem_filter.mp hs₂).1
                  · have h1 := List.Perm.cons (WTree.leaf j_u (P' j_u)) (hrem_F₂.map f)
                    simp only [List.map_cons, hf_cy] at h1
                    exact h1.trans (List.Perm.swap _ _ _)
                refine ⟨IsHuffmanForest.first hinit_perm hm_y,
                  ((chosen_y.map f).map WTree.weight).sum, chosen_y.map f, ?_⟩
                apply List.mem_cons_of_mem
                rw [← hf_cy]
                exact List.mem_map_of_mem (hrem_F₂.mem_iff.mpr (List.mem_cons_self ..))
              | @step F_z chosen_z rest_z F_w tr_z htr_z hnotInit_z hgt_z hperm_z hlen_z hle_z hF_w
                  ih_z =>
                intro _ hva_rem_Fw hsub_Fw
                have hnd_Fz : F_z.Nodup := htr_z.nodup hD
                have hsub_rest : ∀ c ∈ chosen, c ∈ rest_z := by
                  intro c hc
                  have hc_Fw := hF_w.mem_iff.mp (hsub_Fw c hc)
                  rw [List.mem_cons] at hc_Fw
                  rcases hc_Fw with rfl | hc_r
                  · have hc_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hc)
                    rw [List.mem_ofFn] at hc_all; obtain ⟨i, hi_eq⟩ := hc_all; cases hi_eq
                  · exact hc_r
                have hsub_Fz : ∀ c ∈ chosen, c ∈ F_z := fun c hc ↦
                  hperm_z.mem_iff.mpr (List.mem_append_right chosen_z (hsub_rest c hc))
                have hrem_Fz : (rem F_z).Perm (chosen_z ++ rem rest_z) :=
                  hrem_split hnd_Fz hperm_z hsub_rest
                have hcz_ne_τ₀ : WTree.node (chosen_z.map WTree.weight).sum chosen_z ≠ τ₀ := by
                  intro heq_z
                  have hcz_eq : chosen_z = chosen := by injection heq_z
                  subst hcz_eq
                  have hm_pos : 0 < chosen_z.length := by
                    have := two_le_huffmanFirstMergeSize D n; omega
                  obtain ⟨c₁, hc₁⟩ := List.exists_mem_of_length_pos hm_pos
                  have hc₁_rem := hrem_Fz.mem_iff.mpr (List.mem_append_left (rem rest_z) hc₁)
                  simp only [rem, List.mem_filter, decide_eq_true_eq] at hc₁_rem
                  exact hc₁_rem.2 hc₁
                have hrem_Fw : (rem F_w).Perm
                    (WTree.node (chosen_z.map WTree.weight).sum chosen_z :: rem rest_z) := by
                  have h1 := hrem_split (A := [WTree.node (chosen_z.map WTree.weight).sum chosen_z])
                    (B := rest_z) ((htr_z.step hnotInit_z hgt_z hperm_z
                      hlen_z hle_z hF_w).nodup hD) hF_w hsub_rest
                  simpa using h1
                have hva_rem_Fz : ∀ t ∈ rem F_z, WTree.ValidAbove P R₀ τ₀ t := by
                  intro t ht
                  have ht_sp := hrem_Fz.mem_iff.mp ht
                  rw [List.mem_append] at ht_sp
                  rcases ht_sp with ht_cz | ht_rz
                  · have hnode_mem_rem : WTree.node (chosen_z.map WTree.weight).sum chosen_z ∈
                        rem F_w := by
                      rw [List.mem_filter, hF_w.mem_iff]
                      refine ⟨List.mem_cons_self .., decide_eq_true fun hch ↦ ?_⟩
                      have hch_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hch)
                      rw [List.mem_ofFn] at hch_all; obtain ⟨i, hi_eq⟩ := hch_all; cases hi_eq
                    have hnode_va := hva_rem_Fw _ hnode_mem_rem
                    generalize hnode_def : WTree.node (chosen_z.map WTree.weight).sum chosen_z =
                      wnode at hnode_va
                    cases hnode_va with
                    | of_τ₀ => exact absurd hnode_def hcz_ne_τ₀
                    | leaf _ => cases hnode_def
                    | node cs' hcs =>
                      injection hnode_def with _ hcs_eq
                      subst hcs_eq
                      exact hcs t ht_cz
                  · refine hva_rem_Fw t ?_
                    rw [List.mem_filter] at ht_rz ⊢
                    exact ⟨hF_w.mem_iff.mpr (List.mem_cons_of_mem _ ht_rz.1), ht_rz.2⟩
                obtain ⟨ih_res, ih_node⟩ := ih_z hnotInit_z hva_rem_Fz hsub_Fz
                have hf_cz : f (WTree.node (chosen_z.map WTree.weight).sum chosen_z) =
                    WTree.node ((chosen_z.map f).map WTree.weight).sum (chosen_z.map f) :=
                  relabelWTree_node_of_ne P' leafOfR j_u _ hcz_ne_τ₀
                have hm_z : IsHuffmanMerge D
                    (WTree.leaf j_u (P' j_u) :: (rem F_z).map f)
                    (WTree.leaf j_u (P' j_u) :: (rem F_w).map f) := by
                  refine ⟨chosen_z.map f, WTree.leaf j_u (P' j_u) :: (rem rest_z).map f, ?_,
                    by simp [hlen_z], ?_, ?_⟩
                  · have h1 := List.Perm.cons (WTree.leaf j_u (P' j_u)) (hrem_Fz.map f)
                    rw [List.map_append] at h1
                    exact h1.trans List.perm_middle.symm
                  · intro t₁ ht₁ t₂ ht₂
                    rw [List.mem_map] at ht₁
                    obtain ⟨s₁, hs₁, rfl⟩ := ht₁
                    have hs₁_va := hva_rem_Fz s₁
                      (hrem_Fz.mem_iff.mpr (List.mem_append_left (rem rest_z) hs₁))
                    rw [relabelWTree_weight hleafOfR_prob hj_u_prob.symm hs₁_va]
                    rw [List.mem_cons] at ht₂
                    rcases ht₂ with rfl | ht₂_r
                    · change s₁.weight ≤ P' j_u
                      rw [hj_u_prob]
                      have hm_pos : 0 < chosen.length := by
                        have := two_le_huffmanFirstMergeSize D n; omega
                      obtain ⟨c₁, hc₁⟩ := List.exists_mem_of_length_pos hm_pos
                      have hs₁_le_c₁ : s₁.weight ≤ c₁.weight :=
                        hle_z s₁ hs₁ c₁ (hsub_rest c₁ hc₁)
                      have hc₁_le_sum : c₁.weight ≤ (chosen.map WTree.weight).sum := by
                        refine List.single_le_sum (fun r hr ↦ ?_) _ (List.mem_map_of_mem hc₁)
                        rw [List.mem_map] at hr
                        obtain ⟨c, hc, rfl⟩ := hr
                        have hc_all := hperm_all.mem_iff.mpr (List.mem_append_left rest₀ hc)
                        rw [List.mem_ofFn] at hc_all
                        obtain ⟨i_c, rfl⟩ := hc_all
                        exact P.nonneg i_c
                      exact hs₁_le_c₁.trans hc₁_le_sum
                    · rw [List.mem_map] at ht₂_r
                      obtain ⟨s₂, hs₂, rfl⟩ := ht₂_r
                      have hs₂_va := hva_rem_Fz s₂
                        (hrem_Fz.mem_iff.mpr (List.mem_append_right chosen_z hs₂))
                      rw [relabelWTree_weight hleafOfR_prob hj_u_prob.symm hs₂_va]
                      exact hle_z s₁ hs₁ s₂ (List.mem_filter.mp hs₂).1
                  · have h1 := List.Perm.cons (WTree.leaf j_u (P' j_u)) (hrem_Fw.map f)
                    simp only [List.map_cons, hf_cz] at h1
                    exact h1.trans (List.Perm.swap _ _ _)
                have hlen_rem_Fz : 1 < (WTree.leaf j_u (P' j_u) :: (rem F_z).map f).length := by
                  have h1 := hrem_Fz.length_eq
                  simp only [List.length_cons, List.length_map, List.length_append] at h1 ⊢
                  omega
                refine ⟨IsHuffmanForest.step ih_res (hfor_len_lt ih_res ih_node) hlen_rem_Fz hm_z,
                  ((chosen_z.map f).map WTree.weight).sum, chosen_z.map f, ?_⟩
                apply List.mem_cons_of_mem
                rw [← hf_cz]
                exact List.mem_map_of_mem (hrem_Fw.mem_iff.mpr (List.mem_cons_self ..))
            have hnd_Fcur : F_cur.Nodup := htr_cur.nodup hD
            have hsub_Fcur : ∀ c ∈ chosen, c ∈ F_cur := fun c hc ↦
              hperm'.mem_iff.mpr (List.mem_append_left rest hc)
            have hrem_rest : (rem F_cur).Perm rest := by
              have h1 := hrem_split (A := []) (B := chosen ++ rest) hnd_Fcur hperm'
                (fun c hc ↦ List.mem_append_left rest hc)
              have hrem_ch_r : rem (chosen ++ rest) = rest := by
                have hnd_cr := hperm'.nodup_iff.mp hnd_Fcur
                rw [List.nodup_append] at hnd_cr
                simp only [rem, List.filter_append]
                have h1 : chosen.filter (fun t ↦ decide (t ∉ chosen)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx; simp [hx]
                have h2 : rest.filter (fun t ↦ decide (t ∉ chosen)) = rest := by
                  rw [List.filter_eq_self]
                  intro x hx; simp only [decide_eq_true_eq]
                  exact fun hxc ↦ hnd_cr.2.2 _ hxc _ hx rfl
                rw [h1, h2, List.nil_append]
              rw [hrem_ch_r] at h1
              exact h1
            have hva_rem_Fcur : ∀ t ∈ rem F_cur, WTree.ValidAbove P R₀ τ₀ t := fun t ht ↦
              hva_F' t (hF'.mem_iff.mpr (List.mem_cons_of_mem _ (hrem_rest.mem_iff.mp ht)))
            obtain ⟨hfor_rem, hnode_rem⟩ := hreplay htr_cur hnotInit' hva_rem_Fcur hsub_Fcur
            have hp_F' : (WTree.leaf j_u (P' j_u) :: (rem F_cur).map f).Perm (F'.map f) := by
              have h1 : (WTree.leaf j_u (P' j_u) :: (rem F_cur).map f).Perm
                  ((τ₀ :: rest).map f) := by
                simp only [List.map_cons, f]
                rw [relabelWTree_of_eq P' leafOfR j_u]
                exact List.Perm.cons _ (hrem_rest.map f)
              exact h1.trans (hF'.symm.map f)
            have hfor_perm : ∀ {L₁ L₂ : List (WTree (n - k + 1))},
                L₁.length < n - k + 1 → IsHuffmanForest D P' L₁ → L₁.Perm L₂ →
                IsHuffmanForest D P' L₂ := by
              intro L₁ L₂ hlt_l hf hp_l
              cases hf with
              | init => simp at hlt_l
              | first hp hm =>
                obtain ⟨ch, rs, hp1, hl1, hle1, hp2⟩ := hm
                exact IsHuffmanForest.first hp ⟨ch, rs, hp1, hl1, hle1, hp_l.symm.trans hp2⟩
              | step hf' h1 h2 hm =>
                obtain ⟨ch, rs, hp1, hl1, hle1, hp2⟩ := hm
                exact IsHuffmanForest.step hf' h1 h2 ⟨ch, rs, hp1, hl1, hle1, hp_l.symm.trans hp2⟩
            obtain ⟨w_n, cs_n, hw_mem⟩ := hnode_rem
            exact ⟨hfor_perm (hfor_len_lt hfor_rem ⟨w_n, cs_n, hw_mem⟩) hfor_rem hp_F',
              w_n, cs_n, hp_F'.mem_iff.mp hw_mem⟩
      rcases hF_of_tr htr (by simp; omega) hva_τ
          ⟨t₀, List.mem_singleton.mpr rfl, ht₀_rel⟩ with ⟨hfor_top, _⟩ | hperm_top
      · exact hfor_top
      · exfalso
        have hlen1 := hperm_top.length_eq
        simp only [List.length_map, List.length_singleton, List.length_ofFn] at hlen1
        have := huffmanFirstMergeSize_le hD n
        omega
    exact ⟨u, hint, hall_leaf, hkn, hcard_u, hprob_u, ⟨f t₀, hforest', hτ'_real⟩⟩

end Papers.arxiv_1903_03755
