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

public import Papers.arxiv_1903_03755.OptimalCodeTree

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Huffman Algorithm, Properties (P1)–(P3), and Merge Traces

This module formalizes the $D$-ary Huffman forest-merging algorithm (Section 2.1 of
`arXiv:1903.03755v1`), defines the three Huffman tree properties `(P1)` (`HasLevelProperty`),
`(P2)` (`HasMaxLevelSiblingProperty`), and `(P3)` (`HasSiblingProperty`), records
`IsOptimalTree.levelProperty`, and proves the weight and chronological merge-trace invariants
along `IsHuffmanForest` and `IsHuffmanTrace`.

## Main declarations

- `Papers.arxiv_1903_03755.HasLevelProperty`: property `(P1)` (level property).
- `Papers.arxiv_1903_03755.IsOptimalTree.levelProperty`: every optimal tree satisfies `(P1)`.
- `Papers.arxiv_1903_03755.HasMaxLevelSiblingProperty`: property `(P2)` (maximum-level sibling
  property).
- `Papers.arxiv_1903_03755.HasSiblingProperty`: property `(P3)` (sibling property).
- `Papers.arxiv_1903_03755.WTree`, `Papers.arxiv_1903_03755.IsHuffmanMerge`,
  `Papers.arxiv_1903_03755.IsHuffmanForest`, `Papers.arxiv_1903_03755.IsHuffmanTree`:
  $D$-ary Huffman forest-merging algorithm and realizable `CodeTree` predicate.
- `Papers.arxiv_1903_03755.IsHuffmanTrace`,
  `Papers.arxiv_1903_03755.isHuffmanTrace_invariants`: chronological merge trace and its
  monotonicity and first-merge invariants.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 2.1: `WTree`, `IsHuffmanMerge`, `IsHuffmanForest`,
  `IsHuffmanTree`.
- Remark 1: `IsOptimalTree.levelProperty`.
- Theorem 1 (, property definitions): `HasLevelProperty`,
  `HasMaxLevelSiblingProperty`, `HasSiblingProperty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Huffman tree properties (P1), (P2), (P3) -/

/-- Maximum level (depth) of any node in `T`. -/
def CodeTree.maxLevel {D n : ℕ} (T : CodeTree D n) : ℕ :=
  T.nodes.sup List.length

/-- Every node `v ∈ T.nodes` has length at most `T.maxLevel`. -/
lemma CodeTree.length_le_maxLevel {D n : ℕ} (T : CodeTree D n) {v : List (Fin D)}
    (hv : v ∈ T.nodes) : v.length ≤ T.maxLevel :=
  Finset.le_sup hv

/-- Every node `v ∈ T.nodes` at maximum level `T.maxLevel` is a leaf of `T`. -/
lemma CodeTree.isLeaf_of_length_eq_maxLevel {D n : ℕ} (T : CodeTree D n) {v : List (Fin D)}
    (hv : v ∈ T.nodes) (hlen : v.length = T.maxLevel) : T.isLeaf v := by
  refine ⟨hv, fun a ha ↦ ?_⟩
  have hle := T.length_le_maxLevel ha
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- Property `(P1)` (level property): a lower-level node has probability greater than or equal to
that of any higher-level node. -/
def HasLevelProperty {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) : Prop :=
  ∀ u ∈ T.nodes, ∀ v ∈ T.nodes, u.length < v.length → T.nodeProb P v ≤ T.nodeProb P u

/-- Every optimal tree satisfies the level property `(P1)`. -/
theorem IsOptimalTree.levelProperty {D n : ℕ} {P : SortedProbDist n} {T : CodeTree D n}
    (hopt : IsOptimalTree D P T) : HasLevelProperty T P :=
  fun u hu v hv hlen ↦ hopt.hasLevelProperty u hu v hv hlen

/-- Property `(P2)` (maximum-level sibling property): `T` has a sibling set of size
$m = \mathrm{huffmanFirstMergeSize}\,D\,n$ at `T.maxLevel` carrying the lowest $m$ probabilities
of `P`, and every other sibling set in `T` has size $D$. -/
def HasMaxLevelSiblingProperty {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) : Prop :=
  let m := huffmanFirstMergeSize D n
  ∃ u ∈ T.nodes, T.isInternal u ∧ u.length + 1 = T.maxLevel ∧
    (T.children u).card = m ∧
    (T.children u).val.map (T.nodeProb P) =
      (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P ∧
    ∀ v ∈ T.nodes, T.isInternal v → v ≠ u → (T.children v).card = D

/-- Property `(P3)` (sibling property): the nodes at every level of `T` can be listed without
duplicates in nondecreasing probability order with sibling sets appearing contiguously. -/
def HasSiblingProperty {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) : Prop :=
  ∀ l : ℕ, ∃ L : List (List (Fin D)),
    L.Nodup ∧
    (∀ v, v ∈ L ↔ v ∈ T.nodes ∧ v.length = l) ∧
    L.Pairwise (fun u v ↦ T.nodeProb P u ≤ T.nodeProb P v) ∧
    (∀ i j k : Fin L.length, i ≤ j → j ≤ k →
      (L.get i).dropLast = (L.get k).dropLast →
      (L.get j).dropLast = (L.get i).dropLast)

/-! ### Bottom-up Huffman forest construction (Section 2.1) -/

/-- Weighted rooted trees built during the bottom-up Huffman algorithm, with leaves indexed by
`Fin n`. -/
inductive WTree (n : ℕ) : Type
  | leaf (idx : Fin n) (prob : ℝ) : WTree n
  | node (prob : ℝ) (children : List (WTree n)) : WTree n

/-- Root probability (weight) of a `WTree`. -/
def WTree.weight {n : ℕ} : WTree n → ℝ
  | .leaf _ w => w
  | .node w _ => w

/-- Weight consistency of a `WTree` with respect to `P`: each leaf `i` has weight `P i` and each
internal node has weight equal to the sum of its children's weights. -/
inductive WTree.ValidWeights {n : ℕ} (P : SortedProbDist n) : WTree n → Prop
  | leaf (i : Fin n) : WTree.ValidWeights P (.leaf i (P i))
  | node (cs : List (WTree n)) (hcs : ∀ c ∈ cs, WTree.ValidWeights P c) :
      WTree.ValidWeights P (.node (cs.map WTree.weight).sum cs)

/-- One bottom-up merge step of size `k`: choose `k` trees from forest `F` whose weights are
less than or equal to all remaining trees in `F`, and replace them by a single parent node
whose weight is the sum of their weights. -/
def IsHuffmanMerge {n : ℕ} (k : ℕ) (F F' : List (WTree n)) : Prop :=
  ∃ (chosen rest : List (WTree n)),
    F.Perm (chosen ++ rest) ∧
    chosen.length = k ∧
    (∀ t₁ ∈ chosen, ∀ t₂ ∈ rest, t₁.weight ≤ t₂.weight) ∧
    F'.Perm (WTree.node (chosen.map WTree.weight).sum chosen :: rest)

/-- Reachable forests in the $D$-ary Huffman algorithm starting from the $n$ isolated leaves of
`P`: the first merge has size $m = \mathrm{huffmanFirstMergeSize}\,D\,n$, and every subsequent
merge has size $D$. -/
inductive IsHuffmanForest (D : ℕ) {n : ℕ} (P : SortedProbDist n) : List (WTree n) → Prop
  | init : IsHuffmanForest D P (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i))
  | first {F₁ F₂ : List (WTree n)} (hF₁ : F₁.Perm (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)))
      (hm : IsHuffmanMerge (huffmanFirstMergeSize D n) F₁ F₂) :
      IsHuffmanForest D P F₂
  | step {F F' : List (WTree n)} (hF : IsHuffmanForest D P F) (hnotInit : F.length < n)
      (hgt : 1 < F.length) (hD : IsHuffmanMerge D F F') :
      IsHuffmanForest D P F'

/-- Realization of a `WTree n` inside `T : CodeTree D n` at node `v ∈ T.nodes`, matching each
internal node's children bijectively with `T.children v` and preserving leaf indices. -/
inductive WTree.Realizes {D n : ℕ} (T : CodeTree D n) : WTree n → List (Fin D) → Prop
  | leaf (i : Fin n) (w : ℝ) : WTree.Realizes T (.leaf i w) (T.leaf i)
  | node (w : ℝ) (cs : List (WTree n)) (v : List (Fin D))
      (hv : v ∈ T.nodes) (hint : T.isInternal v)
      (e : Fin cs.length ≃ T.children v)
      (he : ∀ idx : Fin cs.length, WTree.Realizes T (cs.get idx) (e idx).1) :
      WTree.Realizes T (.node w cs) v

/-- A `CodeTree D n` `T` is a Huffman tree for `P` if it realizes a single-tree forest `[τ]`
produced by the $D$-ary Huffman algorithm on `P`. -/
def IsHuffmanTree {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) : Prop :=
  ∃ τ : WTree n, IsHuffmanForest D P [τ] ∧ τ.Realizes T []

/-! ### Weight validity and node-probability invariance -/

/-- Every `WTree` with valid weights under `P` has nonnegative root weight. -/
lemma WTree.validWeights_nonneg {n : ℕ} {P : SortedProbDist n} {τ : WTree n}
    (hw : τ.ValidWeights P) : 0 ≤ τ.weight := by
  induction hw with
  | leaf i => exact P.nonneg i
  | node cs _ ih =>
    rw [WTree.weight]
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact ih c hc

/-- A Huffman merge step preserves `WTree.ValidWeights P` across the forest. -/
lemma isHuffmanMerge_validWeights {n k : ℕ} {P : SortedProbDist n}
    {F F' : List (WTree n)} (hF : ∀ t ∈ F, t.ValidWeights P) (hm : IsHuffmanMerge k F F') :
    ∀ t ∈ F', t.ValidWeights P := by
  obtain ⟨chosen, rest, hperm, _, _, hperm'⟩ := hm
  intro t ht
  rw [hperm'.mem_iff, List.mem_cons] at ht
  rcases ht with rfl | ht_rest
  · exact WTree.ValidWeights.node chosen fun c hc ↦
      hF c (hperm.mem_iff.mpr (List.mem_append_left rest hc))
  · exact hF t (hperm.mem_iff.mpr (List.mem_append_right chosen ht_rest))

/-- Every tree in a reachable `IsHuffmanForest D P F` has valid weights under `P`. -/
lemma isHuffmanForest_validWeights {D n : ℕ} {P : SortedProbDist n} {F : List (WTree n)}
    (hF : IsHuffmanForest D P F) : ∀ t ∈ F, t.ValidWeights P := by
  induction hF with
  | init =>
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    exact WTree.ValidWeights.leaf i
  | first hF₁ hm =>
    refine isHuffmanMerge_validWeights (fun t ht ↦ ?_) hm
    rw [hF₁.mem_iff, List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    exact WTree.ValidWeights.leaf i
  | step _ _ _ hD ih => exact isHuffmanMerge_validWeights ih hD

/-- Any node `v` realizing a `WTree` inside `T` belongs to `T.nodes`. -/
lemma WTree.realizes_mem_nodes {D n : ℕ} {T : CodeTree D n} {τ : WTree n} {v : List (Fin D)}
    (hr : τ.Realizes T v) : v ∈ T.nodes := by
  cases hr with
  | leaf i _ => exact (T.leaf_isLeaf i).1
  | node _ _ _ hv _ _ _ => exact hv

/-- If `τ` has valid weights for `P` and realizes `v` in `T`, then `τ.weight = T.nodeProb P v`. -/
lemma WTree.realizes_weight_eq_nodeProb {D n : ℕ} {T : CodeTree D n} {P : SortedProbDist n}
    {τ : WTree n} {v : List (Fin D)} (hw : τ.ValidWeights P) (hr : τ.Realizes T v) :
    τ.weight = T.nodeProb P v := by
  induction hr with
  | leaf i w =>
    cases hw
    rw [WTree.weight, T.nodeProb_leaf]
  | node w cs v _ hint e _ ih =>
    cases hw with
    | node _ hcs =>
      rw [WTree.weight, T.nodeProb_eq_sum_children P hint]
      have hsum_list : (cs.map WTree.weight).sum =
          ∑ idx : Fin cs.length, (cs.get idx).weight := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rw [hsum_list]
      calc
        ∑ idx : Fin cs.length, (cs.get idx).weight
          = ∑ idx : Fin cs.length, T.nodeProb P (e idx).1 := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            exact ih idx (hcs _ (List.get_mem cs idx))
        _ = ∑ c ∈ T.children v, T.nodeProb P c := by
            rw [Equiv.sum_comp e (fun c : T.children v ↦ T.nodeProb P c.1),
              Finset.sum_coe_sort]

/-! ### Multiset selection of lowest probabilities -/

/-- Lowest-weight selection from `Fin n` under an antitone `P : SortedProbDist n` equals the
multiset of the last `m` entries `P(n - m), ..., P(n - 1)`. -/
lemma lowest_multiset_eq_tail {n m : ℕ} (P : SortedProbDist n) (hm : m ≤ n)
    {chosen rest : List (WTree n)}
    (hperm : (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)).Perm (chosen ++ rest))
    (hlen : chosen.length = m)
    (hle : ∀ t₁ ∈ chosen, ∀ t₂ ∈ rest, t₁.weight ≤ t₂.weight) :
    (↑(chosen.map WTree.weight) : Multiset ℝ) =
      (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P := by
  have hmap_all : (↑((chosen ++ rest).map WTree.weight) : Multiset ℝ) =
      Finset.univ.val.map P := by
    rw [← Multiset.coe_eq_coe.mpr (hperm.map WTree.weight), ← Multiset.map_coe]
    have hofFn : (↑(List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)) : Multiset (WTree n)) =
        Finset.univ.val.map (fun i : Fin n ↦ WTree.leaf i (P i)) := by
      simp [Fin.univ_def, List.ofFn_eq_map]
    rw [hofFn, Multiset.map_map]
    rfl
  let A : Multiset ℝ := ↑(chosen.map WTree.weight)
  let B : Multiset ℝ := ↑(rest.map WTree.weight)
  have hAB : A + B = Finset.univ.val.map P := by
    simpa [A, B, Multiset.coe_add] using hmap_all
  have hcardA : A.card = m := by simp [A, hlen]
  have hleAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    intro a ha b hb
    rw [Multiset.mem_coe, List.mem_map] at ha hb
    obtain ⟨t₁, ht₁, rfl⟩ := ha
    obtain ⟨t₂, ht₂, rfl⟩ := hb
    exact hle t₁ ht₁ t₂ ht₂
  let tailIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)
  let headIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < n - m)
  have hdisj : Disjoint tailIdx headIdx :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hunion : tailIdx ∪ headIdx = Finset.univ := by
    ext i
    simp only [tailIdx, headIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt (n - m) i.1)
  have hcard_tail : tailIdx.card = m := by
    have hbij : tailIdx = (Finset.range m).attach.image
        (fun k ↦ (⟨n - m + k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) := by
      ext i
      have hi_lt : i.1 < n := i.2
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi
        refine ⟨i.1 - (n - m), by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, hk, rfl⟩
        dsimp; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg Fin.val hab
      dsimp at this
      exact Subtype.ext (by omega)
  let C : Multiset ℝ := tailIdx.val.map P
  let E : Multiset ℝ := headIdx.val.map P
  have hCE : C + E = Finset.univ.val.map P := by
    have hval : tailIdx.val + headIdx.val = (Finset.univ : Finset (Fin n)).val := by
      rw [← Finset.disjUnion_val (s := tailIdx) (t := headIdx) (h := hdisj),
        Finset.disjUnion_eq_union, hunion]
    rw [← Multiset.map_add, hval]
  have hcardC : C.card = m := by simp [C, hcard_tail]
  have hleCE : ∀ c ∈ C, ∀ e ∈ E, c ≤ e := by
    intro c hc e he
    rw [Multiset.mem_map] at hc he
    obtain ⟨i, hi, rfl⟩ := hc
    obtain ⟨j, hj, rfl⟩ := he
    simp only [tailIdx, headIdx, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hj
    exact P.antitone (Fin.le_def.mpr (by omega))
  have hAC_eq : A + B = C + E := hAB.trans hCE.symm
  have hle_AC : A ≤ C := by
    rw [Multiset.le_iff_count]
    intro x
    by_contra hlt
    push Not at hlt
    have hxA : x ∈ A := Multiset.count_pos.mp (by omega)
    have hcnt : A.count x + B.count x = C.count x + E.count x := by
      simpa using congrArg (Multiset.count x) hAC_eq
    have hxE : x ∈ E := Multiset.count_pos.mp (by omega)
    have hcard_sub : (C - A).card = (A - C).card := by
      have h1 := congrArg Multiset.card (Multiset.sub_add_inter C A)
      have h2 := congrArg Multiset.card (Multiset.sub_add_inter A C)
      simp only [Multiset.card_add, Multiset.inter_comm A C] at h1 h2
      omega
    have hpos_sub : 0 < (C - A).card := by
      rw [hcard_sub, Multiset.card_pos_iff_exists_mem]
      exact ⟨x, Multiset.mem_sub.mpr hlt⟩
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_sub
    have hy_lt : A.count y < C.count y := Multiset.mem_sub.mp hy
    have hyC : y ∈ C := Multiset.count_pos.mp (by omega)
    have hcnty : A.count y + B.count y = C.count y + E.count y := by
      simpa using congrArg (Multiset.count y) hAC_eq
    have hyB : y ∈ B := Multiset.count_pos.mp (by omega)
    have hxy : x ≤ y := hleAB x hxA y hyB
    have hyx : y ≤ x := hleCE y hyC x hxE
    have hxy_eq : x = y := le_antisymm hxy hyx
    subst hxy_eq
    omega
  exact Multiset.eq_of_le_of_card_le hle_AC (by rw [hcardA, hcardC])

/-! ### Chronological merge trace of a Huffman forest -/

/-- Chronological list of `(parent, chosenChildren)` merges along a Huffman forest derivation. -/
inductive IsHuffmanTrace (D : ℕ) {n : ℕ} (P : SortedProbDist n) :
    List (WTree n) → List (WTree n × List (WTree n)) → Prop
  | init : IsHuffmanTrace D P (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)) []
  | first {F₁ chosen rest F₂ : List (WTree n)}
      (hF₁ : F₁.Perm (List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)))
      (hperm : F₁.Perm (chosen ++ rest))
      (hlen : chosen.length = huffmanFirstMergeSize D n)
      (hle : ∀ t₁ ∈ chosen, ∀ t₂ ∈ rest, t₁.weight ≤ t₂.weight)
      (hF₂ : F₂.Perm (WTree.node (chosen.map WTree.weight).sum chosen :: rest)) :
      IsHuffmanTrace D P F₂ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]
  | step {F chosen rest F' : List (WTree n)} {trace : List (WTree n × List (WTree n))}
      (htr : IsHuffmanTrace D P F trace)
      (hnotInit : F.length < n) (hgt : 1 < F.length)
      (hperm : F.Perm (chosen ++ rest))
      (hlen : chosen.length = D)
      (hle : ∀ t₁ ∈ chosen, ∀ t₂ ∈ rest, t₁.weight ≤ t₂.weight)
      (hF' : F'.Perm (WTree.node (chosen.map WTree.weight).sum chosen :: rest)) :
      IsHuffmanTrace D P F' (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)])

/-- Every reachable `IsHuffmanForest D P F` admits a chronological `IsHuffmanTrace`. -/
lemma isHuffmanForest_exists_trace {D n : ℕ} {P : SortedProbDist n} {F : List (WTree n)}
    (hF : IsHuffmanForest D P F) : ∃ trace, IsHuffmanTrace D P F trace := by
  induction hF with
  | init => exact ⟨[], IsHuffmanTrace.init⟩
  | first hF₁ hm =>
    obtain ⟨chosen, rest, hperm, hlen, hle, hF₂⟩ := hm
    exact ⟨_, IsHuffmanTrace.first hF₁ hperm hlen hle hF₂⟩
  | step _ hnotInit hgt hD ih =>
    obtain ⟨trace, htr⟩ := ih
    obtain ⟨chosen, rest, hperm, hlen, hle, hF'⟩ := hD
    exact ⟨_, IsHuffmanTrace.step htr hnotInit hgt hperm hlen hle hF'⟩

/-- All internal `(parent, children)` pairs inside a `WTree n` listed bottom-up. -/
def WTree.internalPairs {n : ℕ} : WTree n → List (WTree n × List (WTree n))
  | .leaf _ _ => []
  | .node w cs => (cs.map WTree.internalPairs).flatten ++ [(WTree.node w cs, cs)]

@[simp]
lemma WTree.internalPairs_leaf {n : ℕ} (i : Fin n) (w : ℝ) :
    (WTree.leaf i w).internalPairs = [] := by
  simp only [WTree.internalPairs]

@[simp]
lemma WTree.internalPairs_node {n : ℕ} (w : ℝ) (cs : List (WTree n)) :
    (WTree.node w cs).internalPairs =
      (cs.map WTree.internalPairs).flatten ++ [(WTree.node w cs, cs)] := by
  simp only [WTree.internalPairs]

/-- Any `IsHuffmanTrace` whose resulting forest has fewer than `n` trees is nonempty. -/
lemma IsHuffmanTrace.length_pos_of_lt {D n : ℕ} {P : SortedProbDist n} {F : List (WTree n)}
    {trace : List (WTree n × List (WTree n))} (htr : IsHuffmanTrace D P F trace)
    (hlt : F.length < n) : 0 < trace.length := by
  cases htr with
  | init => simp at hlt
  | first => simp
  | step => simp

/-- Structural, weight-monotonicity, and first-merge invariants along any `IsHuffmanTrace`. -/
lemma isHuffmanTrace_invariants {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n) {P : SortedProbDist n}
    {F : List (WTree n)} {trace : List (WTree n × List (WTree n))}
    (htr : IsHuffmanTrace D P F trace) :
    1 ≤ F.length ∧ F.length ≤ n ∧ (F.length < n → (D - 1) ∣ (F.length - 1)) ∧
    (∀ t ∈ F, t.ValidWeights P) ∧
    (F.map WTree.internalPairs).flatten.Perm trace ∧
    (∀ e ∈ trace, ∀ t ∈ F, ∀ c ∈ e.2, c.weight ≤ t.weight) ∧
    (∀ i j : Fin trace.length, i < j →
      ∀ c₁ ∈ (trace.get i).2, ∀ c₂ ∈ (trace.get j).2, c₁.weight ≤ c₂.weight) ∧
    (∀ (hpos : 0 < trace.length),
      (trace.get ⟨0, hpos⟩).2.length = huffmanFirstMergeSize D n ∧
      (↑((trace.get ⟨0, hpos⟩).2.map WTree.weight) : Multiset ℝ) =
        (Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1)).val.map P ∧
      ∀ k : Fin trace.length, 1 ≤ k.1 → (trace.get k).2.length = D) := by
  induction htr with
  | init =>
    have hflat_init :
        ((List.ofFn fun i : Fin n ↦ WTree.leaf i (P i)).map WTree.internalPairs).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rw [List.mem_map] at hl
      obtain ⟨t, ht, rfl⟩ := hl
      rw [List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      simp
    refine ⟨by simp; omega, by simp, fun hlt ↦ by simp at hlt, ?_, by rw [hflat_init], ?_, ?_, ?_⟩
    · intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      exact WTree.ValidWeights.leaf i
    · intro e he; simp at he
    · intro i; exact Fin.elim0 i
    · intro hpos; simp at hpos
  | @first F₁ chosen rest F₂ hF₁ hperm hlen hle hF₂ =>
    let m := huffmanFirstMergeSize D n
    have hm2 : 2 ≤ m := two_le_huffmanFirstMergeSize D n
    have hmD : m ≤ D := huffmanFirstMergeSize_le hD n
    have hdvd : (D - 1) ∣ (n - m) := dvd_sub_huffmanFirstMergeSize (D := D) hn
    have hF₁_len : F₁.length = n := by rw [hF₁.length_eq, List.length_ofFn]
    have hcr_len : chosen.length + rest.length = n := by
      rw [← List.length_append, ← hperm.length_eq, hF₁_len]
    have hmn : m ≤ n := by omega
    have hF₂_len : F₂.length = rest.length + 1 := by
      rw [hF₂.length_eq, List.length_cons]
    have hwF₁ : ∀ t ∈ F₁, t.ValidWeights P := by
      intro t ht
      rw [hF₁.mem_iff, List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      exact WTree.ValidWeights.leaf i
    have hw_chosen : ∀ c ∈ chosen, c.ValidWeights P := fun c hc ↦
      hwF₁ c (hperm.mem_iff.mpr (List.mem_append_left rest hc))
    have hw_rest : ∀ r ∈ rest, r.ValidWeights P := fun r hr ↦
      hwF₁ r (hperm.mem_iff.mpr (List.mem_append_right chosen hr))
    have hwF₂ : ∀ t ∈ F₂, t.ValidWeights P := by
      intro t ht
      rw [hF₂.mem_iff, List.mem_cons] at ht
      rcases ht with rfl | hr
      · exact WTree.ValidWeights.node chosen hw_chosen
      · exact hw_rest t hr
    have hchosen_leaf : ∀ c ∈ chosen, c.internalPairs = [] := by
      intro c hc
      have hc_mem : c ∈ List.ofFn fun i : Fin n ↦ WTree.leaf i (P i) :=
        hF₁.mem_iff.mp (hperm.mem_iff.mpr (List.mem_append_left rest hc))
      rw [List.mem_ofFn] at hc_mem
      obtain ⟨i, rfl⟩ := hc_mem
      simp
    have hrest_leaf : ∀ r ∈ rest, r.internalPairs = [] := by
      intro r hr
      have hr_mem : r ∈ List.ofFn fun i : Fin n ↦ WTree.leaf i (P i) :=
        hF₁.mem_iff.mp (hperm.mem_iff.mpr (List.mem_append_right chosen hr))
      rw [List.mem_ofFn] at hr_mem
      obtain ⟨i, rfl⟩ := hr_mem
      simp
    have hpairs : (F₂.map WTree.internalPairs).flatten.Perm
        [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)] := by
      have h1 : (F₂.map WTree.internalPairs).flatten.Perm
          ((WTree.node (chosen.map WTree.weight).sum chosen :: rest).map
            WTree.internalPairs).flatten := (hF₂.map WTree.internalPairs).flatten
      refine h1.trans ?_
      simp only [List.map_cons, WTree.internalPairs, List.flatten_cons]
      have hflat_c : (chosen.map WTree.internalPairs).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rw [List.mem_map] at hl
        obtain ⟨c, hc, rfl⟩ := hl
        exact hchosen_leaf c hc
      have hflat_r : (rest.map WTree.internalPairs).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rw [List.mem_map] at hl
        obtain ⟨r, hr, rfl⟩ := hl
        exact hrest_leaf r hr
      rw [hflat_c, hflat_r]
      simp
    have htail_ms : (↑(chosen.map WTree.weight) : Multiset ℝ) =
        (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).val.map P :=
      lowest_multiset_eq_tail P hmn (hF₁.symm.trans hperm) hlen hle
    refine ⟨by omega, by omega, fun _ ↦ ?_, hwF₂, hpairs, ?_, ?_, ?_⟩
    · have : F₂.length - 1 = n - m := by omega
      rw [this]; exact hdvd
    · intro e he t ht c hc
      simp only [List.mem_singleton] at he
      subst he
      rw [hF₂.mem_iff, List.mem_cons] at ht
      rcases ht with rfl | hr
      · rw [WTree.weight]
        exact List.single_le_sum (fun x hx ↦ by
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
          exact WTree.validWeights_nonneg (hw_chosen c' hc')) c.weight (List.mem_map_of_mem hc)
      · exact hle c hc t hr
    · intro i j hij
      have hi := i.2
      have hj := j.2
      simp only [List.length_singleton] at hi hj
      omega
    · intro _
      exact ⟨hlen, htail_ms, fun k hk ↦ by simp at hk⟩
  | @step F chosen rest F' trace htr hnotInit hgt hperm hlen hle hF' ih =>
    obtain ⟨hF1, hFn, hdvdF, hwF, hpairs, hmono_F, hmono_tr, hfirst_tr⟩ := ih
    have hcr_len : D + rest.length = F.length := by
      rw [← hlen, ← List.length_append, ← hperm.length_eq]
    have hF'_len : F'.length = rest.length + 1 := by
      rw [hF'.length_eq, List.length_cons]
    have hw_chosen : ∀ c ∈ chosen, c.ValidWeights P := fun c hc ↦
      hwF c (hperm.mem_iff.mpr (List.mem_append_left rest hc))
    have hw_rest : ∀ r ∈ rest, r.ValidWeights P := fun r hr ↦
      hwF r (hperm.mem_iff.mpr (List.mem_append_right chosen hr))
    have hwF' : ∀ t ∈ F', t.ValidWeights P := by
      intro t ht
      rw [hF'.mem_iff, List.mem_cons] at ht
      rcases ht with rfl | hr
      · exact WTree.ValidWeights.node chosen hw_chosen
      · exact hw_rest t hr
    have hpairs' : (F'.map WTree.internalPairs).flatten.Perm
        (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]) := by
      have h1 : (F'.map WTree.internalPairs).flatten.Perm
          ((WTree.node (chosen.map WTree.weight).sum chosen :: rest).map
            WTree.internalPairs).flatten := (hF'.map WTree.internalPairs).flatten
      have h2 : ((chosen.map WTree.internalPairs).flatten ++
          (rest.map WTree.internalPairs).flatten).Perm trace := by
        rw [← List.flatten_append, ← List.map_append]
        exact ((hperm.symm.map WTree.internalPairs).flatten).trans hpairs
      refine h1.trans ?_
      simp only [List.map_cons, WTree.internalPairs, List.flatten_cons, List.append_assoc]
      have hperm_mid : ((chosen.map WTree.internalPairs).flatten ++
          ((WTree.node (chosen.map WTree.weight).sum chosen, chosen) ::
            (rest.map WTree.internalPairs).flatten)).Perm
          ((chosen.map WTree.internalPairs).flatten ++
            (rest.map WTree.internalPairs).flatten ++
            [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]) := by
        simpa [List.append_assoc] using
          ((List.perm_cons_append_cons (WTree.node (chosen.map WTree.weight).sum chosen, chosen)
            (by simp : (rest.map WTree.internalPairs).flatten.Perm
              ((rest.map WTree.internalPairs).flatten ++ []))).append_left
            (chosen.map WTree.internalPairs).flatten)
      exact hperm_mid.trans (h2.append_right _)
    refine ⟨by omega, by omega, fun _ ↦ ?_, hwF', hpairs', ?_, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hdvdF hnotInit
      have hq0 : q ≠ 0 := by
        intro hzero
        subst hzero
        simp at hq
        omega
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      refine ⟨q - 1, ?_⟩
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    · intro e he t ht c hc
      rw [List.mem_append, List.mem_singleton] at he
      rw [hF'.mem_iff, List.mem_cons] at ht
      rcases he with he_tr | rfl
      · rcases ht with rfl | hr
        · rw [WTree.weight]
          have hch_ne : chosen ≠ [] := by intro hnil; simp [hnil] at hlen; omega
          obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil chosen hch_ne
          have hle1 : c.weight ≤ c₀.weight :=
            hmono_F e he_tr c₀ (hperm.mem_iff.mpr (List.mem_append_left rest hc₀)) c hc
          have hle2 : c₀.weight ≤ (chosen.map WTree.weight).sum :=
            List.single_le_sum (fun x hx ↦ by
              obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
              exact WTree.validWeights_nonneg (hw_chosen c' hc')) c₀.weight
              (List.mem_map_of_mem hc₀)
          linarith
        · exact hmono_F e he_tr t (hperm.mem_iff.mpr (List.mem_append_right chosen hr)) c hc
      · rcases ht with rfl | hr
        · rw [WTree.weight]
          exact List.single_le_sum (fun x hx ↦ by
            obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
            exact WTree.validWeights_nonneg (hw_chosen c' hc')) c.weight (List.mem_map_of_mem hc)
        · exact hle c hc t hr
    · intro i j hij c₁ hc₁ c₂ hc₂
      have hj_lt_len := j.2
      simp only [List.length_append, List.length_singleton] at hij hj_lt_len
      by_cases hj : j.1 < trace.length
      · have hi : i.1 < trace.length := by omega
        have hget_i : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get i =
            trace.get ⟨i.1, hi⟩ := List.getElem_append_left hi
        have hget_j : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get j =
            trace.get ⟨j.1, hj⟩ := List.getElem_append_left hj
        rw [hget_i] at hc₁
        rw [hget_j] at hc₂
        exact hmono_tr ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by simp; omega) c₁ hc₁ c₂ hc₂
      · have hj_eq : j.1 = trace.length := by omega
        have hi : i.1 < trace.length := by omega
        have hget_i : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get i =
            trace.get ⟨i.1, hi⟩ := List.getElem_append_left hi
        have hget_j : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get j =
            (WTree.node (chosen.map WTree.weight).sum chosen, chosen) := by
          simp only [List.get_eq_getElem, hj_eq]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hget_i] at hc₁
        rw [hget_j] at hc₂
        exact hmono_F (trace.get ⟨i.1, hi⟩) (List.get_mem trace ⟨i.1, hi⟩) c₂
          (hperm.mem_iff.mpr (List.mem_append_left rest hc₂)) c₁ hc₁
    · intro hpos
      have hpos0 : 0 < trace.length := htr.length_pos_of_lt hnotInit
      obtain ⟨h0_len, h0_ms, hk_len⟩ := hfirst_tr hpos0
      have hget0 : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get
          ⟨0, hpos⟩ = trace.get ⟨0, hpos0⟩ := List.getElem_append_left hpos0
      refine ⟨by rw [hget0]; exact h0_len, by rw [hget0]; exact h0_ms, fun k hk ↦ ?_⟩
      by_cases hkt : k.1 < trace.length
      · have hgetk : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get k =
            trace.get ⟨k.1, hkt⟩ := List.getElem_append_left hkt
        rw [hgetk]
        exact hk_len ⟨k.1, hkt⟩ hk
      · have hkeq : k.1 = trace.length := by
          have := k.2
          simp only [List.length_append, List.length_singleton] at this
          omega
        have hgetk : (trace ++ [(WTree.node (chosen.map WTree.weight).sum chosen, chosen)]).get k =
            (WTree.node (chosen.map WTree.weight).sum chosen, chosen) := by
          simp only [List.get_eq_getElem, hkeq]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hgetk]
        exact hlen

end Papers.arxiv_1903_03755
