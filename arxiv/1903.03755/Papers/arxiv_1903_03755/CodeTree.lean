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

public import PaperLib.InformationTheory.Entropy.MajorizationLattice
public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $D$-ary Code Trees, Node Probabilities, and Expected Length

This module formalizes finite $D$-ary code trees as subtrees of the infinite $D$-ary rooted tree
$T_\infty = (\mathrm{Fin}\,D)^*$, node probability assignments, expected codeword length
(including its characterization as the sum of internal-node probabilities), the minimum expected
length functional $\mathcal{L}_D(P)$, optimal code trees, and points of maximum.

## Main declarations

- `Papers.arxiv_1903_03755.huffmanFirstMergeSize`: unique integer $m \in \{2, \dots, D\}$ with
  $(D - 1) \mid (n - m)$ for $D \ge 2$ and $n \ge 2$.
- `Papers.arxiv_1903_03755.CodeTree`: finite prefix-closed $D$-ary tree in $(\mathrm{Fin}\,D)^*$
  with $n$ leaves indexed by `Fin n`.
- `Papers.arxiv_1903_03755.CodeTree.nodeProb`,
  `Papers.arxiv_1903_03755.CodeTree.expectedLength`,
  `Papers.arxiv_1903_03755.CodeTree.lengthSeq`: node probability assignment, expected codeword
  length, and nondecreasing length sequence.
- `Papers.arxiv_1903_03755.minExpectedLength`, `Papers.arxiv_1903_03755.IsOptimalTree`,
  `Papers.arxiv_1903_03755.IsPointOfMax`: minimum expected length $\mathcal{L}_D(P)$, optimal
  code trees, and points of maximum.

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 1: `minExpectedLength`, `IsPointOfMax`.
- Section 2: `huffmanFirstMergeSize`, `CodeTree`,
  `CodeTree.nodeProb`, `CodeTree.expectedLength`, `CodeTree.expectedLength_eq_sum_internal`,
  `CodeTree.lengthSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Initial merge size in the $D$-ary Huffman algorithm -/

/-- The unique integer $m \in \{2, \dots, D\}$ such that $(D - 1) \mid (n - m)$ when $D \ge 2$ and
$n \ge 2$. -/
def huffmanFirstMergeSize (D n : ℕ) : ℕ :=
  2 + (n - 2) % (D - 1)

/-- Definitional unfolding of `huffmanFirstMergeSize`. -/
lemma huffmanFirstMergeSize_def (D n : ℕ) :
    huffmanFirstMergeSize D n = 2 + (n - 2) % (D - 1) := rfl

/-- For $D \ge 2$, `huffmanFirstMergeSize D n` is at least $2$. -/
lemma two_le_huffmanFirstMergeSize (D n : ℕ) : 2 ≤ huffmanFirstMergeSize D n :=
  Nat.le_add_right 2 _

/-- For $D \ge 2$, `huffmanFirstMergeSize D n` is at most $D$. -/
lemma huffmanFirstMergeSize_le {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    huffmanFirstMergeSize D n ≤ D := by
  have hD1 : 0 < D - 1 := by omega
  have hmod : (n - 2) % (D - 1) < D - 1 := Nat.mod_lt _ hD1
  rw [huffmanFirstMergeSize_def]
  omega

/-- For $D \ge 2$ and $n \ge 2$, $D - 1$ divides $n - \mathrm{huffmanFirstMergeSize}\, D\, n$. -/
lemma dvd_sub_huffmanFirstMergeSize {D n : ℕ} (hn : 2 ≤ n) :
    (D - 1) ∣ (n - huffmanFirstMergeSize D n) := by
  have hmod : (n - 2) % (D - 1) ≤ n - 2 := Nat.mod_le _ _
  have hdiv : (D - 1) * ((n - 2) / (D - 1)) + (n - 2) % (D - 1) = n - 2 :=
    Nat.div_add_mod (n - 2) (D - 1)
  refine ⟨(n - 2) / (D - 1), ?_⟩
  rw [huffmanFirstMergeSize_def]
  omega

/-- Uniqueness of $m \in \{2, \dots, D\}$ such that $(D - 1) \mid (n - m)$ in $\mathbb{Z}$ for
$D \ge 2, n \ge 2$. -/
theorem eq_huffmanFirstMergeSize {D n m : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hm2 : 2 ≤ m) (hmD : m ≤ D) (hdvd : ((D - 1 : ℤ)) ∣ ((n : ℤ) - (m : ℤ))) :
    m = huffmanFirstMergeSize D n := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_nonneg : 0 ≤ k := by nlinarith
  lift k to ℕ using hk_nonneg
  have hk' : (n : ℤ) - (m : ℤ) = (((D - 1) * k : ℕ) : ℤ) := by
    push_cast [show 1 ≤ D by omega]
    exact hk
  have h1 : n - 2 = (D - 1) * k + (m - 2) := by omega
  have hmod : (n - 2) % (D - 1) = m - 2 := by
    rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [huffmanFirstMergeSize_def]
  omega

private lemma sub_one_dvd_pow_sub_one (D j : ℕ) : (D - 1) ∣ (D ^ j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases eq_or_ne D 0 with rfl | hD0
    · simp
    · obtain ⟨q, hq⟩ := ih
      have hpow : 1 ≤ D ^ j := Nat.one_le_pow j D (Nat.pos_of_ne_zero hD0)
      have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
      refine ⟨q * D + 1, ?_⟩
      calc
        D ^ (j + 1) - 1 = (D ^ j - 1) * D + (D - 1) := by
          rw [pow_succ, Nat.sub_mul, one_mul]
          have : D ≤ D ^ j * D := Nat.le_mul_of_pos_left D hpow
          omega
        _ = ((D - 1) * q) * D + (D - 1) := by rw [hq]
        _ = (D - 1) * (q * D + 1) := by ring

/-- When $n = D^k$ with $k \ge 1$ and $D \ge 2$, `huffmanFirstMergeSize D (D ^ k) = D`. -/
lemma huffmanFirstMergeSize_pow {D k : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k) :
    huffmanFirstMergeSize D (D ^ k) = D := by
  have hn : 2 ≤ D ^ k := by
    calc
      2 ≤ D := hD
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ k := Nat.pow_le_pow_right (by omega) hk
  refine (eq_huffmanFirstMergeSize hD hn hD le_rfl ?_).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 j, pow_succ]
  obtain ⟨q, hq⟩ := sub_one_dvd_pow_sub_one D j
  have hpow_pos : 1 ≤ D ^ j := Nat.one_le_pow j D (by omega)
  refine ⟨((D * q : ℕ) : ℤ), ?_⟩
  have hnat : D ^ j * D - D = (D - 1) * (D * q) := by
    calc
      D ^ j * D - D = D * (D ^ j - 1) := by rw [mul_comm, Nat.mul_sub_one]
      _ = D * ((D - 1) * q) := by rw [hq]
      _ = (D - 1) * (D * q) := by ring
  have hle : D ≤ D ^ j * D := Nat.le_mul_of_pos_left D hpow_pos
  zify [hle, show 1 ≤ D by omega] at hnat
  exact hnat

/-! ### Finite $D$-ary code trees in $T_\infty = (\mathrm{Fin}\, D)^*$ -/

/-- A finite $D$-ary code tree with $n$ leaves, represented as a finite prefix-closed set of
nodes in $T_\infty = (\mathrm{Fin}\, D)^*$ equipped with a bijective leaf assignment `Fin n ↪`. -/
@[ext]
structure CodeTree (D n : ℕ) where
  /-- Finite set of words in $(\mathrm{Fin}\, D)^*$ forming the tree. -/
  nodes : Finset (List (Fin D))
  /-- The root word `[]` belongs to `nodes`. -/
  root_mem : [] ∈ nodes
  /-- Prefix-closedness of `nodes`. -/
  prefix_closed : ∀ ⦃u v : List (Fin D)⦄, v ∈ nodes → u <+: v → u ∈ nodes
  /-- Bijective assignment of the $n$ source indices to leaves of the tree. -/
  leaf : Fin n ↪ List (Fin D)
  /-- Every assigned leaf belongs to `nodes` and has no children in `nodes`. -/
  leaf_isLeaf : ∀ i : Fin n, leaf i ∈ nodes ∧ ∀ a : Fin D, leaf i ++ [a] ∉ nodes
  /-- Every childless node of `nodes` is assigned to some source index. -/
  isLeaf_mem_range : ∀ v ∈ nodes, (∀ a : Fin D, v ++ [a] ∉ nodes) → v ∈ Set.range leaf

namespace CodeTree

variable {D n : ℕ}

/-- A node `v` is a leaf of `T` if `v ∈ T.nodes` and `v` has no children in `T.nodes`. -/
def isLeaf (T : CodeTree D n) (v : List (Fin D)) : Prop :=
  v ∈ T.nodes ∧ ∀ a : Fin D, v ++ [a] ∉ T.nodes

/-- Unfolding of `CodeTree.isLeaf`. -/
lemma isLeaf_def (T : CodeTree D n) (v : List (Fin D)) :
    T.isLeaf v = (v ∈ T.nodes ∧ ∀ a : Fin D, v ++ [a] ∉ T.nodes) := rfl

/-- Equivalence characterization of `CodeTree.isLeaf`. -/
@[simp, grind =]
lemma isLeaf_iff (T : CodeTree D n) {v : List (Fin D)} :
    T.isLeaf v ↔ v ∈ T.nodes ∧ ∀ a : Fin D, v ++ [a] ∉ T.nodes := Iff.rfl

/-- A node `v` is an internal node of `T` if `v ∈ T.nodes` and `v` has at least one child in `T`. -/
def isInternal (T : CodeTree D n) (v : List (Fin D)) : Prop :=
  v ∈ T.nodes ∧ ∃ a : Fin D, v ++ [a] ∈ T.nodes

/-- Unfolding of `CodeTree.isInternal`. -/
lemma isInternal_def (T : CodeTree D n) (v : List (Fin D)) :
    T.isInternal v = (v ∈ T.nodes ∧ ∃ a : Fin D, v ++ [a] ∈ T.nodes) := rfl

/-- Equivalence characterization of `CodeTree.isInternal`. -/
@[simp, grind =]
lemma isInternal_iff (T : CodeTree D n) {v : List (Fin D)} :
    T.isInternal v ↔ v ∈ T.nodes ∧ ∃ a : Fin D, v ++ [a] ∈ T.nodes := Iff.rfl

/-- Every assigned leaf `T.leaf i` satisfies `T.isLeaf`. -/
lemma isLeaf_leaf (T : CodeTree D n) (i : Fin n) : T.isLeaf (T.leaf i) :=
  T.leaf_isLeaf i

/-- A node `v` is a leaf of `T` iff it lies in `Set.range T.leaf`. -/
theorem isLeaf_iff_mem_range (T : CodeTree D n) {v : List (Fin D)} :
    T.isLeaf v ↔ v ∈ Set.range T.leaf := by
  refine ⟨fun hv ↦ T.isLeaf_mem_range v hv.1 hv.2, ?_⟩
  rintro ⟨i, rfl⟩
  exact T.leaf_isLeaf i

/-- Every node in `T.nodes` is either a leaf or an internal node (exclusively). -/
lemma isLeaf_xor_isInternal (T : CodeTree D n) {v : List (Fin D)} (hv : v ∈ T.nodes) :
    Xor (T.isLeaf v) (T.isInternal v) := by
  by_cases hex : ∃ a : Fin D, v ++ [a] ∈ T.nodes
  · exact Or.inr ⟨⟨hv, hex⟩, fun hl ↦ let ⟨a, ha⟩ := hex; hl.2 a ha⟩
  · push Not at hex
    exact Or.inl ⟨⟨hv, hex⟩, fun hi ↦ let ⟨a, ha⟩ := hi.2; hex a ha⟩

/-- The leaf map `T.leaf : Fin n → List (Fin D)` is an injective prefix-free code. -/
theorem isPrefixFreeCode_leaf (T : CodeTree D n) : IsPrefixFreeCode T.leaf := by
  refine isPrefixFreeCode_iff_forall_prefix.mpr fun i j hpref ↦ ?_
  by_contra hne
  rcases hpref with ⟨t, ht⟩
  cases t with
  | nil =>
    rw [List.append_nil] at ht
    exact hne (T.leaf.injective ht)
  | cons a rest =>
    have hstep : T.leaf i ++ [a] <+: T.leaf j := ⟨rest, by simpa [List.append_assoc] using ht⟩
    have hmem : T.leaf i ++ [a] ∈ T.nodes := T.prefix_closed (T.leaf_isLeaf j).1 hstep
    exact (T.leaf_isLeaf i).2 a hmem

/-- Every node `v ∈ T.nodes` is a prefix of at least one leaf `T.leaf i`. -/
theorem exists_leaf_prefix (T : CodeTree D n) {v : List (Fin D)} (hv : v ∈ T.nodes) :
    ∃ i : Fin n, v <+: T.leaf i := by
  let ext : Finset (List (Fin D)) := T.nodes.filter (fun w ↦ v <+: w)
  have hext : ext.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, List.prefix_refl v⟩⟩
  obtain ⟨w, hw_mem, hw_max⟩ := ext.exists_max_image List.length hext
  obtain ⟨hw_nodes, hvw⟩ := Finset.mem_filter.mp hw_mem
  have hw_leaf : T.isLeaf w := by
    refine ⟨hw_nodes, fun a ha ↦ ?_⟩
    have hwa_ext : w ++ [a] ∈ ext :=
      Finset.mem_filter.mpr ⟨ha, hvw.trans ⟨[a], rfl⟩⟩
    have hlen := hw_max (w ++ [a]) hwa_ext
    simp at hlen
  obtain ⟨i, hi⟩ := (T.isLeaf_iff_mem_range).mp hw_leaf
  exact ⟨i, hi ▸ hvw⟩

/-- Every proper prefix of a node in `T.nodes` is an internal node of `T`. -/
lemma isInternal_of_strict_prefix (T : CodeTree D n) {u v : List (Fin D)} (hv : v ∈ T.nodes)
    (hpref : u <+: v) (hne : u ≠ v) : T.isInternal u := by
  refine ⟨T.prefix_closed hv hpref, ?_⟩
  rcases hpref with ⟨t, ht⟩
  cases t with
  | nil => exact absurd (by simpa using ht) hne
  | cons a rest =>
    exact ⟨a, T.prefix_closed hv ⟨rest, by simpa [List.append_assoc] using ht⟩⟩

/-- Children of node `v` in `T`. -/
def children (T : CodeTree D n) (v : List (Fin D)) : Finset (List (Fin D)) :=
  (Finset.univ.image (fun a : Fin D ↦ v ++ [a])).filter (· ∈ T.nodes)

/-- Membership characterization for `T.children v`. -/
@[simp, grind =]
lemma mem_children_iff (T : CodeTree D n) {v u : List (Fin D)} :
    u ∈ T.children v ↔ u ∈ T.nodes ∧ ∃ a : Fin D, v ++ [a] = u := by
  simp [children, and_comm]

/-- A node `v ∈ T.nodes` has at most `D` children. -/
lemma card_children_le (T : CodeTree D n) (v : List (Fin D)) :
    (T.children v).card ≤ D := by
  calc
    (T.children v).card ≤ (Finset.univ.image (fun a : Fin D ↦ v ++ [a])).card :=
      Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_image_le
    _ = D := Finset.card_fin D

/-- Node probability $p(v)$ in `T` under PMF `P`: sum of probabilities of leaves in the subtree
rooted at `v`. -/
def nodeProb (T : CodeTree D n) (P : SortedProbDist n) (v : List (Fin D)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v <+: T.leaf i), P i

/-- Unfolding of `CodeTree.nodeProb`. -/
lemma nodeProb_def (T : CodeTree D n) (P : SortedProbDist n) (v : List (Fin D)) :
    T.nodeProb P v = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v <+: T.leaf i), P i := rfl

/-- Node probability at the root `[]` equals $1$. -/
@[simp]
lemma nodeProb_nil (T : CodeTree D n) (P : SortedProbDist n) :
    T.nodeProb P [] = 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ ([] : List (Fin D)) <+: T.leaf i) =
      Finset.univ := by
    ext i; simp
  rw [nodeProb_def, hfilt, P.sum_eq_one]

/-- Node probability at leaf `T.leaf i` equals `P i`. -/
@[simp]
lemma nodeProb_leaf (T : CodeTree D n) (P : SortedProbDist n) (i : Fin n) :
    T.nodeProb P (T.leaf i) = P i := by
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ T.leaf i <+: T.leaf j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ (isPrefixFreeCode_iff_forall_prefix.mp T.isPrefixFreeCode_leaf i j h).symm,
      fun h ↦ h ▸ List.prefix_refl _⟩
  rw [nodeProb_def, hfilt, Finset.sum_singleton]

/-- Node probability is always nonnegative. -/
lemma nodeProb_nonneg (T : CodeTree D n) (P : SortedProbDist n) (v : List (Fin D)) :
    0 ≤ T.nodeProb P v :=
  Finset.sum_nonneg fun i _ ↦ P.nonneg i

/-- For a strictly positive PMF `P`, every node `v ∈ T.nodes` has strictly positive probability. -/
lemma nodeProb_pos (T : CodeTree D n) {P : SortedProbDist n} (hP : ∀ i, 0 < P i)
    {v : List (Fin D)} (hv : v ∈ T.nodes) : 0 < T.nodeProb P v := by
  obtain ⟨i, hi⟩ := T.exists_leaf_prefix hv
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ v <+: T.leaf j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact (hP i).trans_le (Finset.single_le_sum (fun j _ ↦ P.nonneg j) hmem)

/-- Prefix monotonicity of node probabilities: if `u <+: v` then
`T.nodeProb P v ≤ T.nodeProb P u`. -/
lemma nodeProb_le_of_prefix (T : CodeTree D n) (P : SortedProbDist n) {u v : List (Fin D)}
    (huv : u <+: v) : T.nodeProb P v ≤ T.nodeProb P u := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ P.nonneg i)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact huv.trans hi

/-- Recursion identity: the probability of an internal node equals the sum of the probabilities
of its children. -/
theorem nodeProb_eq_sum_children (T : CodeTree D n) (P : SortedProbDist n) {v : List (Fin D)}
    (hv : T.isInternal v) :
    T.nodeProb P v = ∑ u ∈ T.children v, T.nodeProb P u := by
  rw [nodeProb_def]
  have hpart : Finset.univ.filter (fun i : Fin n ↦ v <+: T.leaf i) =
      (T.children v).biUnion
        (fun u ↦ Finset.univ.filter (fun i : Fin n ↦ u <+: T.leaf i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_children_iff]
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        exfalso
        obtain ⟨a, ha⟩ := hv.2
        exact (T.leaf_isLeaf i).2 a (ht ▸ ha)
      | cons a rest =>
        have hmem : v ++ [a] ∈ T.nodes :=
          T.prefix_closed (T.leaf_isLeaf i).1 ⟨rest, by simpa [List.append_assoc] using ht⟩
        exact ⟨v ++ [a], ⟨hmem, a, rfl⟩, rest, by simpa [List.append_assoc] using ht⟩
    · rintro ⟨u, ⟨_, a, rfl⟩, hpref⟩
      exact List.IsPrefix.trans ⟨[a], rfl⟩ hpref
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [nodeProb_def]
  · intro u₁ hu₁ u₂ hu₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨_, a₁, rfl⟩ := (T.mem_children_iff).mp hu₁
    obtain ⟨_, a₂, h2⟩ := (T.mem_children_iff).mp hu₂
    subst h2
    obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨t₂, ht₂⟩ := (Finset.mem_filter.mp hi₂).2
    have heq : (v ++ [a₁]) ++ t₁ = (v ++ [a₂]) ++ t₂ := ht₁.trans ht₂.symm
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
      List.cons.injEq] at heq
    exact hne (by rw [heq.1])

/-- Expected codeword length of `T` under `P`:
$\sum_{i=0}^{n-1} P(i) \cdot \mathrm{length}(\mathrm{leaf}(i))$. -/
def expectedLength (T : CodeTree D n) (P : SortedProbDist n) : ℝ :=
  ∑ i : Fin n, P i * ((T.leaf i).length : ℝ)

/-- Unfolding of `CodeTree.expectedLength`. -/
lemma expectedLength_def (T : CodeTree D n) (P : SortedProbDist n) :
    T.expectedLength P = ∑ i : Fin n, P i * ((T.leaf i).length : ℝ) := rfl

/-- `CodeTree.expectedLength` agrees with `InformationTheory.expectedCodeLength` on `P.toPMF`. -/
theorem expectedLength_eq_expectedCodeLength (T : CodeTree D n) (P : SortedProbDist n) :
    T.expectedLength P = expectedCodeLength P.toPMF (fun i ↦ (T.leaf i).length) := by
  rw [expectedLength_def, expectedCodeLength_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hto : (P.toPMF i).toReal = P i := P.isProbDist.toReal_toPMF_apply i
  rw [hto]

/-- Expected length of `T` equals the sum of probabilities of all internal nodes (including the
root). -/
theorem expectedLength_eq_sum_internal (T : CodeTree D n) (P : SortedProbDist n) :
    T.expectedLength P =
      ∑ u ∈ by classical exact T.nodes.filter (fun u ↦ T.isInternal u), T.nodeProb P u := by
  classical
  let intNodes := T.nodes.filter (fun u ↦ T.isInternal u)
  have hlen : ∀ i : Fin n, ((T.leaf i).length : ℝ) =
      ∑ u ∈ intNodes, if u <+: T.leaf i then (1 : ℝ) else 0 := by
    intro i
    have hfilt : intNodes.filter (fun u ↦ u <+: T.leaf i) =
        (Finset.range (T.leaf i).length).image (fun k ↦ (T.leaf i).take k) := by
      ext u
      simp only [intNodes, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hu_int⟩, hpref⟩
        refine ⟨u.length, ?_, ?_⟩
        · have hle : u.length ≤ (T.leaf i).length := hpref.length_le
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hu_eq : u = T.leaf i := List.IsPrefix.eq_of_length hpref heq
          subst hu_eq
          obtain ⟨a, ha⟩ := hu_int.2
          exact (T.leaf_isLeaf i).2 a ha
        · rcases hpref with ⟨t, ht⟩
          rw [← ht]
          simp
      · rintro ⟨k, hk, rfl⟩
        have hpref : (T.leaf i).take k <+: T.leaf i := List.take_prefix k (T.leaf i)
        have hne : (T.leaf i).take k ≠ T.leaf i := by
          intro heq
          have := congrArg List.length heq
          simp [Nat.min_eq_left hk.le] at this
          omega
        have hint := T.isInternal_of_strict_prefix (T.leaf_isLeaf i).1 hpref hne
        exact ⟨⟨hint.1, hint⟩, hpref⟩
    have hsum_ite : (∑ u ∈ intNodes, if u <+: T.leaf i then (1 : ℝ) else 0) =
        ((intNodes.filter (fun u ↦ u <+: T.leaf i)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [hsum_ite, hfilt, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      have hla := congrArg List.length hab
      simp only [List.length_take] at hla
      omega
  calc
    T.expectedLength P =
        ∑ i : Fin n, P i * ∑ u ∈ intNodes, if u <+: T.leaf i then (1 : ℝ) else 0 := by
      simp_rw [expectedLength_def, hlen]
    _ = ∑ i : Fin n, ∑ u ∈ intNodes, if u <+: T.leaf i then P i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    _ = ∑ u ∈ intNodes, ∑ i : Fin n, if u <+: T.leaf i then P i else 0 := Finset.sum_comm
    _ = ∑ u ∈ intNodes, T.nodeProb P u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [nodeProb_def, Finset.sum_filter]

/-- Nondecreasing length sequence of `T`. -/
def lengthSeq (T : CodeTree D n) : Fin n → ℕ :=
  let f : Fin n → ℕ := fun i ↦ (T.leaf i).length
  f ∘ Tuple.sort f

/-- `CodeTree.lengthSeq` is monotone (nondecreasing). -/
lemma monotone_lengthSeq (T : CodeTree D n) : Monotone T.lengthSeq :=
  Tuple.monotone_sort (fun i ↦ (T.leaf i).length)

/-- Construct the `CodeTree` of prefix closures of an injective prefix-free code `c`. -/
def ofPrefixFreeCode {D n : ℕ} (hn : 1 ≤ n) (c : Fin n → List (Fin D))
    (hc : IsPrefixFreeCode c) : CodeTree D n where
  nodes := Finset.univ.biUnion (fun i : Fin n ↦ (c i).inits.toFinset)
  root_mem := by
    rw [Finset.mem_biUnion]
    exact ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩
  prefix_closed := by
    intro u v hv huv
    rw [Finset.mem_biUnion] at hv ⊢
    obtain ⟨i, _, hvi⟩ := hv
    simp only [List.mem_toFinset, List.mem_inits] at hvi ⊢
    exact ⟨i, Finset.mem_univ i, huv.trans hvi⟩
  leaf := ⟨c, hc.1⟩
  leaf_isLeaf := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, by simp⟩
    · intro a ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨j, _, hj⟩ := ha
      simp only [List.mem_toFinset, List.mem_inits] at hj
      have hij : i = j := isPrefixFreeCode_iff_forall_prefix.mp hc i j
        (List.IsPrefix.trans ⟨[a], rfl⟩ hj)
      subst hij
      have hlen := hj.length_le
      simp at hlen
  isLeaf_mem_range := by
    intro v hv hnochild
    rw [Finset.mem_biUnion] at hv
    obtain ⟨i, _, hvi⟩ := hv
    simp only [List.mem_toFinset, List.mem_inits] at hvi
    refine ⟨i, ?_⟩
    rcases hvi with ⟨t, ht⟩
    cases t with
    | nil => simpa using ht.symm
    | cons a rest =>
      exfalso
      refine hnochild a ?_
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [List.mem_toFinset, List.mem_inits]
      exact ⟨rest, by simpa [List.append_assoc] using ht⟩

@[simp]
lemma ofPrefixFreeCode_leaf {D n : ℕ} (hn : 1 ≤ n) (c : Fin n → List (Fin D))
    (hc : IsPrefixFreeCode c) (i : Fin n) :
    (ofPrefixFreeCode hn c hc).leaf i = c i := rfl

@[simp]
lemma mem_ofPrefixFreeCode_nodes {D n : ℕ} (hn : 1 ≤ n) (c : Fin n → List (Fin D))
    (hc : IsPrefixFreeCode c) (w : List (Fin D)) :
    w ∈ (ofPrefixFreeCode hn c hc).nodes ↔ ∃ i : Fin n, w <+: c i := by
  simp [ofPrefixFreeCode]

end CodeTree

/-! ### Minimum expected length $\mathcal{L}_D(P)$, optimal trees, and points of maximum -/

/-- The minimum expected length $\mathcal{L}_D(P)$ of a $D$-ary prefix-free code for `P`. -/
def minExpectedLength (D : ℕ) {n : ℕ} (P : SortedProbDist n) : ℝ :=
  sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
    IsPrefixFreeCode c ∧ L = expectedCodeLength P.toPMF (fun i ↦ (c i).length) }

/-- Unfolding of `minExpectedLength`. -/
lemma minExpectedLength_def (D : ℕ) {n : ℕ} (P : SortedProbDist n) :
    minExpectedLength D P = sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
      IsPrefixFreeCode c ∧ L = expectedCodeLength P.toPMF (fun i ↦ (c i).length) } := rfl

/-- The set of achievable prefix-free expected lengths is nonempty for $D \ge 2$. -/
lemma achievableExpectedLengths_nonempty {D n : ℕ} (hD : 2 ≤ D) (P : SortedProbDist n) :
    { L : ℝ | ∃ c : Fin n → List (Fin D),
      IsPrefixFreeCode c ∧ L = expectedCodeLength P.toPMF (fun i ↦ (c i).length) }.Nonempty := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hne_A : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hKraft : ∑ _i : Fin n, (1 / (Fintype.card (Fin D) : ℝ)) ^ n ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      one_div_pow, mul_one_div, div_le_one (pow_pos hD_pos n)]
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left hD n)))
  obtain ⟨c, hc, _⟩ :=
    @exists_isPrefixFreeCode_of_sum_le_one (Fin n) (Fin D) _ _ hne_A (fun _ : Fin n ↦ n) hKraft
  exact ⟨_, c, hc, rfl⟩

/-- The set of achievable prefix-free expected lengths is bounded below by $0$. -/
lemma achievableExpectedLengths_bddBelow (D : ℕ) {n : ℕ} (P : SortedProbDist n) :
    BddBelow { L : ℝ | ∃ c : Fin n → List (Fin D),
      IsPrefixFreeCode c ∧ L = expectedCodeLength P.toPMF (fun i ↦ (c i).length) } := by
  refine ⟨0, ?_⟩
  rintro L ⟨c, _, rfl⟩
  exact expectedCodeLength_nonneg _ _

/-- `minExpectedLength D P` is a lower bound for the expected length of every `CodeTree`. -/
theorem minExpectedLength_le_expectedLength {D n : ℕ} (T : CodeTree D n) (P : SortedProbDist n) :
    minExpectedLength D P ≤ T.expectedLength P := by
  rw [minExpectedLength_def, T.expectedLength_eq_expectedCodeLength]
  exact csInf_le (achievableExpectedLengths_bddBelow D P) ⟨T.leaf, T.isPrefixFreeCode_leaf, rfl⟩

/-- `minExpectedLength D P` is a lower bound for every injective prefix-free code `c`. -/
theorem minExpectedLength_le_expectedCodeLength {D n : ℕ} (P : SortedProbDist n)
    {c : Fin n → List (Fin D)} (hc : IsPrefixFreeCode c) :
    minExpectedLength D P ≤ expectedCodeLength P.toPMF (fun i ↦ (c i).length) :=
  csInf_le (achievableExpectedLengths_bddBelow D P) ⟨c, hc, rfl⟩

/-- A `CodeTree` `T` is optimal for `P` if `T.expectedLength P = minExpectedLength D P`. -/
def IsOptimalTree (D : ℕ) {n : ℕ} (P : SortedProbDist n) (T : CodeTree D n) : Prop :=
  T.expectedLength P = minExpectedLength D P

/-- Unfolding of `IsOptimalTree`. -/
lemma isOptimalTree_def (D : ℕ) {n : ℕ} (P : SortedProbDist n) (T : CodeTree D n) :
    IsOptimalTree D P T = (T.expectedLength P = minExpectedLength D P) := rfl

/-- Equivalence characterization of `IsOptimalTree`. -/
@[simp, grind =]
lemma isOptimalTree_iff (D : ℕ) {n : ℕ} (P : SortedProbDist n) (T : CodeTree D n) :
    IsOptimalTree D P T ↔ T.expectedLength P = minExpectedLength D P := Iff.rfl

/-- `P : SortedProbDist n` is a point of maximum of $\mathcal{L}_D$ among strictly positive PMFs
in $\mathcal{P}_n$ if $\mathcal{L}_D(Q) \le \mathcal{L}_D(P)$ for every strictly positive
$Q \in \mathcal{P}_n$. -/
def IsPointOfMax (D : ℕ) {n : ℕ} (P : SortedProbDist n) : Prop :=
  (∀ i : Fin n, 0 < P i) ∧
    ∀ Q : SortedProbDist n, (∀ i : Fin n, 0 < Q i) → minExpectedLength D Q ≤ minExpectedLength D P

/-- Unfolding of `IsPointOfMax`. -/
lemma isPointOfMax_def (D : ℕ) {n : ℕ} (P : SortedProbDist n) :
    IsPointOfMax D P = ((∀ i : Fin n, 0 < P i) ∧
      ∀ Q : SortedProbDist n, (∀ i : Fin n, 0 < Q i) →
        minExpectedLength D Q ≤ minExpectedLength D P) := rfl

/-- Equivalence characterization of `IsPointOfMax`. -/
@[simp, grind =]
lemma isPointOfMax_iff (D : ℕ) {n : ℕ} (P : SortedProbDist n) :
    IsPointOfMax D P ↔ (∀ i : Fin n, 0 < P i) ∧
      ∀ Q : SortedProbDist n, (∀ i : Fin n, 0 < Q i) →
        minExpectedLength D Q ≤ minExpectedLength D P := Iff.rfl

end Papers.arxiv_1903_03755
