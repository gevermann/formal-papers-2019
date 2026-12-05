module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Balanced Separators and Polynomial-Time Small Vertex-Separator Search

This module provides the two structural and algorithmic subroutines underlying the
fixed-parameter tractable Robertson–Seymour tree-decomposition approximation algorithm
(Cygan et al., *Parameterized Algorithms*, Section 7.6, Theorem 7.18):

1. **Balanced Separator and Three-Way Partition Theorems**:
   * `exists_balanced_bag`: every rooted tree decomposition `R` of `G` and finite vertex subset
     `W` admits a node `t` whose bag `R.bag t` leaves every connected component of `G - R.bag t`
     containing at most `|W| / 2` vertices of `W`.
   * `exists_balanced_three_way_separator`: if `G.treewidth ≤ k` and `X ⊆ W` has size `3 k + 4`,
     then `X` partitions into disjoint `(X₀, X₁, X₂)` with `|X₀| ≤ k + 1` and
     `1 ≤ |X₁|, |X₂| ≤ 2 k + 2` such that `X₁` and `X₂` are separated in `G[W]` by `X₀ ∪ S'` for
     some `S' ⊆ W \ X` of size at most `k + 1 - |X₀|`.
2. **Executable Unit-Capacity Augmenting-Path Vertex Separator (`findSmallSeparator`)**:
   * `findSmallSeparator_sound`: whenever `findSmallSeparator G U X₁ X₂ b = some S`, `S` is a
     duplicate-free subset of `U \ (X₁ ∪ X₂)` of length at most `b` separating `X₁` from `X₂`
     in `G[U]`.
   * `findSmallSeparator_complete`: whenever a vertex separator `T ⊆ U \ (X₁ ∪ X₂)` of size at
     most `b` exists (with `U, X₁, X₂` duplicate-free, `X₁, X₂ ⊆ U`, and `X₁ ∩ X₂ = ∅`),
     `findSmallSeparator G U X₁ X₂ b` returns `some S`.
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph Cslib.Complexity

/-! ### Vertex Separation Predicate -/

/-- `S` separates `X₁` from `X₂` inside the induced subgraph `G[U]`: no vertex of `X₁ ∩ (U \ S)`
can reach a vertex of `X₂ ∩ (U \ S)` in `G[U \ S]`. -/
@[expose] def SeparatesIn {V : Type*} (G : SimpleGraph V) (U X₁ X₂ S : Set V) : Prop :=
  ∀ u₁ (hu₁ : u₁ ∈ U \ S), u₁ ∈ X₁ → ∀ u₂ (hu₂ : u₂ ∈ U \ S), u₂ ∈ X₂ →
    ¬ (G.induce (U \ S)).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩

/-! ### Part 1: Balanced Separator Lemma on Rooted Tree Decompositions -/

/-- Node `j` lies in the rooted subtree of `t` in `R` if repeated `R.parent` steps reach `t`. -/
private def inSubtree {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) (t j : Fin (n + 1)) : Prop :=
  ∃ a : ℕ, R.parent^[a] j = t

private lemma inSubtree_zero {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) (j : Fin (n + 1)) : inSubtree R 0 j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := ih (R.parent j) (R.parent_lt j hj)
      exact ⟨a + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma inSubtree_split_of_ne {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) {t j : Fin (n + 1)}
    (h : inSubtree R t j) (hne : j ≠ t) :
    ∃ c : Fin (n + 1), c ≠ 0 ∧ R.parent c = t ∧ inSubtree R c j := by
  classical
  let a := Nat.find h
  have ha : R.parent^[a] j = t := Nat.find_spec h
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, Function.iterate_zero_apply] at ha
    exact hne ha
  let b := a - 1
  have hab : a = b + 1 := by omega
  let c := R.parent^[b] j
  have hpc : R.parent c = t := by
    calc R.parent c = R.parent^[b + 1] j := (Function.iterate_succ_apply' R.parent b j).symm
      _ = t := by rw [← hab, ha]
  have hct : c ≠ t := fun hct => Nat.find_min h (show b < a by omega) hct
  have hc0 : c ≠ 0 := by
    intro hc0
    have hp0 : R.parent c = 0 := hc0 ▸ R.parent_zero
    exact hct (hc0.trans (hp0.symm.trans hpc))
  exact ⟨c, hc0, hpc, b, rfl⟩

private lemma inSubtree_child_iff_top {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) {t c s : Fin (n + 1)} {v : V}
    (hpc : R.parent c = t) (hvt : v ∉ R.bag t) (hvs : v ∈ R.bag s) :
    inSubtree R c s ↔ inSubtree R c (R.top v) := by
  obtain ⟨p, hp⟩ := R.exists_iterate_eq_top hvs
  constructor
  · rintro ⟨b, hb⟩
    rcases le_or_gt p b with hpb | hbp
    · refine ⟨b - p, ?_⟩
      rw [← hp, ← Function.iterate_add_apply, show b - p + p = b by omega, hb]
    · exfalso
      have hmem : v ∈ R.bag (R.parent^[b + 1] s) :=
        R.mem_bag_parent_iterate hvs hp (by omega)
      rw [Function.iterate_succ_apply', hb, hpc] at hmem
      exact hvt hmem
  · rintro ⟨a, ha⟩
    exact ⟨a + p, by rw [Function.iterate_add_apply, hp, ha]⟩

private lemma reachable_inSubtree_child_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) {t c : Fin (n + 1)} (hpc : R.parent c = t)
    {u w : {x : V // x ∉ R.bag t}}
    (hreach : (G.induce {x | x ∉ R.bag t}).Reachable u w) :
    inSubtree R c (R.top u.1) ↔ inSubtree R c (R.top w.1) := by
  obtain ⟨wlk⟩ := hreach
  induction wlk with
  | nil => exact Iff.rfl
  | @cons x y _ hxy _ ih =>
    obtain ⟨s, hxs, hys⟩ := R.exists_adj_mem_bag hxy
    exact ((inSubtree_child_iff_top R hpc x.2 hxs).symm.trans
      (inSubtree_child_iff_top R hpc y.2 hys)).trans ih

/-- **Balanced Separator Lemma on Rooted Tree Decompositions**:
for any rooted tree decomposition `R` of `G` and any finite vertex set `W`, there is a tree node
`t` such that every connected component of `G - R.bag t` contains at most `W.card / 2` vertices
of `W`. -/
theorem exists_balanced_bag {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (R : G.RootedTreeDecomposition n) (W : Finset V) :
    ∃ t : Fin (n + 1), ∀ u : {x : V // x ∉ R.bag t},
      (@Finset.filter V (fun w =>
        ∃ hw : w ∉ R.bag t, (G.induce {x | x ∉ R.bag t}).Reachable u ⟨w, hw⟩)
        (Classical.decPred _) W).card ≤
        W.card / 2 := by
  classical
  have hdesc : ∀ d : ℕ, ∀ t : Fin (n + 1), n - t.1 ≤ d →
      (W.filter fun w => w ∉ R.bag t ∧ ¬ inSubtree R t (R.top w)).card ≤ W.card / 2 →
      ∃ t' : Fin (n + 1), ∀ u : {x : V // x ∉ R.bag t'},
        (W.filter fun w =>
          ∃ hw : w ∉ R.bag t', (G.induce {x | x ∉ R.bag t'}).Reachable u ⟨w, hw⟩).card ≤
          W.card / 2 := by
    intro d
    induction d with
    | zero =>
      intro t htd hout
      refine ⟨t, fun u => ?_⟩
      have hno_child : ∀ c : Fin (n + 1), c ≠ 0 → R.parent c = t → False := by
        intro c hc hpc
        have hlt : t < c := hpc ▸ R.parent_lt c hc
        omega
      refine (Finset.card_le_card fun w hw => ?_).trans hout
      obtain ⟨hwW, hwt, hreach⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hwW, hwt, fun hsub => ?_⟩
      have hne : R.top w ≠ t := fun heq => hwt (heq ▸ R.mem_bag_top w)
      obtain ⟨c, hc0, hpc, _⟩ := inSubtree_split_of_ne R hsub hne
      exact hno_child c hc0 hpc
    | succ d ih =>
      intro t htd hout
      by_cases hheavy : ∃ c : Fin (n + 1), c ≠ 0 ∧ R.parent c = t ∧
          W.card / 2 < (W.filter fun w => w ∉ R.bag t ∧ inSubtree R c (R.top w)).card
      · obtain ⟨c, hc0, hpc, hgt⟩ := hheavy
        have hlt : t < c := hpc ▸ R.parent_lt c hc0
        apply ih c (by omega)
        let A := W.filter fun w => w ∉ R.bag c ∧ ¬ inSubtree R c (R.top w)
        let B := W.filter fun w => w ∉ R.bag t ∧ inSubtree R c (R.top w)
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB =>
          (Finset.mem_filter.mp hwA).2.2 (Finset.mem_filter.mp hwB).2.2
        have hunion : A ∪ B ⊆ W :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le
          (Finset.card_le_card hunion)
        have hB : W.card / 2 + 1 ≤ B.card := hgt
        change A.card ≤ W.card / 2
        omega
      · push Not at hheavy
        refine ⟨t, fun u => ?_⟩
        by_cases hsub : inSubtree R t (R.top u.1)
        · have hne : R.top u.1 ≠ t := fun heq => by
            have hm := R.mem_bag_top u.1; rw [heq] at hm; exact u.2 hm
          obtain ⟨c, hc0, hpc, huc⟩ := inSubtree_split_of_ne R hsub hne
          refine (Finset.card_le_card fun w hw => ?_).trans (hheavy c hc0 hpc)
          obtain ⟨hwW, hwt, hreach⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr
            ⟨hwW, hwt, (reachable_inSubtree_child_iff R hpc hreach).mp huc⟩
        · refine (Finset.card_le_card fun w hw => ?_).trans hout
          obtain ⟨hwW, hwt, hreach⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨hwW, hwt, fun hwsub => ?_⟩
          have hne : R.top w ≠ t := fun heq => hwt (heq ▸ R.mem_bag_top w)
          obtain ⟨c, _, hpc, hwc⟩ := inSubtree_split_of_ne R hwsub hne
          have ⟨a, ha⟩ : inSubtree R c (R.top u.1) :=
            (reachable_inSubtree_child_iff R hpc hreach).mpr hwc
          exact hsub ⟨a + 1, by rw [Function.iterate_succ_apply', ha, hpc]⟩
  obtain ⟨t, ht⟩ := hdesc n 0 (by omega) (by
    have hempty : (W.filter fun w => w ∉ R.bag 0 ∧ ¬ inSubtree R 0 (R.top w)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w _ h => h.2 (inSubtree_zero R (R.top w))
    simp [hempty])
  exact ⟨t, fun u => by convert ht u⟩

/-- Greedy weight-grouping lemma for three-way balanced partitions (Cygan et al. Lemma 7.19):
if nonnegative integer weights `wt i ≤ (3 k + 4) / 2` sum to at least `2 k + 3`, some subset sums
into `[k + 2, 2 k + 2]`. -/
private lemma exists_subset_sum_between {ι : Type*} (s : Finset ι)
    (wt : ι → ℕ) (k : ℕ) (hmax : ∀ i ∈ s, wt i ≤ (3 * k + 4) / 2)
    (hsum : 2 * k + 3 ≤ ∑ i ∈ s, wt i) :
    ∃ P ⊆ s, k + 2 ≤ ∑ i ∈ P, wt i ∧ ∑ i ∈ P, wt i ≤ 2 * k + 2 := by
  classical
  by_cases hbig : ∃ i ∈ s, k + 2 ≤ wt i
  · obtain ⟨i, his, hge⟩ := hbig
    refine ⟨{i}, Finset.singleton_subset_iff.mpr his, by simpa using hge, ?_⟩
    have hle := hmax i his
    simp only [Finset.sum_singleton]
    omega
  · push Not at hbig
    have haux : ∀ t ⊆ s, ∑ i ∈ t, wt i ≤ k + 1 ∨
        ∃ P ⊆ t, k + 2 ≤ ∑ i ∈ P, wt i ∧ ∑ i ∈ P, wt i ≤ 2 * k + 2 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact Or.inl (by simp)
      | @insert a t hat ih =>
        intro hts
        have hts' : t ⊆ s := (Finset.subset_insert a t).trans hts
        rcases ih hts' with hsmall | ⟨P, hPt, hlo, hhi⟩
        · have ha : wt a < k + 2 := hbig a (hts (Finset.mem_insert_self a t))
          rw [Finset.sum_insert hat]
          rcases le_or_gt (wt a + ∑ i ∈ t, wt i) (k + 1) with hle | hgt
          · exact Or.inl hle
          · exact Or.inr ⟨insert a t, Finset.Subset.rfl,
              by rw [Finset.sum_insert hat]; omega,
              by rw [Finset.sum_insert hat]; omega⟩
        · exact Or.inr ⟨P, hPt.trans (Finset.subset_insert a t), hlo, hhi⟩
    rcases haux s Finset.Subset.rfl with hsmall | hfound
    · omega
    · exact hfound

/-- **Three-Way Balanced Separator Theorem (Cygan et al. Theorem 7.18 / Lemma 7.19)**:
if `G` has treewidth at most `k` and `X ⊆ W` has cardinality `3 k + 4`, then `X` splits into
pairwise disjoint sets `(X₀, X₁, X₂)` with `|X₀| ≤ k + 1` and `1 ≤ |X₁|, |X₂| ≤ 2 k + 2`,
together with `S' ⊆ W \ X` of cardinality `|S'| ≤ k + 1 - |X₀|`, such that `X₀ ∪ S'` separates
`X₁` from `X₂` in `G[W]`. -/
theorem exists_balanced_three_way_separator {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (htw : G.treewidth ≤ k) {W X : Finset V}
    (hXW : X ⊆ W) (hXcard : X.card = 3 * k + 4) :
    ∃ X₀ X₁ X₂ S' : Finset V,
      Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ Disjoint X₁ X₂ ∧
      X₀ ∪ X₁ ∪ X₂ = X ∧
      X₀.card ≤ k + 1 ∧
      1 ≤ X₁.card ∧ X₁.card ≤ 2 * k + 2 ∧
      1 ≤ X₂.card ∧ X₂.card ≤ 2 * k + 2 ∧
      S' ⊆ W \ X ∧ S'.card ≤ k + 1 - X₀.card ∧
      SeparatesIn G (W : Set V) (X₁ : Set V) (X₂ : Set V) ((X₀ ∪ S' : Finset V) : Set V) := by
  classical
  cases nonempty_fintype V
  obtain ⟨m, R, hRw⟩ := treewidth_le_iff_exists_rooted.mp htw
  obtain ⟨t, hbal⟩ := exists_balanced_bag R X
  have hbag_le : (R.bag t).card ≤ k + 1 := R.width_le_iff.mp hRw t
  let X₀ : Finset V := X ∩ R.bag t
  let S' : Finset V := (W ∩ R.bag t) \ X
  have hS'_sub : S' ⊆ W \ X :=
    Finset.sdiff_subset_sdiff Finset.inter_subset_left Finset.Subset.rfl
  have hdisj_X₀S' : Disjoint X₀ S' :=
    Finset.disjoint_left.mpr fun v hv0 hvs =>
      (Finset.mem_sdiff.mp hvs).2 (Finset.mem_inter.mp hv0).1
  have hunion_sep : X₀ ∪ S' = W ∩ R.bag t := by
    ext v
    simp only [X₀, S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨hvX, hvB⟩ | ⟨⟨hvW, hvB⟩, _⟩)
      · exact ⟨hXW hvX, hvB⟩
      · exact ⟨hvW, hvB⟩
    · rintro ⟨hvW, hvB⟩
      by_cases hvX : v ∈ X
      · exact Or.inl ⟨hvX, hvB⟩
      · exact Or.inr ⟨⟨hvW, hvB⟩, hvX⟩
  have hsum_sep : X₀.card + S'.card ≤ k + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_X₀S', hunion_sep]
    exact (Finset.card_le_card Finset.inter_subset_right).trans hbag_le
  have hX₀_le : X₀.card ≤ k + 1 := by omega
  have hS'_le : S'.card ≤ k + 1 - X₀.card := by omega
  let Uset : Set V := (W : Set V) \ ((X₀ ∪ S' : Finset V) : Set V)
  let H : SimpleGraph Uset := G.induce Uset
  let Rrem : Finset V := X \ X₀
  have hRrem_card : Rrem.card = 3 * k + 4 - X₀.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hXcard]
  have hRrem_in_U : ∀ x ∈ Rrem, x ∈ Uset := by
    intro x hx
    obtain ⟨hxX, hx0⟩ := Finset.mem_sdiff.mp hx
    refine ⟨hXW hxX, ?_⟩
    rw [hunion_sep, Finset.mem_coe, Finset.mem_inter]
    exact fun ⟨_, hxB⟩ => hx0 (Finset.mem_inter.mpr ⟨hxX, hxB⟩)
  let compOf : (x : V) → x ∈ Rrem → H.ConnectedComponent :=
    fun x hx => H.connectedComponentMk ⟨x, hRrem_in_U x hx⟩
  let fiber : H.ConnectedComponent → Finset V :=
    fun C => Rrem.attach.filter (fun x => compOf x.1 x.2 = C) |>.map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_fiber : ∀ C x, x ∈ fiber C ↔ ∃ hx : x ∈ Rrem, compOf x hx = C := by
    intro C x
    simp only [fiber, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hC, rfl⟩; exact ⟨ha, hC⟩
    · rintro ⟨hx, hC⟩; exact ⟨x, hx, hC, rfl⟩
  have hsum_wt : ∑ C : H.ConnectedComponent, (fiber C).card = Rrem.card := by
    have hpart : Finset.univ.biUnion fiber = Rrem := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hmem_fiber]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨compOf x hx, hx, rfl⟩⟩
    have hpdisj : (↑(Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent)
        |>.PairwiseDisjoint fiber := by
      intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      obtain ⟨h1, rfl⟩ := (hmem_fiber C₁ x).mp hx₁
      obtain ⟨_, h2⟩ := (hmem_fiber C₂ x).mp hx₂
      exact h2
    rw [← Finset.card_biUnion hpdisj, hpart]
  have hmax_wt : ∀ C ∈ (Finset.univ : Finset H.ConnectedComponent),
      (fiber C).card ≤ (3 * k + 4) / 2 := by
    intro C _
    rcases (fiber C).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
    · simp [hemp]
    · obtain ⟨huR, huC⟩ := (hmem_fiber C u).mp hu
      have hu_notB : u ∉ R.bag t := fun huB =>
        (Finset.mem_sdiff.mp huR).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huR).1, huB⟩)
      rw [← hXcard]
      refine (Finset.card_le_card fun w hw => ?_).trans (hbal ⟨u, hu_notB⟩)
      obtain ⟨hwR, hwC⟩ := (hmem_fiber C w).mp hw
      have hwX : w ∈ X := (Finset.mem_sdiff.mp hwR).1
      have hw_notB : w ∉ R.bag t := fun hwB =>
        (Finset.mem_sdiff.mp hwR).2 (Finset.mem_inter.mpr ⟨hwX, hwB⟩)
      suffices hmem_w : w ∈ X ∧ ∃ hw : w ∉ R.bag t,
          (G.induce {x | x ∉ R.bag t}).Reachable ⟨u, hu_notB⟩ ⟨w, hw⟩ by
        simpa only [Finset.mem_filter] using hmem_w
      refine ⟨hwX, hw_notB, ?_⟩
      have hreachH : H.Reachable ⟨u, hRrem_in_U u huR⟩ ⟨w, hRrem_in_U w hwR⟩ :=
        ConnectedComponent.exact (huC.trans hwC.symm)
      let hom : H →g G.induce {x | x ∉ R.bag t} :=
        { toFun := fun z => ⟨z.1, fun hzB =>
            z.2.2 (by rw [hunion_sep]; exact Finset.mem_inter.mpr ⟨z.2.1, hzB⟩)⟩
          map_rel' := fun h => h }
      exact hreachH.map hom
  obtain ⟨P, _, hP_lo, hP_hi⟩ := exists_subset_sum_between Finset.univ (fun C => (fiber C).card) k
    hmax_wt (by rw [hsum_wt, hRrem_card]; omega)
  let X₁ : Finset V := P.biUnion fiber
  let X₂ : Finset V := Rrem \ X₁
  have hpdisjP : (P : Set H.ConnectedComponent).PairwiseDisjoint fiber := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    obtain ⟨_, rfl⟩ := (hmem_fiber C₁ x).mp hx₁
    obtain ⟨_, h2⟩ := (hmem_fiber C₂ x).mp hx₂
    exact h2
  have hX₁_sub : X₁ ⊆ Rrem := Finset.biUnion_subset.mpr fun C _ x hx =>
    ((hmem_fiber C x).mp hx).1
  have hX₁_card : X₁.card = ∑ C ∈ P, (fiber C).card := Finset.card_biUnion hpdisjP
  have hX₂_card : X₂.card = Rrem.card - X₁.card := Finset.card_sdiff_of_subset hX₁_sub
  have hdisj01 : Disjoint X₀ X₁ :=
    Finset.disjoint_left.mpr fun x hx0 hx1 => (Finset.mem_sdiff.mp (hX₁_sub hx1)).2 hx0
  have hdisj02 : Disjoint X₀ X₂ :=
    Finset.disjoint_left.mpr fun x hx0 hx2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 hx0
  have hdisj12 : Disjoint X₁ X₂ := Finset.disjoint_sdiff
  have hunionX : X₀ ∪ X₁ ∪ X₂ = X := by
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hX₁_sub,
      Finset.union_sdiff_of_subset Finset.inter_subset_left]
  refine ⟨X₀, X₁, X₂, S', hdisj01, hdisj02, hdisj12, hunionX, hX₀_le,
    by omega, by omega, by omega, by omega, hS'_sub, hS'_le, ?_⟩
  intro u₁ hu₁ hu₁X₁ u₂ hu₂ hu₂X₂ hreach
  have hu₁R : u₁ ∈ Rrem := hX₁_sub hu₁X₁
  have hu₂R : u₂ ∈ Rrem := (Finset.mem_sdiff.mp hu₂X₂).1
  obtain ⟨C, hCP, hu₁C⟩ := Finset.mem_biUnion.mp hu₁X₁
  obtain ⟨_, hCeq⟩ := (hmem_fiber C u₁).mp hu₁C
  have heqC : compOf u₂ hu₂R = C :=
    (ConnectedComponent.sound hreach).symm.trans hCeq
  have hu₂X₁ : u₂ ∈ X₁ := Finset.mem_biUnion.mpr ⟨C, hCP, (hmem_fiber C u₂).mpr ⟨hu₂R, heqC⟩⟩
  exact (Finset.mem_sdiff.mp hu₂X₂).2 hu₂X₁

/-! ### Part 2: Executable Unit-Capacity Augmenting-Path Vertex Separator -/

/-- Split-network vertex `(v, false)` (in-node) or `(v, true)` (out-node). -/
abbrev SplitV : Type := ℕ × Bool

/-- Directed arc in the unit-capacity split network. -/
abbrev SplitArc : Type := SplitV × SplitV

/-- Deletable internal vertices `U \ (X₁ ∪ X₂)`. -/
@[expose] def internalVerts (U X₁ X₂ : List ℕ) : List ℕ :=
  U.filter fun v => !(X₁.any fun x => decide (x = v)) && !(X₂.any fun x => decide (x = v))

/-- Active split vertices of the network on `(U, X₁, X₂)`. -/
@[expose] def splitNodes (U X₁ X₂ : List ℕ) : List SplitV :=
  (X₁.map fun u => (u, true)) ++
    ((X₂.map fun v => (v, false)) ++
      ((internalVerts U X₁ X₂).flatMap fun v => [(v, false), (v, true)]))

/-- Source split vertices `{(u, true) | u ∈ X₁}`. -/
@[expose] def splitSrcs (X₁ : List ℕ) : List SplitV :=
  X₁.map fun u => (u, true)

/-- Sink split vertices `{(v, false) | v ∈ X₂}`. -/
@[expose] def splitSnks (X₂ : List ℕ) : List SplitV :=
  X₂.map fun v => (v, false)

/-- Unit-capacity directed arcs of the split network (assuming no direct `X₁`–`X₂` edges). -/
@[expose] def splitArcs (G : Graph) (U X₁ X₂ : List ℕ) : List SplitArc :=
  let I := internalVerts U X₁ X₂
  let intArcs := I.map fun v => ((v, false), (v, true))
  let srcArcs := X₁.flatMap fun u =>
    (I.filter fun v => G.adjBool u v).map fun v => ((u, true), (v, false))
  let intOut := I.flatMap fun u =>
    ((I ++ X₂).filter fun v => G.adjBool u v).map fun v => ((u, true), (v, false))
  intArcs ++ (srcArcs ++ intOut)

/-- Boolean membership helper using `any` + `decide` for clean `fun_prop` synthesis. -/
@[expose] def memListBool {α : Type} [DecidableEq α] (l : List α) (a : α) : Bool :=
  l.any fun x => decide (x = a)

@[simp]
lemma memListBool_eq_true_iff {α : Type} [DecidableEq α] (l : List α) (a : α) :
    memListBool l a = true ↔ a ∈ l := by
  simp only [memListBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun h => ⟨a, h, rfl⟩⟩

@[simp]
lemma memListBool_eq_false_iff {α : Type} [DecidableEq α] (l : List α) (a : α) :
    memListBool l a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, memListBool_eq_true_iff]

/-- Residual arc test: `(x, y)` is residual iff `(x, y) ∈ arcs \ F` or `(y, x) ∈ F`. -/
@[expose] def isResArc (arcs F : List SplitArc) (x y : SplitV) : Bool :=
  (memListBool arcs (x, y) && !memListBool F (x, y)) || memListBool F (y, x)

/-- Initial BFS parent forest `[(s, s) | s ∈ srcs]`. -/
@[expose] def bfsInit (srcs : List SplitV) : List (SplitV × SplitV) := srcs.map fun s => (s, s)
@[simp] lemma bfsInit_nil : bfsInit [] = [] := rfl
@[simp] lemma bfsInit_cons (s : SplitV) (ss : List SplitV) :
    bfsInit (s :: ss) = (s, s) :: bfsInit ss := rfl

/-- Append `(y, par)` to `tree` if `y` is not yet discovered. -/
@[expose] def bfsInsert (tree : List (SplitV × SplitV)) (cand : SplitV × SplitV) :
    List (SplitV × SplitV) :=
  if tree.any fun p => decide (p.1 = cand.1) then tree else tree ++ [cand]

/-- One BFS expansion pass over all discovered nodes and candidate residual neighbors. -/
@[expose] def bfsStep (nodes : List SplitV) (arcs F : List SplitArc)
    (tree : List (SplitV × SplitV)) : List (SplitV × SplitV) :=
  tree.foldl (fun acc p => nodes.foldl (fun a y =>
    if isResArc arcs F p.1 y then bfsInsert a (y, p.1) else a) acc) tree

/-- Complete residual BFS parent forest after `nodes.length` expansion passes. -/
@[expose] def bfsTree (nodes srcs : List SplitV) (arcs F : List SplitArc) :
    List (SplitV × SplitV) :=
  (bfsStep nodes arcs F)^[nodes.length] (bfsInit srcs)

/-- One parent-pointer step tracing a residual path back toward `srcs`. -/
@[expose] def traceStep (srcs : List SplitV) (tree : List (SplitV × SplitV))
    (st : SplitV × List SplitArc) : SplitV × List SplitArc :=
  if memListBool srcs st.1 then st
  else
    let par := match tree.find? fun p => decide (p.1 = st.1) with
      | some p => p.2
      | none => st.1
    (par, (par, st.1) :: st.2)

/-- Augmenting path from `srcs` to a discovered sink `t`. -/
@[expose] def tracePath (srcs : List SplitV) (tree : List (SplitV × SplitV)) (t : SplitV) :
    List SplitArc :=
  ((traceStep srcs tree)^[tree.length] (t, [])).2

/-- Augment the unit-capacity flow `F` along one residual arc `e = (x, y)`: cancel backward arc
`(y, x)` if present, otherwise add forward arc `(x, y)` (guarded by `e ∈ arcs \ F`). -/
@[expose] def flipFlowArc (arcs F : List SplitArc) (e : SplitArc) : List SplitArc :=
  if memListBool F (e.2, e.1) then F.filter fun a => decide (a ≠ (e.2, e.1))
  else if memListBool arcs e && !memListBool F e then e :: F
  else F

/-- Augment flow `F` along a residual path `P`. -/
@[expose] def augmentFlow (arcs F P : List SplitArc) : List SplitArc :=
  P.foldl (flipFlowArc arcs) F

/-- Internal vertex deleted when a saturated arc `e ∈ F` crosses the final residual cut:
choose `e.2.1` when `e.2.1 ∈ I`, else `e.1.1` (which lies in `I` when `e.2.1 ∈ X₂` and no direct
`X₁`–`X₂` edge exists). -/
@[expose] def cutVertex (I : List ℕ) (e : SplitArc) : ℕ :=
  if memListBool I e.2.1 then e.2.1 else e.1.1

/-- Duplicate-free insertion of a natural number into a list. -/
@[expose] def insertNodupNat (acc : List ℕ) (v : ℕ) : List ℕ :=
  if memListBool acc v then acc else acc ++ [v]
lemma insertNodupNat_eq_ite (acc : List ℕ) (v : ℕ) :
    insertNodupNat acc v = if memListBool acc v then acc else acc ++ [v] := rfl

/-- Extract a duplicate-free vertex separator of size `≤ value(F)` from a closed residual set
`tree` missing `snks`. -/
@[expose] def extractCut (I : List ℕ) (tree : List (SplitV × SplitV)) (F : List SplitArc) :
    List ℕ :=
  let crosses : SplitArc → Bool := fun e =>
    (tree.any fun p => decide (p.1 = e.1)) && !(tree.any fun p => decide (p.1 = e.2))
  ((F.filter crosses).map (cutVertex I)).foldl insertNodupNat []

/-- One augmenting-path round on `(F, res)`: if `res = some S`, keep it; otherwise run residual
BFS and either augment along a path to the first discovered sink or extract a separator. -/
@[expose] def sepRound (nodes srcs snks : List SplitV) (arcs : List SplitArc) (I : List ℕ)
    (st : List SplitArc × Option (List ℕ)) : List SplitArc × Option (List ℕ) :=
  match st.2 with
  | some S => (st.1, some S)
  | none =>
    let tree := bfsTree nodes srcs arcs st.1
    match tree.find? fun p => memListBool snks p.1 with
    | some p => (augmentFlow arcs st.1 (tracePath srcs tree p.1), none)
    | none => (st.1, some (extractCut I tree st.1))

@[simp] lemma sepRound_some (nodes srcs snks : List SplitV) (arcs : List SplitArc) (I : List ℕ)
    (F : List SplitArc) (S : List ℕ) :
    sepRound nodes srcs snks arcs I (F, some S) = (F, some S) := rfl
lemma sepRound_none (nodes srcs snks : List SplitV) (arcs : List SplitArc) (I : List ℕ)
    (F : List SplitArc) : sepRound nodes srcs snks arcs I (F, none) =
      match (bfsTree nodes srcs arcs F).find? (fun p => memListBool snks p.1) with
      | none => (F, some (extractCut I (bfsTree nodes srcs arcs F) F))
      | some p => (augmentFlow arcs F (tracePath srcs (bfsTree nodes srcs arcs F) p.1), none) := by
  simp only [sepRound]; cases (bfsTree nodes srcs arcs F).find? _ <;> rfl

/-- **Executable small vertex-separator finder**: given graph `G`, active vertex set `U`, terminal
sets `X₁, X₂`, and size budget `b`, finds a vertex separator `S ⊆ U \ (X₁ ∪ X₂)` of size `≤ b`
separating `X₁` from `X₂` in `G[U]`, or returns `none` if none exists. -/
@[expose] def findSmallSeparator (G : Graph) (U X₁ X₂ : List ℕ) (b : ℕ) : Option (List ℕ) :=
  if X₁.any fun u => X₂.any fun v => G.adjBool u v then none
  else
    let I := internalVerts U X₁ X₂
    ((sepRound (splitNodes U X₁ X₂) (splitSrcs X₁) (splitSnks X₂)
      (splitArcs G U X₁ X₂) I)^[b + 1] ([], none)).2

/-! ### Part 3: Correctness (Soundness and Completeness) of `findSmallSeparator` -/

lemma mem_internalVerts {U X₁ X₂ : List ℕ} {v : ℕ} :
    v ∈ internalVerts U X₁ X₂ ↔ v ∈ U ∧ v ∉ X₁ ∧ v ∉ X₂ := by
  simp only [internalVerts, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, Bool.not_eq_true, decide_eq_false_iff_not]
  exact ⟨fun ⟨hU, h1, h2⟩ => ⟨hU, fun hv => h1 v hv rfl, fun hv => h2 v hv rfl⟩,
    fun ⟨hU, h1, h2⟩ => ⟨hU, fun x hx h => h1 (h ▸ hx), fun x hx h => h2 (h ▸ hx)⟩⟩

private lemma mem_splitSrcs {X₁ : List ℕ} {z : SplitV} :
    z ∈ splitSrcs X₁ ↔ z.2 = true ∧ z.1 ∈ X₁ := by
  rcases z with ⟨u, b⟩
  cases b <;> simp [splitSrcs]

private lemma mem_splitSnks {X₂ : List ℕ} {z : SplitV} :
    z ∈ splitSnks X₂ ↔ z.2 = false ∧ z.1 ∈ X₂ := by
  rcases z with ⟨v, b⟩
  cases b <;> simp [splitSnks]

private lemma mem_splitNodes {U X₁ X₂ : List ℕ} {z : SplitV} :
    z ∈ splitNodes U X₁ X₂ ↔
      (z.2 = true ∧ z.1 ∈ X₁) ∨ (z.2 = false ∧ z.1 ∈ X₂) ∨ z.1 ∈ internalVerts U X₁ X₂ := by
  rcases z with ⟨v, b⟩
  cases b <;> simp [splitNodes]

private lemma mem_splitArcs {G : Graph} {U X₁ X₂ : List ℕ} {e : SplitArc} :
    e ∈ splitArcs G U X₁ X₂ ↔
      (∃ v ∈ internalVerts U X₁ X₂, e = ((v, false), (v, true))) ∨
      (∃ u ∈ X₁, ∃ v ∈ internalVerts U X₁ X₂,
        G.toSimpleGraph.Adj u v ∧ e = ((u, true), (v, false))) ∨
      (∃ u ∈ internalVerts U X₁ X₂, ∃ v ∈ internalVerts U X₁ X₂ ++ X₂,
        G.toSimpleGraph.Adj u v ∧ e = ((u, true), (v, false))) := by
  simp only [splitArcs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro (⟨v, hv, heq⟩ | ⟨u, hu, v, ⟨hv, hadj⟩, heq⟩ | ⟨u, hu, v, ⟨hv, hadj⟩, heq⟩)
    · exact Or.inl ⟨v, hv, heq.symm⟩
    · exact Or.inr (Or.inl ⟨u, hu, v, hv, hadj, heq.symm⟩)
    · exact Or.inr (Or.inr ⟨u, hu, v, hv, hadj, heq.symm⟩)
  · rintro (⟨v, hv, heq⟩ | ⟨u, hu, v, hv, hadj, heq⟩ | ⟨u, hu, v, hv, hadj, heq⟩)
    · exact Or.inl ⟨v, hv, heq.symm⟩
    · exact Or.inr (Or.inl ⟨u, hu, v, ⟨hv, hadj⟩, heq.symm⟩)
    · exact Or.inr (Or.inr ⟨u, hu, v, ⟨hv, hadj⟩, heq.symm⟩)

private lemma splitArcs_endpoints {G : Graph} {U X₁ X₂ : List ℕ} {e : SplitArc}
    (he : e ∈ splitArcs G U X₁ X₂) :
    e.1 ∈ splitNodes U X₁ X₂ ∧ e.2 ∈ splitNodes U X₁ X₂ ∧
      e.2 ∉ splitSrcs X₁ ∧ e.1 ∉ splitSnks X₂ := by
  rcases mem_splitArcs.mp he with ⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, _, rfl⟩ | ⟨u, hu, v, hv, _, rfl⟩
  · refine ⟨mem_splitNodes.mpr (Or.inr (Or.inr hv)), mem_splitNodes.mpr (Or.inr (Or.inr hv)),
      ?_, ?_⟩
    · simp [mem_splitSrcs, (mem_internalVerts.mp hv).2.1]
    · simp [mem_splitSnks, (mem_internalVerts.mp hv).2.2]
  · refine ⟨mem_splitNodes.mpr (Or.inl ⟨rfl, hu⟩), mem_splitNodes.mpr (Or.inr (Or.inr hv)),
      by simp [mem_splitSrcs], by simp [mem_splitSnks]⟩
  · refine ⟨mem_splitNodes.mpr (Or.inr (Or.inr hu)), ?_,
      by simp [mem_splitSrcs], by simp [mem_splitSnks]⟩
    rcases List.mem_append.mp hv with hvI | hv2
    · exact mem_splitNodes.mpr (Or.inr (Or.inr hvI))
    · exact mem_splitNodes.mpr (Or.inr (Or.inl ⟨rfl, hv2⟩))

private lemma splitArcs_antisymm {G : Graph} {U X₁ X₂ : List ℕ} {x y : SplitV}
    (hxy : (x, y) ∈ splitArcs G U X₁ X₂) : (y, x) ∉ splitArcs G U X₁ X₂ := by
  intro hyx
  have h1 := mem_splitArcs.mp hxy
  have h2 := mem_splitArcs.mp hyx
  rcases h1 with ⟨v, _, he1⟩ | ⟨u, _, v, _, hadj, he1⟩ | ⟨u, _, v, _, hadj, he1⟩
  · injection he1 with hx hy; subst hx hy
    rcases h2 with ⟨v', _, he2⟩ | ⟨u', _, v', _, hadj', he2⟩ | ⟨u', _, v', _, hadj', he2⟩
    · injection he2 with h _; injection h with _ hb; cases hb
    · injection he2 with h1' h2'; injection h1' with hu' _; injection h2' with hv' _
      exact hadj'.ne (hu'.symm.trans hv')
    · injection he2 with h1' h2'; injection h1' with hu' _; injection h2' with hv' _
      exact hadj'.ne (hu'.symm.trans hv')
  · injection he1 with hx hy; subst hx hy
    rcases h2 with ⟨v', _, he2⟩ | ⟨_, _, _, _, _, he2⟩ | ⟨_, _, _, _, _, he2⟩
    · injection he2 with h1' h2'; injection h1' with h1a _; injection h2' with h2a _
      exact hadj.ne (h2a.trans h1a.symm)
    · injection he2 with h _; injection h with _ hb; cases hb
    · injection he2 with h _; injection h with _ hb; cases hb
  · injection he1 with hx hy; subst hx hy
    rcases h2 with ⟨v', _, he2⟩ | ⟨_, _, _, _, _, he2⟩ | ⟨_, _, _, _, _, he2⟩
    · injection he2 with h1' h2'; injection h1' with h1a _; injection h2' with h2a _
      exact hadj.ne (h2a.trans h1a.symm)
    · injection he2 with h _; injection h with _ hb; cases hb
    · injection he2 with h _; injection h with _ hb; cases hb

lemma cutVertex_mem_internalVerts {G : Graph} {U X₁ X₂ : List ℕ} {e : SplitArc}
    (he : e ∈ splitArcs G U X₁ X₂) :
    cutVertex (internalVerts U X₁ X₂) e ∈ internalVerts U X₁ X₂ := by
  unfold cutVertex
  by_cases h : memListBool (internalVerts U X₁ X₂) e.2.1 = true
  · rw [ite_eq_left h]; exact (memListBool_eq_true_iff _ _).mp h
  · rw [ite_eq_right h]
    have hnot : e.2.1 ∉ internalVerts U X₁ X₂ := by
      simpa using h
    rcases mem_splitArcs.mp he with ⟨v, hv, rfl⟩ | ⟨_, _, v, hv, _, rfl⟩ | ⟨u, hu, _, _, _, rfl⟩
    · exact absurd hv hnot
    · exact absurd hv hnot
    · exact hu

/-- Net outflow `out(F, z) - in(F, z)` at split vertex `z`. -/
private def netFlow (F : List SplitArc) (z : SplitV) : ℤ :=
  ((F.countP fun e => decide (e.1 = z)) : ℤ) - ((F.countP fun e => decide (e.2 = z)) : ℤ)

/-- Invariant for a valid unit-capacity flow of integer value `val`. -/
private def IsValidFlow (arcs : List SplitArc) (srcs snks : List SplitV)
    (F : List SplitArc) (val : ℕ) : Prop :=
  F.Nodup ∧ (∀ e ∈ F, e ∈ arcs) ∧
    (∀ z : SplitV, z ∉ srcs → z ∉ snks → netFlow F z = 0) ∧
    ∑ s ∈ srcs.toFinset, netFlow F s = (val : ℤ)

private lemma isValidFlow_nil (arcs : List SplitArc) (srcs snks : List SplitV) :
    IsValidFlow arcs srcs snks [] 0 :=
  ⟨List.nodup_nil, by simp, fun _ _ _ => by simp [netFlow], by simp [netFlow]⟩

/-- Fundamental flow-cut identity: for any finite set `Rset` containing `srcs` and disjoint from
`snks`, the value of a valid flow `F` equals `|F leaving Rset| - |F entering Rset|`. -/
private lemma validFlow_cut_identity
    {arcs : List SplitArc} {srcs snks : List SplitV} {F : List SplitArc} {val : ℕ}
    (hF : IsValidFlow arcs srcs snks F val) (Rset : Finset SplitV)
    (hsrc : ∀ s ∈ srcs, s ∈ Rset) (hsnk : ∀ t ∈ snks, t ∉ Rset) :
    (val : ℤ) =
      ((F.countP fun e => decide (e.1 ∈ Rset ∧ e.2 ∉ Rset)) : ℤ) -
        ((F.countP fun e => decide (e.1 ∉ Rset ∧ e.2 ∈ Rset)) : ℤ) := by
  obtain ⟨hnd0, hsub0, hcons, hval⟩ := hF
  have hsrc_sub : srcs.toFinset ⊆ Rset := fun s hs => hsrc s (List.mem_toFinset.mp hs)
  have hsum_eq : ∑ z ∈ Rset, netFlow F z = (val : ℤ) := by
    rw [← Finset.sum_sdiff hsrc_sub, hval]
    have hzero : ∑ z ∈ Rset \ srcs.toFinset, netFlow F z = 0 :=
      Finset.sum_eq_zero fun z hz => by
        obtain ⟨hzR, hzs⟩ := Finset.mem_sdiff.mp hz
        exact hcons z (fun h => hzs (List.mem_toFinset.mpr h)) (fun h => hsnk z h hzR)
    omega
  rw [← hsum_eq]
  clear hnd0 hsub0 hcons hval hsum_eq hsrc_sub hsrc hsnk
  induction F with
  | nil => simp [netFlow]
  | cons e F ih =>
    have hc1 : ∀ z, ((e :: F).countP fun a => decide (a.1 = z)) =
        (if e.1 = z then 1 else 0) + F.countP (fun a => decide (a.1 = z)) := by
      intro z; rw [List.countP_cons]; by_cases h : e.1 = z <;> simp [h, Nat.add_comm]
    have hc2 : ∀ z, ((e :: F).countP fun a => decide (a.2 = z)) =
        (if e.2 = z then 1 else 0) + F.countP (fun a => decide (a.2 = z)) := by
      intro z; rw [List.countP_cons]; by_cases h : e.2 = z <;> simp [h, Nat.add_comm]
    have hnet : ∀ z, netFlow (e :: F) z =
        ((if e.1 = z then (1 : ℤ) else 0) - (if e.2 = z then 1 else 0)) + netFlow F z := by
      intro z; simp only [netFlow, hc1, hc2]; push_cast; ring
    simp_rw [hnet]
    rw [Finset.sum_add_distrib, ih, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, List.countP_cons, decide_eq_true_eq]
    by_cases h1 : e.1 ∈ Rset <;> by_cases h2 : e.2 ∈ Rset <;> simp [h1, h2] <;> ring

/-- `flipFlowArc` unconditionally preserves `F.Nodup ∧ F ⊆ arcs`. -/
lemma flipFlowArc_nodup_subset (arcs F : List SplitArc) (e : SplitArc)
    (hnd : F.Nodup) (hsub : ∀ a ∈ F, a ∈ arcs) :
    (flipFlowArc arcs F e).Nodup ∧ ∀ a ∈ flipFlowArc arcs F e, a ∈ arcs := by
  unfold flipFlowArc
  by_cases hb : memListBool F (e.2, e.1) = true
  · rw [ite_eq_left hb]
    exact ⟨hnd.filter _, fun a ha => hsub a (List.mem_filter.mp ha).1⟩
  · rw [ite_eq_right hb]
    by_cases hf : (memListBool arcs e && !memListBool F e) = true
    · rw [ite_eq_left hf]
      have hf' : e ∈ arcs ∧ e ∉ F := by simpa [Bool.and_eq_true] using hf
      exact ⟨List.nodup_cons.mpr ⟨hf'.2, hnd⟩,
        fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ hf'.1) (hsub a)⟩
    · rw [ite_eq_right hf]; exact ⟨hnd, hsub⟩

/-- Effect of flipping a single residual arc `e = (x, y)` on `F`. -/
private lemma flipFlowArc_spec {arcs F : List SplitArc}
    (hnd : F.Nodup) (hsub : ∀ a ∈ F, a ∈ arcs) {e : SplitArc}
    (hres : isResArc arcs F e.1 e.2 = true) :
    (flipFlowArc arcs F e).Nodup ∧ (∀ a ∈ flipFlowArc arcs F e, a ∈ arcs) ∧
      (∀ a, a ∈ flipFlowArc arcs F e ↔
        (a ∈ F ∧ a ≠ (e.2, e.1)) ∨ (e ∉ F ∧ (e.2, e.1) ∉ F ∧ a = e)) ∧
      (∀ z, netFlow (flipFlowArc arcs F e) z =
        netFlow F z + (if e.1 = z then 1 else 0) - (if e.2 = z then 1 else 0)) := by
  rcases e with ⟨x, y⟩
  have hres' : ((x, y) ∈ arcs ∧ (x, y) ∉ F) ∨ (y, x) ∈ F := by
    simpa [isResArc, Bool.or_eq_true, Bool.and_eq_true] using hres
  unfold flipFlowArc
  by_cases hback : memListBool F (y, x) = true
  · rw [ite_eq_left hback]
    have hyxF : (y, x) ∈ F := (memListBool_eq_true_iff _ _).mp hback
    refine ⟨hnd.filter _, fun a ha => hsub a (List.mem_filter.mp ha).1,
      fun a => by simp [hyxF], fun z => ?_⟩
    clear hres hres' hback hsub
    induction F with
    | nil => nomatch hyxF
    | cons a F ih =>
      obtain ⟨haF, hndF⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hyxF with rfl | hmem
      · have hfilt : (F.filter fun b => decide (b ≠ (y, x))) = F :=
          List.filter_eq_self.mpr fun b hb => decide_eq_true (fun h => haF (h ▸ hb))
        simp only [List.filter_cons, ne_self_iff_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, hfilt, netFlow, List.countP_cons, decide_eq_true_eq]
        by_cases hxz : x = z <;> by_cases hyz : y = z <;> simp [hxz, hyz] <;> omega
      · have hne : a ≠ (y, x) := fun h => haF (h ▸ hmem)
        have hstep := ih hndF hmem
        simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte, netFlow,
          List.countP_cons] at hstep ⊢
        push_cast at hstep ⊢
        linarith
  · rw [ite_eq_right hback]
    have hyx_not : (y, x) ∉ F := by simpa using hback
    obtain ⟨hxy_arc, hxy_not⟩ := hres'.resolve_right hyx_not
    have hfwd : (memListBool arcs (x, y) && !memListBool F (x, y)) = true := by
      simp [hxy_arc, hxy_not]
    rw [ite_eq_left hfwd]
    refine ⟨List.nodup_cons.mpr ⟨hxy_not, hnd⟩,
      fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ hxy_arc) (hsub a),
      fun a => ?_, fun z => ?_⟩
    · simp only [List.mem_cons, hyx_not, hxy_not, not_false_eq_true, true_and]
      exact ⟨fun h => h.elim Or.inr (fun hF => Or.inl ⟨hF, fun he => hyx_not (he ▸ hF)⟩),
        fun h => h.elim (fun ⟨hF, _⟩ => Or.inr hF) Or.inl⟩
    · simp only [netFlow, List.countP_cons, decide_eq_true_eq]
      by_cases hxz : x = z <;> by_cases hyz : y = z <;> simp [hxz, hyz] <;> omega

/-- Inductive chain predicate directly matching `traceStep`. -/
private inductive ResChain (arcs F : List SplitArc) : SplitV → SplitV → List SplitArc → Prop
  | single {x y : SplitV} : isResArc arcs F x y = true → ResChain arcs F x y [(x, y)]
  | cons {x y z : SplitV} {P : List SplitArc} :
      isResArc arcs F x y = true →
      (∀ e ∈ P, (x, y) ≠ e ∧ (x, y) ≠ (e.2, e.1)) →
      ResChain arcs F y z P →
      ResChain arcs F x z ((x, y) :: P)

private lemma augmentFlow_of_resChain {arcs : List SplitArc} {P : List SplitArc} :
    ∀ {F : List SplitArc} {u v : SplitV},
      ResChain arcs F u v P → F.Nodup → (∀ a ∈ F, a ∈ arcs) →
      (augmentFlow arcs F P).Nodup ∧ (∀ a ∈ augmentFlow arcs F P, a ∈ arcs) ∧
        ∀ z, netFlow (augmentFlow arcs F P) z =
          netFlow F z + (if u = z then 1 else 0) - (if v = z then 1 else 0) := by
  induction P with
  | nil => intro _ _ _ h; cases h
  | cons e P ih =>
    intro F u v hchain hnd hsub
    cases hchain with
    | single hxy =>
      obtain ⟨h1, h2, _, hnet⟩ := flipFlowArc_spec (e := (u, v)) hnd hsub hxy
      exact ⟨h1, h2, hnet⟩
    | @cons _ y _ P hxy hfresh hrest =>
      obtain ⟨hnd', hsub', hmem', hnet'⟩ := flipFlowArc_spec (e := (u, y)) hnd hsub hxy
      have hchain' : ∀ a b, (a, b) ≠ (u, y) → (a, b) ≠ (y, u) →
          isResArc arcs (flipFlowArc arcs F (u, y)) a b = isResArc arcs F a b := by
        intro a b h1 h2
        have hF1 : (a, b) ∈ flipFlowArc arcs F (u, y) ↔ (a, b) ∈ F := by
          rw [hmem']; simp [h1, h2]
        have hF2 : (b, a) ∈ flipFlowArc arcs F (u, y) ↔ (b, a) ∈ F := by
          rw [hmem']
          have hba1 : (b, a) ≠ (y, u) := fun h => h1 (by cases h; rfl)
          have hba2 : (b, a) ≠ (u, y) := fun h => h2 (by cases h; rfl)
          simp [hba1, hba2]
        apply Bool.eq_iff_iff.mpr
        simp [isResArc, hF1, hF2]
      have hupd : ∀ {p q Q}, ResChain arcs F p q Q →
          (∀ e' ∈ Q, (u, y) ≠ e' ∧ (u, y) ≠ (e'.2, e'.1)) →
          ResChain arcs (flipFlowArc arcs F (u, y)) p q Q := by
        intro p q Q hrc
        induction hrc with
        | @single a b hab =>
          intro hf
          obtain ⟨h1, h2⟩ := hf (a, b) List.mem_cons_self
          refine ResChain.single ?_
          rwa [hchain' a b h1.symm (fun h => h2 (by cases h; rfl))]
        | @cons a b c Q hab hfr _ ihQ =>
          intro hf
          obtain ⟨h1, h2⟩ := hf (a, b) List.mem_cons_self
          refine ResChain.cons ?_ hfr (ihQ fun e' he' => hf e' (List.mem_cons_of_mem _ he'))
          rwa [hchain' a b h1.symm (fun h => h2 (by cases h; rfl))]
      obtain ⟨hnd2, hsub2, hnet2⟩ := ih (hupd hrest hfresh) hnd' hsub'
      refine ⟨hnd2, hsub2, fun z => ?_⟩
      change netFlow (augmentFlow arcs (flipFlowArc arcs F (u, y)) P) z = _
      rw [hnet2 z, hnet' z]
      ring

private lemma isValidFlow_augment {arcs : List SplitArc} {srcs snks : List SplitV}
    {F P : List SplitArc} {val : ℕ} {s t : SplitV}
    (hdisj_st : ∀ x ∈ srcs, x ∉ snks)
    (hs : s ∈ srcs) (ht : t ∈ snks)
    (hF : IsValidFlow arcs srcs snks F val)
    (hchain : ResChain arcs F s t P) :
    IsValidFlow arcs srcs snks (augmentFlow arcs F P) (val + 1) := by
  obtain ⟨hnd, hsub, hcons, hval⟩ := hF
  obtain ⟨hnd', hsub', hnet'⟩ := augmentFlow_of_resChain hchain hnd hsub
  refine ⟨hnd', hsub', fun z hzs hzt => ?_, ?_⟩
  · rw [hnet' z, hcons z hzs hzt,
      ite_eq_right (fun h : s = z => hzs (h ▸ hs)),
      ite_eq_right (fun h : t = z => hzt (h ▸ ht))]
    ring
  · have hts_not : ∀ x ∈ srcs.toFinset, t ≠ x := fun x hx h =>
      hdisj_st x (List.mem_toFinset.mp hx) (h ▸ ht)
    have hsum : ∑ x ∈ srcs.toFinset, netFlow (augmentFlow arcs F P) x =
        (∑ x ∈ srcs.toFinset, netFlow F x) +
          ∑ x ∈ srcs.toFinset, (if s = x then (1 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hnet' x, ite_eq_right (hts_not x hx), sub_zero]
    rw [hsum, hval, Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.mpr hs)]
    push_cast; ring

/-! #### BFS Parent-Tree Invariants -/

/-- Well-formedness invariant of the residual BFS parent forest `tree`. -/
private def BfsWF (nodes srcs : List SplitV) (arcs F : List SplitArc)
    (tree : List (SplitV × SplitV)) : Prop :=
  (tree.map Prod.fst).Nodup ∧
  (∀ s ∈ srcs, s ∈ tree.map Prod.fst) ∧
  (∀ x ∈ tree.map Prod.fst, x ∈ srcs ∨ x ∈ nodes) ∧
  (∀ p ∈ tree, p.1 ∈ srcs ∨
    (isResArc arcs F p.2 p.1 = true ∧ p.2 ∈ tree.map Prod.fst ∧
      (tree.map Prod.fst).idxOf p.2 < (tree.map Prod.fst).idxOf p.1))

private lemma bfsWF_insert {nodes srcs : List SplitV} {arcs F : List SplitArc}
    {tree : List (SplitV × SplitV)} (hwf : BfsWF nodes srcs arcs F tree)
    {x y : SplitV} (hx : x ∈ tree.map Prod.fst) (hy : y ∈ nodes)
    (hres : isResArc arcs F x y = true) :
    BfsWF nodes srcs arcs F (bfsInsert tree (y, x)) ∧
      tree <+: bfsInsert tree (y, x) ∧
      y ∈ (bfsInsert tree (y, x)).map Prod.fst := by
  unfold bfsInsert
  by_cases hmem : (tree.any fun p => decide (p.1 = y)) = true
  · rw [ite_eq_left hmem]
    have hy_in : y ∈ tree.map Prod.fst := by
      obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hmem
      exact (of_decide_eq_true he) ▸ List.mem_map_of_mem hp
    exact ⟨hwf, List.prefix_refl tree, hy_in⟩
  · rw [ite_eq_right hmem]
    have hy_not : y ∉ tree.map Prod.fst := by
      intro hy_in
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy_in
      exact hmem (List.any_eq_true.mpr ⟨p, hp, decide_eq_true rfl⟩)
    obtain ⟨hnd, hsrc, hsub, hpar⟩ := hwf
    have hmap : (tree ++ [(y, x)]).map Prod.fst = tree.map Prod.fst ++ [y] := by simp
    have hnd' : ((tree ++ [(y, x)]).map Prod.fst).Nodup := by
      rw [hmap, List.nodup_append]
      exact ⟨hnd, List.nodup_singleton y, fun a ha b hb heq => by
        rw [List.mem_singleton.mp hb] at heq; exact hy_not (heq ▸ ha)⟩
    have hidx_old : ∀ a ∈ tree.map Prod.fst,
        (tree.map Prod.fst ++ [y]).idxOf a = (tree.map Prod.fst).idxOf a :=
      fun a ha => List.idxOf_append_of_mem ha
    have hidx_y : (tree.map Prod.fst ++ [y]).idxOf y = (tree.map Prod.fst).length := by
      rw [List.idxOf_append_of_notMem hy_not]; simp
    refine ⟨⟨hnd',
      fun s hs => by rw [hmap]; exact List.mem_append_left _ (hsrc s hs),
      fun z hz => by
        rw [hmap, List.mem_append, List.mem_singleton] at hz
        exact hz.elim (hsub z) (fun h => h ▸ Or.inr hy),
      fun p hp => ?_⟩,
      List.prefix_append tree _,
      by rw [hmap]; exact List.mem_append_right _ List.mem_cons_self⟩
    rcases List.mem_append.mp hp with hold | hnew
    · rcases hpar p hold with hs | ⟨hr, hp2, hlt⟩
      · exact Or.inl hs
      · right
        have hp1 : p.1 ∈ tree.map Prod.fst := List.mem_map_of_mem hold
        rw [hmap, hidx_old p.2 hp2, hidx_old p.1 hp1]
        exact ⟨hr, List.mem_append_left _ hp2, hlt⟩
    · rw [List.mem_singleton.mp hnew]
      right
      rw [hmap, hidx_old x hx, hidx_y]
      exact ⟨hres, List.mem_append_left _ hx, List.idxOf_lt_length_of_mem hx⟩

private lemma bfsWF_step {nodes srcs : List SplitV} {arcs F : List SplitArc}
    {tree : List (SplitV × SplitV)} (hwf : BfsWF nodes srcs arcs F tree) :
    BfsWF nodes srcs arcs F (bfsStep nodes arcs F tree) ∧
      tree <+: bfsStep nodes arcs F tree ∧
      (∀ x ∈ tree.map Prod.fst, ∀ y ∈ nodes, isResArc arcs F x y = true →
        y ∈ (bfsStep nodes arcs F tree).map Prod.fst) := by
  have hinner : ∀ (x : SplitV) (ns : List SplitV) (acc : List (SplitV × SplitV)),
      BfsWF nodes srcs arcs F acc → x ∈ acc.map Prod.fst → (∀ y ∈ ns, y ∈ nodes) →
      let out := ns.foldl (fun a y => if isResArc arcs F x y then bfsInsert a (y, x) else a) acc
      BfsWF nodes srcs arcs F out ∧ acc <+: out ∧
        (∀ y ∈ ns, isResArc arcs F x y = true → y ∈ out.map Prod.fst) := by
    intro x ns
    induction ns with
    | nil => intro acc hacc _ _; exact ⟨hacc, List.prefix_refl _, fun _ h => nomatch h⟩
    | cons y ns ih =>
      intro acc hacc hx hns
      dsimp only [List.foldl_cons]
      by_cases hr : isResArc arcs F x y = true
      · rw [ite_eq_left hr]
        obtain ⟨hacc1, hpre1, hy1⟩ :=
          bfsWF_insert hacc hx (hns y List.mem_cons_self) hr
        have hx1 : x ∈ (bfsInsert acc (y, x)).map Prod.fst := (hpre1.map Prod.fst).subset hx
        obtain ⟨hout, hpre2, hrest⟩ :=
          ih _ hacc1 hx1 (fun z hz => hns z (List.mem_cons_of_mem _ hz))
        refine ⟨hout, hpre1.trans hpre2, fun z hz hrz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzm
        · exact (hpre2.map Prod.fst).subset hy1
        · exact hrest z hzm hrz
      · rw [ite_eq_right hr]
        obtain ⟨hout, hpre, hrest⟩ := ih acc hacc hx (fun z hz => hns z (List.mem_cons_of_mem _ hz))
        refine ⟨hout, hpre, fun z hz hrz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzm
        · exact absurd hrz hr
        · exact hrest z hzm hrz
  have houter : ∀ (ts acc : List (SplitV × SplitV)),
      BfsWF nodes srcs arcs F acc → (∀ p ∈ ts, p.1 ∈ acc.map Prod.fst) →
      let out := ts.foldl (fun a p =>
        nodes.foldl (fun b y => if isResArc arcs F p.1 y then bfsInsert b (y, p.1) else b) a) acc
      BfsWF nodes srcs arcs F out ∧ acc <+: out ∧
        (∀ p ∈ ts, ∀ y ∈ nodes, isResArc arcs F p.1 y = true → y ∈ out.map Prod.fst) := by
    intro ts
    induction ts with
    | nil => intro acc hacc _; exact ⟨hacc, List.prefix_refl _, fun _ h => nomatch h⟩
    | cons p ts ih =>
      intro acc hacc hts
      dsimp only [List.foldl_cons]
      obtain ⟨ha1, hp1, hy1⟩ := hinner p.1 nodes acc hacc (hts p List.mem_cons_self) (fun _ h => h)
      obtain ⟨hout, hp2, hrest⟩ := ih _ ha1
        (fun q hq => (hp1.map Prod.fst).subset (hts q (List.mem_cons_of_mem _ hq)))
      refine ⟨hout, hp1.trans hp2, fun q hq y hy hr => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqm
      · exact (hp2.map Prod.fst).subset (hy1 y hy hr)
      · exact hrest q hqm y hy hr
  obtain ⟨hout, hpre, hall⟩ := houter tree tree hwf (fun p hp => List.mem_map_of_mem hp)
  refine ⟨hout, hpre, fun x hx y hy hr => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact hall p hp y hy hr

private lemma bfsWF_init (nodes : List SplitV) {srcs : List SplitV} (hnd : srcs.Nodup)
    (arcs F : List SplitArc) : BfsWF nodes srcs arcs F (bfsInit srcs) := by
  have hmap : (bfsInit srcs).map Prod.fst = srcs := by
    simp [bfsInit, Function.comp_def]
  refine ⟨by rwa [hmap], fun s hs => by rwa [hmap],
    fun x hx => Or.inl (by rwa [hmap] at hx),
    fun p hp => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  exact Or.inl hs

private lemma bfsWF_length_le {nodes srcs : List SplitV} {arcs F : List SplitArc}
    {tree : List (SplitV × SplitV)} (hwf : BfsWF nodes srcs arcs F tree)
    (hsrc_sub : ∀ s ∈ srcs, s ∈ nodes) :
    tree.length ≤ nodes.toFinset.card := by
  obtain ⟨hnd, _, hsub, _⟩ := hwf
  have hcard : (tree.map Prod.fst).toFinset ⊆ nodes.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact (hsub x hx).elim (hsrc_sub x) id
  calc tree.length = (tree.map Prod.fst).length := (List.length_map _).symm
    _ = (tree.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ nodes.toFinset.card := Finset.card_le_card hcard

private lemma bfsTree_spec {nodes srcs : List SplitV} (hsrc_nd : srcs.Nodup)
    (hsrc_sub : ∀ s ∈ srcs, s ∈ nodes) (arcs F : List SplitArc) :
    BfsWF nodes srcs arcs F (bfsTree nodes srcs arcs F) ∧
      ∀ x ∈ (bfsTree nodes srcs arcs F).map Prod.fst, ∀ y ∈ nodes,
        isResArc arcs F x y = true → y ∈ (bfsTree nodes srcs arcs F).map Prod.fst := by
  let f := bfsStep nodes arcs F
  let t : ℕ → List (SplitV × SplitV) := fun i => f^[i] (bfsInit srcs)
  have hwf_i : ∀ i, BfsWF nodes srcs arcs F (t i) := by
    intro i; induction i with
    | zero => exact bfsWF_init nodes hsrc_nd arcs F
    | succ i ih => rw [show t (i + 1) =
      f (t i) from Function.iterate_succ_apply' _ _ _]; exact (bfsWF_step ih).1
  refine ⟨hwf_i nodes.length, ?_⟩
  -- Since `length (t i)` is nondecreasing and bounded by `nodes.length`, some step `i <
  -- nodes.length`
  -- must keep the same length, hence `t (i + 1) = t i`, hence `t nodes.length = t i` is closed!
  have hfix : ∃ i ≤ nodes.length, f (t i) = t i := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ i ≤ nodes.length, (t 0).length + i ≤ (t i).length := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hpre : t i <+: f (t i) := (bfsWF_step (hwf_i i)).2.1
        have hne : f (t i) ≠ t i := hno i (by omega)
        have hlt : (t i).length < (f (t i)).length :=
          lt_of_le_of_ne hpre.length_le fun heq =>
            hne (List.IsPrefix.eq_of_length hpre heq).symm
        have hstep : t (i + 1) = f (t i) := Function.iterate_succ_apply' _ _ _
        rw [hstep]; omega
    rcases srcs with _ | ⟨s₀, ss⟩
    · have h0 := hno 0 (Nat.zero_le _)
      simp [t, f, bfsStep, bfsInit] at h0
    · have ht0_pos : 1 ≤ (t 0).length := by simp [t, bfsInit]
      have hn_pos : 1 ≤ nodes.length :=
        List.length_pos_of_mem (hsrc_sub s₀ List.mem_cons_self)
      have htop := hgrow nodes.length le_rfl
      have hcap : (t nodes.length).length ≤ nodes.length :=
        (bfsWF_length_le (hwf_i nodes.length) hsrc_sub).trans (List.toFinset_card_le nodes)
      omega
  obtain ⟨i, hi, hfi⟩ := hfix
  have heq_end : ∀ k, t (i + k) = t i := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      calc t (i + (k + 1)) = f (t (i + k)) := by
            dsimp only [t]; rw [← Nat.add_assoc, Function.iterate_succ_apply']
        _ = f (t i) := by rw [ih]
        _ = t i := hfi
  have hT : bfsTree nodes srcs arcs F = t i := by
    change t nodes.length = t i
    rw [show nodes.length = i + (nodes.length - i) by omega, heq_end]
  rw [hT]
  intro x hx y hy hr
  have hmem := (bfsWF_step (hwf_i i)).2.2 x hx y hy hr
  change y ∈ (f (t i)).map Prod.fst at hmem
  rwa [hfi] at hmem

/-- `tracePath` from a discovered non-source vertex `t` returns a valid `ResChain` from some
`s ∈ srcs` to `t`. -/
private lemma tracePath_spec {nodes srcs : List SplitV} {arcs F : List SplitArc}
    {tree : List (SplitV × SplitV)} (hwf : BfsWF nodes srcs arcs F tree)
    {t : SplitV} (ht_mem : t ∈ tree.map Prod.fst) (ht_not_src : t ∉ srcs) :
    ∃ s ∈ srcs, ResChain arcs F s t (tracePath srcs tree t) := by
  obtain ⟨hnd, _, _, hpar⟩ := hwf
  -- Prove by induction on `k` that for any `(cur, acc)` with `cur ∈ tree.map Prod.fst`,
  -- `(cur ∈ srcs ∧ acc ≠ [] ∧ ResChain cur t acc)` OR `(cur ∉ srcs ∧ idxOf cur < k ∧ ...)`.
  have hstep_inv : ∀ (k : ℕ) (cur : SplitV) (acc : List SplitArc),
      cur ∈ tree.map Prod.fst →
      (cur.1 = cur.1) →
      (acc = [] ∧ cur = t ∨
        (ResChain arcs F cur t acc ∧
          ∀ e ∈ acc, (tree.map Prod.fst).idxOf cur ≤ (tree.map Prod.fst).idxOf e.1 ∧
            (tree.map Prod.fst).idxOf e.1 < (tree.map Prod.fst).idxOf e.2)) →
      (cur ∈ srcs ∨ (tree.map Prod.fst).idxOf cur < k) →
      let fin := (traceStep srcs tree)^[k] (cur, acc)
      fin.1 ∈ srcs ∧ ResChain arcs F fin.1 t fin.2 := by
    intro k
    induction k with
    | zero =>
      intro cur acc _ _ hacc hbound
      have hcs : cur ∈ srcs := hbound.resolve_right (by omega)
      rcases hacc with ⟨rfl, rfl⟩ | ⟨hrc, _⟩
      · exact absurd hcs ht_not_src
      · exact ⟨hcs, hrc⟩
    | succ k ih =>
      intro cur acc hcur _ hacc hbound
      rw [Function.iterate_succ_apply]
      by_cases hcs : cur ∈ srcs
      · have hfix : traceStep srcs tree (cur, acc) = (cur, acc) := by
          simp [traceStep, hcs]
        rw [hfix]
        exact ih cur acc hcur rfl hacc (Or.inl hcs)
      · have hidx_k : (tree.map Prod.fst).idxOf cur < k + 1 := hbound.resolve_left hcs
        have hfind : ∃ p, tree.find? (fun p => decide (p.1 = cur)) = some p := by
          obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hcur
          by_contra hno
          push Not at hno
          have hnone : tree.find? (fun p => decide (p.1 = cur)) = none := by
            cases hf : tree.find? (fun p => decide (p.1 = cur)) with
            | none => rfl
            | some q => exact absurd hf (hno q)
          exact absurd (decide_eq_true hp1) (by simpa using List.find?_eq_none.mp hnone p hp)
        obtain ⟨p, hfp⟩ := hfind
        have hp_mem : p ∈ tree := List.mem_of_find?_eq_some hfp
        have hp1 : p.1 = cur :=
          of_decide_eq_true (List.find?_some (p :=
            fun q : SplitV × SplitV => decide (q.1 = cur)) hfp)
        obtain ⟨hres, hpar_mem, hlt_idx⟩ := (hpar p hp_mem).resolve_left (hp1 ▸ hcs)
        rw [hp1] at hres hlt_idx
        have hts : traceStep srcs tree (cur, acc) = (p.2, (p.2, cur) :: acc) := by
          have hfb : memListBool srcs cur = false := (memListBool_eq_false_iff _ _).mpr hcs
          simp [traceStep, hfb, hfp]
        rw [hts]
        refine ih p.2 ((p.2, cur) :: acc) hpar_mem rfl (Or.inr ?_) (Or.inr (by omega))
        rcases hacc with ⟨rfl, rfl⟩ | ⟨hrc, hord⟩
        · refine ⟨ResChain.single hres, fun e he => ?_⟩
          rw [List.mem_singleton.mp he]
          exact ⟨le_rfl, hlt_idx⟩
        · have hfresh : ∀ e ∈ acc, (p.2, cur) ≠ e ∧ (p.2, cur) ≠ (e.2, e.1) := by
            intro e he
            obtain ⟨h1, h2⟩ := hord e he
            constructor
            · intro heq; rw [← heq] at h1; dsimp only at h1; omega
            · intro heq; have he2 : p.2 = e.2 := congrArg Prod.fst heq; rw [← he2] at h2; omega
          refine ⟨ResChain.cons hres hfresh hrc, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | hem
          · exact ⟨le_rfl, hlt_idx⟩
          · obtain ⟨h1, h2⟩ := hord e hem
            exact ⟨by omega, h2⟩
  have hlt_len : (tree.map Prod.fst).idxOf t < tree.length := by
    simpa using List.idxOf_lt_length_of_mem ht_mem
  obtain ⟨h1, h2⟩ := hstep_inv tree.length t [] ht_mem rfl (Or.inl ⟨rfl, rfl⟩) (Or.inr hlt_len)
  exact ⟨_, h1, h2⟩

/-! #### `insertNodupNat` and `extractCut` Properties -/

lemma insertNodupNat_foldl_spec (l acc : List ℕ) (hnd : acc.Nodup) :
    (l.foldl insertNodupNat acc).Nodup ∧
      (∀ v, v ∈ l.foldl insertNodupNat acc ↔ v ∈ acc ∨ v ∈ l) ∧
      (l.foldl insertNodupNat acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp [hnd]
  | cons x l ih =>
    dsimp only [List.foldl_cons, insertNodupNat]
    by_cases hx : memListBool acc x = true
    · rw [ite_eq_left hx]
      have hxm : x ∈ acc := (memListBool_eq_true_iff _ _).mp hx
      obtain ⟨h1, h2, h3⟩ := ih acc hnd
      refine ⟨h1, fun v => ?_, by simp; omega⟩
      rw [h2 v, List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (Or.inr ∘ Or.inr),
        fun h => h.elim Or.inl fun h' => h'.elim (fun hv => Or.inl (hv ▸ hxm)) Or.inr⟩
    · rw [ite_eq_right hx]
      have hxnot : x ∉ acc := by simpa using hx
      have hnd' : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton x, fun a ha b hb he => by
          rw [List.mem_singleton.mp hb] at he; exact hxnot (he ▸ ha)⟩
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [x]) hnd'
      refine ⟨h1, fun v => ?_, by simp at h3 ⊢; omega⟩
      simp only [h2 v, List.mem_append, List.mem_cons]
      tauto

/-- **Soundness of `findSmallSeparator`**:
if `X₁` and `X₂` are duplicate-free and disjoint and `findSmallSeparator G U X₁ X₂ b = some S`,
then `S` is a duplicate-free list of at most `b` vertices of `U \ (X₁ ∪ X₂)` separating `X₁` from
`X₂` in `G[U]`. -/
theorem findSmallSeparator_sound (G : Graph) {U X₁ X₂ S : List ℕ} {b : ℕ}
    (hX₁_nd : X₁.Nodup) (hdisj : ∀ x ∈ X₁, x ∉ X₂)
    (hres : findSmallSeparator G U X₁ X₂ b = some S) :
    S.Nodup ∧ S.length ≤ b ∧
      (∀ v ∈ S, v ∈ U ∧ v ∉ X₁ ∧ v ∉ X₂) ∧
      SeparatesIn G.toSimpleGraph {v | v ∈ U} {v | v ∈ X₁} {v | v ∈ X₂} {v | v ∈ S} := by
  unfold findSmallSeparator at hres
  by_cases hdir : (X₁.any fun u => X₂.any fun v => G.adjBool u v) = true
  · rw [ite_eq_left hdir] at hres; cases hres
  · rw [ite_eq_right hdir] at hres
    have hnodirect : ∀ u ∈ X₁, ∀ v ∈ X₂, ¬ G.toSimpleGraph.Adj u v := by
      intro u hu v hv hadj
      apply hdir
      exact List.any_eq_true.mpr ⟨u, hu, List.any_eq_true.mpr
        ⟨v, hv, (G.adjBool_eq_true_iff u v).mpr hadj⟩⟩
    let I := internalVerts U X₁ X₂
    let nodes := splitNodes U X₁ X₂
    let srcs := splitSrcs X₁
    let snks := splitSnks X₂
    let arcs := splitArcs G U X₁ X₂
    have hsrc_nd : srcs.Nodup :=
      hX₁_nd.map fun a b h => by injection h
    have hsrc_sub : ∀ s ∈ srcs, s ∈ nodes := fun s hs =>
      mem_splitNodes.mpr (Or.inl (mem_splitSrcs.mp hs))
    have hdisj_st : ∀ s ∈ srcs, s ∉ snks := by
      rintro ⟨_, b'⟩ hs ht
      rw [mem_splitSrcs] at hs
      rw [mem_splitSnks] at ht
      exact Bool.false_ne_true (ht.1.symm.trans hs.1)
    have hinv : ∀ i : ℕ,
        let st := (sepRound nodes srcs snks arcs I)^[i] ([], none)
        match st.2 with
        | none => IsValidFlow arcs srcs snks st.1 i
        | some S' => S'.Nodup ∧ S'.length + 1 ≤ i ∧
            (∀ v ∈ S', v ∈ U ∧ v ∉ X₁ ∧ v ∉ X₂) ∧
            SeparatesIn G.toSimpleGraph {v | v ∈ U} {v | v ∈ X₁} {v | v ∈ X₂} {v | v ∈ S'} := by
      intro i
      induction i with
      | zero => exact isValidFlow_nil arcs srcs snks
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        dsimp only at ih
        set st := (sepRound nodes srcs snks arcs I)^[i] ([], none)
        cases hst : st.2 with
        | some S' =>
          rw [hst] at ih
          simp only [sepRound, hst]
          exact ⟨ih.1, by omega, ih.2.2⟩
        | none =>
          rw [hst] at ih
          simp only [sepRound, hst]
          set tree := bfsTree nodes srcs arcs st.1
          obtain ⟨hwf, hclosed⟩ := bfsTree_spec hsrc_nd hsrc_sub arcs st.1
          cases hf : tree.find? (fun p => memListBool snks p.1) with
          | some p =>
            dsimp only
            have hp_mem : p.1 ∈ tree.map Prod.fst :=
              List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
            have hp_snk : p.1 ∈ snks :=
              (memListBool_eq_true_iff _ _).mp
                (List.find?_some (p := fun q : SplitV × SplitV => memListBool snks q.1) hf)
            have hp_notsrc : p.1 ∉ srcs := fun hs => hdisj_st p.1 hs hp_snk
            obtain ⟨s, hs, hchain⟩ := tracePath_spec hwf hp_mem hp_notsrc
            exact isValidFlow_augment hdisj_st
              hs hp_snk ih hchain
          | none =>
            dsimp only
            have hnosnk : ∀ t ∈ snks, t ∉ tree.map Prod.fst := by
              intro t ht htm
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htm
              have hfalse := List.find?_eq_none.mp hf p hp
              exact hfalse ((memListBool_eq_true_iff _ _).mpr ht)
            -- Inline disjointness fix for `extractCut_sound`:
            let Rset : Finset SplitV := (tree.map Prod.fst).toFinset
            have hmemR : ∀ z : SplitV,
                (tree.any fun p => decide (p.1 = z)) = true ↔ z ∈ Rset := by
              intro z
              simp only [Rset, List.mem_toFinset, List.mem_map, List.any_eq_true,
                decide_eq_true_eq]
            let crosses : SplitArc → Bool := fun e =>
              (tree.any fun p => decide (p.1 = e.1)) && !(tree.any fun p => decide (p.1 = e.2))
            have hcross_iff : ∀ e, crosses e = true ↔ e.1 ∈ Rset ∧ e.2 ∉ Rset := by
              intro e
              simp only [crosses, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hmemR]
            obtain ⟨hS_nd, hS_mem0, hS_len0⟩ :=
              insertNodupNat_foldl_spec ((st.1.filter crosses).map (cutVertex I)) []
                List.nodup_nil
            have hS_mem : ∀ v, v ∈ extractCut I tree st.1 ↔
                ∃ e ∈ st.1, e.1 ∈ Rset ∧ e.2 ∉ Rset ∧ cutVertex I e = v := by
              intro v
              change v ∈ ((st.1.filter crosses).map (cutVertex I)).foldl insertNodupNat [] ↔ _
              simp only [hS_mem0, List.not_mem_nil, false_or, List.mem_map, List.mem_filter,
                hcross_iff, and_assoc]
            have hno_enter : (st.1.countP fun e => decide (e.1 ∉ Rset ∧ e.2 ∈ Rset)) = 0 := by
              rw [List.countP_eq_zero]
              intro e heF
              simp only [decide_eq_true_eq, not_and]
              intro he1not he2R
              have he1_node : e.1 ∈ nodes := (splitArcs_endpoints (ih.2.1 e heF)).1
              have hres' : isResArc arcs st.1 e.2 e.1 = true := by simp [isResArc, heF]
              exact absurd
                (List.mem_toFinset.mpr
                  (hclosed e.2 (List.mem_toFinset.mp he2R) e.1 he1_node hres')) he1not
            have hcut_id := validFlow_cut_identity ih Rset
              (fun s hs => List.mem_toFinset.mpr (hwf.2.1 s hs))
              (fun t ht hR => hnosnk t ht (List.mem_toFinset.mp hR))
            rw [hno_enter, Nat.cast_zero, sub_zero] at hcut_id
            have hfilt_len : (st.1.filter crosses).length = i := by
              have hcnt : (st.1.filter crosses).length =
                  st.1.countP fun e => decide (e.1 ∈ Rset ∧ e.2 ∉ Rset) := by
                rw [← List.countP_eq_length_filter]
                refine List.countP_congr fun e _ => ?_
                simp only [hcross_iff, decide_eq_true_eq]
              rw [hcnt]; exact_mod_cast hcut_id.symm
            have hS_len : (extractCut I tree st.1).length ≤ i := by
              calc (extractCut I tree st.1).length
                  ≤ 0 + ((st.1.filter crosses).map (cutVertex I)).length := hS_len0
                _ = i := by simp [hfilt_len]
            have hS_sub : ∀ v ∈ extractCut I tree st.1, v ∈ U ∧ v ∉ X₁ ∧ v ∉ X₂ := by
              intro v hv
              obtain ⟨e, heF, _, _, rfl⟩ := (hS_mem v).mp hv
              exact mem_internalVerts.mp (cutVertex_mem_internalVerts (ih.2.1 e heF))
            refine ⟨hS_nd, by omega, hS_sub, ?_⟩
            let S' := extractCut I tree st.1
            have hstep_closed : ∀ x y : SplitV, (x, y) ∈ arcs → x ∈ Rset → y ∉ Rset →
                cutVertex I (x, y) ∈ S' := by
              intro x y hxy hxR hyR
              have hy_node : y ∈ nodes := (splitArcs_endpoints hxy).2.1
              have hxyF : (x, y) ∈ st.1 := by
                by_contra hnotF
                have hr : isResArc arcs st.1 x y = true := by simp [isResArc, hxy, hnotF]
                exact hyR (List.mem_toFinset.mpr
                  (hclosed x (List.mem_toFinset.mp hxR) y hy_node hr))
              exact (hS_mem _).mpr ⟨(x, y), hxyF, hxR, hyR, rfl⟩
            have hwalk : ∀ a c : {v : ℕ // v ∈ ({v | v ∈ U} : Set ℕ) \ {v | v ∈ S'}},
                (G.toSimpleGraph.induce ({v | v ∈ U} \ {v | v ∈ S'})).Reachable a c →
                ((a.1 ∈ X₁ ∨ a.1 ∈ I) ∧ (a.1, true) ∈ Rset) →
                ((c.1 ∈ X₁ ∨ c.1 ∈ I) ∧ (c.1, true) ∈ Rset) := by
              intro a c ⟨wlk⟩
              induction wlk with
              | nil => exact id
              | @cons x y _ hxy _ ihw =>
                intro ⟨hx_or, hxR⟩
                apply ihw
                obtain ⟨hyU, hyS⟩ := y.2
                by_cases hy1 : y.1 ∈ X₁
                · exact ⟨Or.inl hy1, List.mem_toFinset.mpr
                    (hwf.2.1 (y.1, true) (mem_splitSrcs.mpr ⟨rfl, hy1⟩))⟩
                · by_cases hy2 : y.1 ∈ X₂
                  · exfalso
                    rcases hx_or with hx1 | hxI
                    · exact hnodirect x.1 hx1 y.1 hy2 hxy
                    · have harc : ((x.1, true), (y.1, false)) ∈ arcs :=
                        mem_splitArcs.mpr (Or.inr (Or.inr
                          ⟨x.1, hxI, y.1, List.mem_append_right _ hy2, hxy, rfl⟩))
                      have hy_notR : (y.1, false) ∉ Rset := fun hR =>
                        hnosnk (y.1, false) (mem_splitSnks.mpr ⟨rfl, hy2⟩)
                          (List.mem_toFinset.mp hR)
                      have hcv := hstep_closed _ _ harc hxR hy_notR
                      have hy_notI : y.1 ∉ I := fun h => (mem_internalVerts.mp h).2.2 hy2
                      have hcv_eq : cutVertex I ((x.1, true), (y.1, false)) = x.1 := by
                        simp [cutVertex, hy_notI]
                      exact x.2.2 (hcv_eq ▸ hcv)
                  · have hyI : y.1 ∈ I := mem_internalVerts.mpr ⟨hyU, hy1, hy2⟩
                    have harc1 : ((x.1, true), (y.1, false)) ∈ arcs := by
                      rcases hx_or with hx1 | hxI
                      · exact mem_splitArcs.mpr (Or.inr (Or.inl ⟨x.1, hx1, y.1, hyI, hxy, rfl⟩))
                      · exact mem_splitArcs.mpr (Or.inr (Or.inr
                          ⟨x.1, hxI, y.1, List.mem_append_left _ hyI, hxy, rfl⟩))
                    have hyfR : (y.1, false) ∈ Rset := by
                      by_contra hnot
                      have hcv := hstep_closed _ _ harc1 hxR hnot
                      have hcv_eq : cutVertex I ((x.1, true), (y.1, false)) = y.1 := by
                        simp [cutVertex, hyI]
                      exact hyS (hcv_eq ▸ hcv)
                    have harc2 : ((y.1, false), (y.1, true)) ∈ arcs :=
                      mem_splitArcs.mpr (Or.inl ⟨y.1, hyI, rfl⟩)
                    have hytR : (y.1, true) ∈ Rset := by
                      by_contra hnot
                      have hcv := hstep_closed _ _ harc2 hyfR hnot
                      have hcv_eq : cutVertex I ((y.1, false), (y.1, true)) = y.1 := by
                        simp [cutVertex, hyI]
                      exact hyS (hcv_eq ▸ hcv)
                    exact ⟨Or.inr hyI, hytR⟩
            intro u₁ hu₁ hu₁X u₂ hu₂ hu₂X hreach
            have hu₁R : (u₁, true) ∈ Rset :=
              List.mem_toFinset.mpr (hwf.2.1 (u₁, true) (mem_splitSrcs.mpr ⟨rfl, hu₁X⟩))
            obtain ⟨hu₂_or, _⟩ := hwalk ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hreach ⟨Or.inl hu₁X, hu₁R⟩
            rcases hu₂_or with hu₂1 | hu₂I
            · exact hdisj u₂ hu₂1 hu₂X
            · exact (mem_internalVerts.mp hu₂I).2.2 hu₂X
    have hfin := hinv (b + 1)
    dsimp only at hfin
    rw [hres] at hfin
    exact ⟨hfin.1, by omega, hfin.2.2⟩

/-- **Completeness of `findSmallSeparator` (Menger cut bound)**:
if `X₁` is duplicate-free, `X₁, X₂ ⊆ U`, `X₁` and `X₂` are disjoint, and there exists a vertex
separator `T : Finset ℕ` with `T ⊆ U \ (X₁ ∪ X₂)` and `T.card ≤ b` separating `X₁` from `X₂` in
`G[U]`, then `findSmallSeparator G U X₁ X₂ b` returns `some S`. -/
theorem findSmallSeparator_complete (G : Graph) {U X₁ X₂ : List ℕ} {b : ℕ}
    (hX₁_nd : X₁.Nodup) (hX₁_sub : ∀ u ∈ X₁, u ∈ U) (hX₂_sub : ∀ v ∈ X₂, v ∈ U)
    {T : Finset ℕ} (hT_sub : ∀ t ∈ T, t ∈ U ∧ t ∉ X₁ ∧ t ∉ X₂) (hT_card : T.card ≤ b)
    (hT_sep : SeparatesIn G.toSimpleGraph {v | v ∈ U} {v | v ∈ X₁} {v | v ∈ X₂} (T : Set ℕ)) :
    ∃ S : List ℕ, findSmallSeparator G U X₁ X₂ b = some S := by
  classical
  have hnodirect : (X₁.any fun u => X₂.any fun v => G.adjBool u v) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨u, hu, hv_any⟩ := List.any_eq_true.mp htrue
    obtain ⟨v, hv, hadj_b⟩ := List.any_eq_true.mp hv_any
    have hadj : G.toSimpleGraph.Adj u v := (G.adjBool_eq_true_iff u v).mp hadj_b
    have hu' : u ∈ ({w | w ∈ U} : Set ℕ) \ (T : Set ℕ) :=
      ⟨hX₁_sub u hu, fun hT => (hT_sub u hT).2.1 hu⟩
    have hv' : v ∈ ({w | w ∈ U} : Set ℕ) \ (T : Set ℕ) :=
      ⟨hX₂_sub v hv, fun hT => (hT_sub v hT).2.2 hv⟩
    exact hT_sep u hu' hu v hv' hv (SimpleGraph.Adj.reachable hadj)
  unfold findSmallSeparator
  rw [ite_eq_right (by simp [hnodirect])]
  let I := internalVerts U X₁ X₂
  let nodes := splitNodes U X₁ X₂
  let srcs := splitSrcs X₁
  let snks := splitSnks X₂
  let arcs := splitArcs G U X₁ X₂
  have hsrc_nd : srcs.Nodup := hX₁_nd.map fun a c h => by injection h
  have hsrc_sub : ∀ s ∈ srcs, s ∈ nodes := fun s hs =>
    mem_splitNodes.mpr (Or.inl (mem_splitSrcs.mp hs))
  have hdisj_st : ∀ s ∈ srcs, s ∉ snks := by
    rintro ⟨_, b'⟩ hs ht
    rw [mem_splitSrcs] at hs; rw [mem_splitSnks] at ht
    exact Bool.false_ne_true (ht.1.symm.trans hs.1)
  set out := ((sepRound nodes srcs snks arcs I)^[b + 1] ([], none)).2
  cases hout : out with
  | some S => exact ⟨S, rfl⟩
  | none =>
    exfalso
    -- Since the final `.2` is `none`, every round augmented and the final flow has value `b + 1`!
    have hnone_val : ∀ i : ℕ,
        ((sepRound nodes srcs snks arcs I)^[i] ([], none)).2 = none →
        IsValidFlow arcs srcs snks ((sepRound nodes srcs snks arcs I)^[i] ([], none)).1 i := by
      intro i
      induction i with
      | zero => intro _; exact isValidFlow_nil arcs srcs snks
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        set st := (sepRound nodes srcs snks arcs I)^[i] ([], none)
        cases hst : st.2 with
        | some S' => simp [sepRound, hst]
        | none =>
          have hFi := ih hst
          simp only [sepRound, hst]
          set tree := bfsTree nodes srcs arcs st.1
          obtain ⟨hwf, _⟩ := bfsTree_spec hsrc_nd hsrc_sub arcs st.1
          cases hf : tree.find? (fun p => memListBool snks p.1) with
          | none => simp
          | some p =>
            intro _
            dsimp only
            have hp_mem : p.1 ∈ tree.map Prod.fst :=
              List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
            have hp_snk : p.1 ∈ snks :=
              (memListBool_eq_true_iff _ _).mp
                (List.find?_some (p := fun q : SplitV × SplitV => memListBool snks q.1) hf)
            obtain ⟨s, hs, hchain⟩ :=
              tracePath_spec hwf hp_mem (fun hs => hdisj_st p.1 hs hp_snk)
            exact isValidFlow_augment hdisj_st
              hs hp_snk hFi hchain
    have hFb := hnone_val (b + 1) hout
    set F := ((sepRound nodes srcs snks arcs I)^[b + 1] ([], none)).1
    -- Construct the Menger cut `R_T` induced by `T` and prove `b + 1 ≤ T.card ≤ b`!
    let H := G.toSimpleGraph.induce ({w : ℕ | w ∈ U} \ (T : Set ℕ))
    let reach1 : ℕ → Prop := fun w =>
      ∃ (hw : w ∈ ({z : ℕ | z ∈ U} : Set ℕ) \ (T : Set ℕ)) (u₁ : ℕ)
        (hu₁ : u₁ ∈ ({z : ℕ | z ∈ U} : Set ℕ) \ (T : Set ℕ)),
        u₁ ∈ X₁ ∧ H.Reachable ⟨u₁, hu₁⟩ ⟨w, hw⟩
    let R_T : Finset SplitV :=
      nodes.toFinset.filter fun z =>
        (z.2 = true ∧ reach1 z.1) ∨
        (z.2 = false ∧ ((z.1 ∈ I ∧ reach1 z.1) ∨ z.1 ∈ T))
    have hsrc_RT : ∀ s ∈ srcs, s ∈ R_T := by
      intro s hs
      have hs1 := mem_splitSrcs.mp hs
      have hu' : s.1 ∈ ({z : ℕ | z ∈ U} : Set ℕ) \ (T : Set ℕ) :=
        ⟨hX₁_sub s.1 hs1.2, fun hT => (hT_sub s.1 hT).2.1 hs1.2⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hsrc_sub s hs),
        Or.inl ⟨hs1.1, hu', s.1, hu', hs1.2, SimpleGraph.Reachable.refl _⟩⟩
    have hsnk_RT : ∀ t ∈ snks, t ∉ R_T := by
      intro t ht hR
      have ht2 := mem_splitSnks.mp ht
      rcases (Finset.mem_filter.mp hR).2 with ⟨hb1, _⟩ | ⟨_, ⟨htI, _⟩ | htT⟩
      · exact Bool.false_ne_true (ht2.1.symm.trans hb1)
      · exact (mem_internalVerts.mp htI).2.2 ht2.2
      · exact (hT_sub t.1 htT).2.2 ht2.2
    have hcut := validFlow_cut_identity hFb R_T hsrc_RT hsnk_RT
    -- Every arc `e ∈ F` with `e.1 ∈ R_T` and `e.2 ∉ R_T` is `((t, false), (t, true))` for `t ∈ T`!
    let leaveSet : Finset SplitArc :=
      F.toFinset.filter fun e => e.1 ∈ R_T ∧ e.2 ∉ R_T
    have hleave_sub : leaveSet ⊆ T.image fun t => ((t, false), (t, true)) := by
      intro e he
      obtain ⟨heF, he1, he2⟩ := Finset.mem_filter.mp he
      have harc : e ∈ arcs := hFb.2.1 e (List.mem_toFinset.mp heF)
      have he2_node : e.2 ∈ nodes.toFinset :=
        List.mem_toFinset.mpr (splitArcs_endpoints harc).2.1
      rcases mem_splitArcs.mp harc with
        ⟨v, hvI, rfl⟩ | ⟨u, _, v, hvI, hadj, rfl⟩ | ⟨u, _, v, hvIX, hadj, rfl⟩
      · rcases (Finset.mem_filter.mp he1).2 with ⟨hb1, _⟩ | ⟨_, ⟨_, hr1⟩ | hvT⟩
        · cases hb1
        · exact absurd (Finset.mem_filter.mpr ⟨he2_node, Or.inl ⟨rfl, hr1⟩⟩) he2
        · exact Finset.mem_image.mpr ⟨v, hvT, rfl⟩
      · have hr_u : reach1 u := by
          rcases (Finset.mem_filter.mp he1).2 with ⟨_, hr⟩ | ⟨hb2, _⟩
          · exact hr
          · cases hb2
        by_cases hvT : v ∈ T
        · exact absurd (Finset.mem_filter.mpr ⟨he2_node, Or.inr ⟨rfl, Or.inr hvT⟩⟩) he2
        · obtain ⟨hu', u₁, hu₁, hu₁X, hru⟩ := hr_u
          have hv' : v ∈ ({z : ℕ | z ∈ U} : Set ℕ) \ (T : Set ℕ) :=
            ⟨(mem_internalVerts.mp hvI).1, hvT⟩
          have hrv : reach1 v := ⟨hv', u₁, hu₁, hu₁X, hru.trans (SimpleGraph.Adj.reachable hadj)⟩
          exact absurd (Finset.mem_filter.mpr ⟨he2_node, Or.inr ⟨rfl, Or.inl ⟨hvI, hrv⟩⟩⟩) he2
      · have hr_u : reach1 u := by
          rcases (Finset.mem_filter.mp he1).2 with ⟨_, hr⟩ | ⟨hb2, _⟩
          · exact hr
          · cases hb2
        obtain ⟨hu', u₁, hu₁, hu₁X, hru⟩ := hr_u
        rcases List.mem_append.mp hvIX with hvI | hv2
        · by_cases hvT : v ∈ T
          · exact absurd (Finset.mem_filter.mpr ⟨he2_node, Or.inr ⟨rfl, Or.inr hvT⟩⟩) he2
          · have hv' : v ∈ ({z : ℕ | z ∈ U} : Set ℕ) \ (T : Set ℕ) :=
              ⟨(mem_internalVerts.mp hvI).1, hvT⟩
            have hrv : reach1 v :=
              ⟨hv', u₁, hu₁, hu₁X, hru.trans (SimpleGraph.Adj.reachable hadj)⟩
            exact absurd (Finset.mem_filter.mpr ⟨he2_node, Or.inr ⟨rfl, Or.inl ⟨hvI, hrv⟩⟩⟩) he2
        · exfalso
          have hv' : v ∈ ({z : ℕ | z ∈ U} : Set ℕ) \ (T : Set ℕ) :=
            ⟨hX₂_sub v hv2, fun hT => (hT_sub v hT).2.2 hv2⟩
          exact hT_sep u₁ hu₁ hu₁X v hv' hv2 (hru.trans (SimpleGraph.Adj.reachable hadj))
    have hcount_eq : (F.countP fun e => decide (e.1 ∈ R_T ∧ e.2 ∉ R_T)) = leaveSet.card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hFb.1.filter _)]
      congr 1; ext e; simp [leaveSet]
    have hleave_le : leaveSet.card ≤ T.card :=
      (Finset.card_le_card hleave_sub).trans Finset.card_image_le
    rw [hcount_eq] at hcut
    omega

end Papers.arxiv_1904_12503
