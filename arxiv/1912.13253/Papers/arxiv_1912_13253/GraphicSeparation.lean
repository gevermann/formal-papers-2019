module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Proof of Nash-Williams'
   Intersection Conjecture for countable matroids", arXiv:1912.13253v6,
   https://arxiv.org/abs/1912.13253v6 (published in Advances in Mathematics, 2021,
   https://doi.org/10.1016/j.aim.2021.107608). Original paper copyright (c) 2019 Attila Joó,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.InfiniteMatroid.DirectSum

/-!
# The Graphic Matroid $M(K_{2,\mathbb{N}})$ and Strict Separation from Direct Sums of Finite Rank

This module constructs the canonical infinite complete bipartite multigraph $K_{2,\mathbb{N}}$
(`kTwoNatGraph : Graph (Bool ⊕ ℕ) (Bool × ℕ)`), defines its countable infinite-rank
`2`-connected graphic cycle matroid $M(K_{2,\mathbb{N}})$ as
`kTwoNatMatroid := kTwoNatGraph.cycleMatroid`, and proves the strict intended-domain
separation between the Aharoni–Ziv direct-sum matroid intersection theorem (Theorem 1.2) and
Joó's countable finitary matroid intersection theorem (Theorem 1.3) from Attila Joó,
*Proof of Nash-Williams' Intersection Conjecture for countable matroids* (arXiv:1912.13253v6).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_1912_13253`:

- `kTwoNatGraph`, `vertexSet_kTwoNatGraph`, `edgeSet_kTwoNatGraph`, `kTwoNatGraph_isLink`,
  `instSimpleKTwoNatGraph`, `kTwoNatGraph_isBipartiteWith`, `kTwoNatGraph_isBipartite`,
  `kTwoNatGraph_adj`, `kTwoNatGraph_toSimpleGraph`, `spanningCoe_kTwoNatGraph_toSimpleGraph`,
  `kTwoNatGraphToSimpleGraphIso`, `kTwoNatFourCycle`, `isCycle_kTwoNatFourCycle`,
  `edges_kTwoNatFourCycle`, `isForest_kTwoNatGraph_restrict_iff`: the multigraph $K_{2,\mathbb{N}}$,
  its identification with `completeBipartiteGraph Bool ℕ`, its `4`-cycles, and characterization of
  its forest edge subsets.
- `kTwoNatMatroid`, `kTwoNatMatroid_def`, `kTwoNatMatroid_ground`, `kTwoNatMatroid_indep_iff`,
  `instFinitaryKTwoNatMatroid`: the finitary graphic cycle matroid
  $M(K_{2,\mathbb{N}}) = \mathrm{kTwoNatGraph.cycleMatroid}$ on `Set.univ : Set (Bool × ℕ)`.
- `kTwoNatMatroid_isCircuit_of_ne`, `not_rankFinite_kTwoNatMatroid`, `kTwoNatMatroid_connected`,
  `instConnectedKTwoNatMatroid`, `not_isDirectSumOfFiniteRank_kTwoNatMatroid`,
  `not_isDirectSumOfFinite_kTwoNatMatroid`, `exists_not_isDirectSumOfFiniteRank`,
  `exists_countable_finitary_hasIntersectionProperty_not_isDirectSumOfFiniteRank`: `4`-circuit
  connectivity, infinite rank, failure of `Matroid.IsDirectSumOfFiniteRank`, and a pair of
  distinct countable finitary matroids covered by Theorem 1.3 but outside Theorem 1.2 in both
  directions.

## Source correspondence

In arXiv:1912.13253v6 (`main.tex`):
- Strict separation between Theorem 1.2 and Theorem 1.3 (Section 1):
  `kTwoNatGraph`, `kTwoNatGraph_toSimpleGraph`, `isForest_kTwoNatGraph_restrict_iff`,
  `kTwoNatMatroid`, `kTwoNatMatroid_def`, `not_rankFinite_kTwoNatMatroid`,
  `kTwoNatMatroid_connected`, `not_isDirectSumOfFiniteRank_kTwoNatMatroid`,
  `exists_not_isDirectSumOfFiniteRank`,
  `exists_countable_finitary_hasIntersectionProperty_not_isDirectSumOfFiniteRank`.
-/

public section

open Set Function
open scoped Graph SimpleGraph

namespace Papers.arxiv_1912_13253

/-! ### 1. The Infinite Complete Bipartite Multigraph $K_{2,\mathbb{N}}$ and Its Forest Subsets -/

section KTwoNatGraph

open Graph

/-- The canonical infinite complete bipartite multigraph $K_{2,\mathbb{N}}$ on vertex set
`Set.univ : Set (Bool ⊕ ℕ)` and edge set `Set.univ : Set (Bool × ℕ)`, where each edge `(b, n)`
links the left vertex `Sum.inl b` and the right vertex `Sum.inr n`. -/
@[expose] def kTwoNatGraph : Graph (Bool ⊕ ℕ) (Bool × ℕ) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨ (x = Sum.inr e.2 ∧ y = Sum.inl e.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl h.symm)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨Sum.inl e.1, Sum.inr e.2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ x _ _ := mem_univ x

/-- The vertex set of `kTwoNatGraph` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_kTwoNatGraph : V(kTwoNatGraph) = Set.univ := rfl

/-- The edge set of `kTwoNatGraph` is `Set.univ`. -/
@[simp, grind =]
theorem edgeSet_kTwoNatGraph : E(kTwoNatGraph) = Set.univ := rfl

/-- In `kTwoNatGraph`, edge `e` links `x` and `y` if and only if `{x, y}` consists of
`Sum.inl e.1` and `Sum.inr e.2`. -/
@[simp, grind =]
theorem kTwoNatGraph_isLink (e : Bool × ℕ) (x y : Bool ⊕ ℕ) :
    kTwoNatGraph.IsLink e x y ↔
      (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨ (x = Sum.inr e.2 ∧ y = Sum.inl e.1) :=
  Iff.rfl

/-- `kTwoNatGraph` is a simple multigraph (loopless and without parallel edges). -/
scoped instance instSimpleKTwoNatGraph : kTwoNatGraph.Simple where
  not_isLoopAt e x h := by
    rw [← isLink_self_iff, kTwoNatGraph_isLink] at h
    rcases h with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;> exact absurd (hx₁.symm.trans hx₂) (by simp)
  eq_of_isLink := by
    rintro ⟨b₁, n₁⟩ ⟨b₂, n₂⟩ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    · exact absurd h₁ (by simp)
    · exact absurd h₁ (by simp)
    · exact Prod.ext (Sum.inl.inj h₂) (Sum.inr.inj h₁)

/-- `kTwoNatGraph` admits the displayed bipartition `(range Sum.inl, range Sum.inr)`. -/
theorem kTwoNatGraph_isBipartiteWith :
    kTwoNatGraph.IsBipartiteWith (range Sum.inl) (range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hb⟩ ⟨_, hn⟩ ↦ absurd (hb.trans hn.symm) (by simp)
  vertexSet_subset x _ := by
    rcases x with b | n
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
  mem_of_isLink := by
    rintro ⟨b, n⟩ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨⟨b, rfl⟩, ⟨n, rfl⟩⟩
    · exact Or.inr ⟨⟨n, rfl⟩, ⟨b, rfl⟩⟩

/-- `kTwoNatGraph` is a bipartite multigraph. -/
theorem kTwoNatGraph_isBipartite : kTwoNatGraph.IsBipartite :=
  (isBipartite_def kTwoNatGraph).mpr ⟨range Sum.inl, range Sum.inr, kTwoNatGraph_isBipartiteWith⟩

/-- Two vertices in `kTwoNatGraph` are adjacent if and only if they are adjacent in
`completeBipartiteGraph Bool ℕ`. -/
@[simp, grind =]
theorem kTwoNatGraph_adj (x y : Bool ⊕ ℕ) :
    kTwoNatGraph.Adj x y ↔ (completeBipartiteGraph Bool ℕ).Adj x y := by
  rw [Graph.Adj, completeBipartiteGraph_adj]
  rcases x with b | m <;> rcases y with c | n
  · simp
  · simp only [kTwoNatGraph_isLink, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
      or_false, Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl, iff_true]
    exact ⟨(b, n), rfl, rfl⟩
  · simp only [kTwoNatGraph_isLink, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
      false_or, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, and_self,
      or_true, iff_true]
    exact ⟨(c, m), rfl, rfl⟩
  · simp

/-- On `V(kTwoNatGraph)`, the underlying simple graph `kTwoNatGraph.toSimpleGraph` equals
`(completeBipartiteGraph Bool ℕ).induce V(kTwoNatGraph)`. -/
theorem kTwoNatGraph_toSimpleGraph :
    kTwoNatGraph.toSimpleGraph = (completeBipartiteGraph Bool ℕ).induce V(kTwoNatGraph) := by
  ext u v
  rw [kTwoNatGraph.toSimpleGraph_adj_iff, SimpleGraph.induce_adj, kTwoNatGraph_adj]

/-- Coercing `kTwoNatGraph.toSimpleGraph` to the ambient vertex type `Bool ⊕ ℕ` recovers
`completeBipartiteGraph Bool ℕ` on the nose. -/
theorem spanningCoe_kTwoNatGraph_toSimpleGraph :
    kTwoNatGraph.toSimpleGraph.spanningCoe = completeBipartiteGraph Bool ℕ := by
  rw [kTwoNatGraph_toSimpleGraph, vertexSet_kTwoNatGraph, SimpleGraph.spanningCoe_induce_univ]

/-- Canonical simple-graph isomorphism between `kTwoNatGraph.toSimpleGraph` and
`completeBipartiteGraph Bool ℕ`. -/
@[expose] def kTwoNatGraphToSimpleGraphIso :
    kTwoNatGraph.toSimpleGraph ≃g completeBipartiteGraph Bool ℕ where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    change (completeBipartiteGraph Bool ℕ).Adj u.1 v.1 ↔ kTwoNatGraph.toSimpleGraph.Adj u v
    rw [← kTwoNatGraph_adj, kTwoNatGraph.toSimpleGraph_adj_iff]

/-- The canonical closed `4`-walk in `kTwoNatGraph` traversing `(false, m)`, `(true, m)`,
`(true, n)`, and `(false, n)` from `Sum.inl false` back to `Sum.inl false`. -/
@[expose] def kTwoNatFourCycle (m n : ℕ) : kTwoNatGraph.Walk (Sum.inl false) (Sum.inl false) :=
  .cons (false, m) ((kTwoNatGraph_isLink (false, m) (Sum.inl false) (Sum.inr m)).mpr
      (Or.inl ⟨rfl, rfl⟩))
    (.cons (true, m) ((kTwoNatGraph_isLink (true, m) (Sum.inr m) (Sum.inl true)).mpr
        (Or.inr ⟨rfl, rfl⟩))
      (.cons (true, n) ((kTwoNatGraph_isLink (true, n) (Sum.inl true) (Sum.inr n)).mpr
          (Or.inl ⟨rfl, rfl⟩))
        (.cons (false, n) ((kTwoNatGraph_isLink (false, n) (Sum.inr n) (Sum.inl false)).mpr
            (Or.inr ⟨rfl, rfl⟩)) .nil)))

/-- When `m ≠ n`, `kTwoNatFourCycle m n` is a cycle in `kTwoNatGraph`. -/
theorem isCycle_kTwoNatFourCycle {m n : ℕ} (hmn : m ≠ n) :
    (kTwoNatFourCycle m n).IsCycle := by
  rw [kTwoNatFourCycle, Walk.cons_isCycle_iff]
  simp [Walk.isPath_def, hmn]

/-- The set of edges traversed by `kTwoNatFourCycle m n` is
`{(false, m), (true, m), (false, n), (true, n)}`. -/
theorem edges_kTwoNatFourCycle (m n : ℕ) :
    {e | e ∈ (kTwoNatFourCycle m n).edges} = {(false, m), (true, m), (false, n), (true, n)} := by
  ext e
  simp only [kTwoNatFourCycle, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  tauto

private lemma restrict_kTwoNatGraph_isLink_inl {I : Set (Bool × ℕ)} {e : Bool × ℕ} {b : Bool}
    {y : Bool ⊕ ℕ} :
    (kTwoNatGraph.restrict I).IsLink e (Sum.inl b) y ↔
      ∃ k, e = (b, k) ∧ e ∈ I ∧ y = Sum.inr k := by
  rcases e with ⟨c, k⟩
  simp only [restrict_isLink, kTwoNatGraph_isLink, Sum.inl.injEq, reduceCtorEq, false_and, or_false]
  constructor
  · rintro ⟨heI, rfl, rfl⟩
    exact ⟨k, rfl, heI, rfl⟩
  · rintro ⟨m, heq, heI, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨heI, rfl, rfl⟩

private lemma restrict_kTwoNatGraph_isLink_inr {I : Set (Bool × ℕ)} {e : Bool × ℕ} {k : ℕ}
    {y : Bool ⊕ ℕ} :
    (kTwoNatGraph.restrict I).IsLink e (Sum.inr k) y ↔
      ∃ c, e = (c, k) ∧ e ∈ I ∧ y = Sum.inl c := by
  rcases e with ⟨c, m⟩
  simp only [restrict_isLink, kTwoNatGraph_isLink, reduceCtorEq, false_and, Sum.inr.injEq, false_or]
  constructor
  · rintro ⟨heI, rfl, rfl⟩
    exact ⟨c, rfl, heI, rfl⟩
  · rintro ⟨b, heq, heI, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨heI, rfl, rfl⟩

private lemma mem_kTwoDoubleSet_of_ne {I : Set (Bool × ℕ)} {b₁ b₂ : Bool} {k : ℕ}
    (h₁ : (b₁, k) ∈ I) (h₂ : (b₂, k) ∈ I) (hne : (b₁, k) ≠ (b₂, k)) :
    (false, k) ∈ I ∧ (true, k) ∈ I := by
  cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₂, h₁⟩
  · exact (hne rfl).elim

/-- An edge restriction `kTwoNatGraph.restrict I` is a forest if and only if at most one right-hand
vertex `n : ℕ` has both incident edges `(false, n)` and `(true, n)` in `I`. -/
@[simp, grind =]
theorem isForest_kTwoNatGraph_restrict_iff {I : Set (Bool × ℕ)} :
    (kTwoNatGraph.restrict I).IsForest ↔
      {n : ℕ | (false, n) ∈ I ∧ (true, n) ∈ I}.Subsingleton := by
  constructor
  · intro hF m hm n hn
    by_contra hmn
    have hpI : ∀ e, e ∈ (kTwoNatFourCycle m n).edges → e ∈ E(kTwoNatGraph.restrict I) := by
      intro e he
      simp only [edgeSet_restrict, edgeSet_kTwoNatGraph, univ_inter]
      simp only [kTwoNatFourCycle, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      exacts [hm.1, hm.2, hn.2, hn.1]
    exact isForest_def.mp hF ((kTwoNatFourCycle m n).transfer restrict_le hpI)
      ((Walk.isCycle_transfer restrict_le (kTwoNatFourCycle m n) hpI).mpr
        (isCycle_kTwoNatFourCycle hmn))
  · intro hI
    refine isForest_def.mpr fun u p hp ↦ ?_
    have hSimple : (kTwoNatGraph.restrict I).Simple := instSimpleKTwoNatGraph.anti restrict_le
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ v₁ _ e₁ h₁ p₁ =>
      cases p₁ with
      | nil => exact hSimple.not_isLoopAt e₁ u h₁
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        cases p₂ with
        | nil =>
          have heq : e₁ = e₂ := h₁.eq h₂.symm
          have hnodup : [e₁, e₂].Nodup := by
            simpa only [Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil] using hp.isTrail
          exact (List.nodup_cons.mp hnodup).1 (by simp [heq])
        | @cons _ v₃ _ e₃ h₃ p₃ =>
          rcases u with b₀ | m
          · obtain ⟨m, rfl, he₁I, rfl⟩ := restrict_kTwoNatGraph_isLink_inl.mp h₁
            obtain ⟨b₁, rfl, he₂I, rfl⟩ := restrict_kTwoNatGraph_isLink_inr.mp h₂
            obtain ⟨n, rfl, he₃I, rfl⟩ := restrict_kTwoNatGraph_isLink_inl.mp h₃
            cases p₃ with
            | @cons _ v₄ _ e₄ h₄ p₄ =>
              obtain ⟨b₂, rfl, he₄I, rfl⟩ := restrict_kTwoNatGraph_isLink_inr.mp h₄
              have htrail : ((b₀, m) :: (b₁, m) :: (b₁, n) :: (b₂, n) :: p₄.edges).Nodup := by
                simpa only [Walk.isTrail_def, Walk.edges_cons] using hp.isTrail
              have hne₁₂ : (b₀, m) ≠ (b₁, m) :=
                fun h ↦ (List.nodup_cons.mp htrail).1 (by simp [h])
              have htrail₂ := (List.nodup_cons.mp (List.nodup_cons.mp htrail).2).2
              have hne₃₄ : (b₁, n) ≠ (b₂, n) :=
                fun h ↦ (List.nodup_cons.mp htrail₂).1 (by simp [h])
              have htail : (Sum.inr m :: Sum.inl b₁ :: Sum.inr n :: p₄.support).Nodup := by
                simpa only [Walk.support_cons, List.tail_cons] using hp.support_tail_nodup
              have hmn : m ≠ n :=
                fun h ↦ (List.nodup_cons.mp htail).1 (by simp [h])
              exact hmn (hI (mem_kTwoDoubleSet_of_ne he₁I he₂I hne₁₂)
                (mem_kTwoDoubleSet_of_ne he₃I he₄I hne₃₄))
          · obtain ⟨b₁, rfl, he₁I, rfl⟩ := restrict_kTwoNatGraph_isLink_inr.mp h₁
            obtain ⟨n, rfl, he₂I, rfl⟩ := restrict_kTwoNatGraph_isLink_inl.mp h₂
            obtain ⟨b₂, rfl, he₃I, rfl⟩ := restrict_kTwoNatGraph_isLink_inr.mp h₃
            have hrev : ∃ b₃, (b₃, m) ∈ I ∧ (b₃, m) ∈ p₃.edges := by
              generalize hq : p₃.reverse = q
              cases q with
              | @cons _ _ _ e₄ h₄ q' =>
                obtain ⟨b₃, rfl, he₄I, _⟩ := restrict_kTwoNatGraph_isLink_inr.mp h₄
                have hmem : (b₃, m) ∈ p₃.reverse.edges := by simp [hq]
                rw [Walk.edges_reverse, List.mem_reverse] at hmem
                exact ⟨b₃, he₄I, hmem⟩
            obtain ⟨b₃, he₄I, he₄mem⟩ := hrev
            have htrail : ((b₁, m) :: (b₁, n) :: (b₂, n) :: p₃.edges).Nodup := by
              simpa only [Walk.isTrail_def, Walk.edges_cons] using hp.isTrail
            have hne₁₄ : (b₁, m) ≠ (b₃, m) :=
              fun h ↦ (List.nodup_cons.mp htrail).1 (by simp [h, he₄mem])
            have hne₂₃ : (b₁, n) ≠ (b₂, n) :=
              fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp htrail).2).1 (by simp [h])
            have htail : (Sum.inl b₁ :: Sum.inr n :: p₃.support).Nodup := by
              simpa only [Walk.support_cons, List.tail_cons] using hp.support_tail_nodup
            have hnm : n ≠ m := fun h ↦
              (List.nodup_cons.mp (List.nodup_cons.mp htail).2).1
                (h ▸ p₃.end_mem_support)
            exact hnm.symm (hI (mem_kTwoDoubleSet_of_ne he₁I he₄I hne₁₄)
              (mem_kTwoDoubleSet_of_ne he₂I he₃I hne₂₃))

end KTwoNatGraph

/-! ### 2. The Graphic Cycle Matroid $M(K_{2,\mathbb{N}})$ -/

section KTwoNatMatroid

open Matroid

/-- The graphic cycle matroid $M(K_{2,\mathbb{N}})$ on edge set `Set.univ : Set (Bool × ℕ)`,
defined directly as `kTwoNatGraph.cycleMatroid`. -/
@[expose] noncomputable def kTwoNatMatroid : Matroid (Bool × ℕ) :=
  kTwoNatGraph.cycleMatroid

/-- Definitional unfolding of `kTwoNatMatroid` as the graphic cycle matroid of
`kTwoNatGraph`. -/
theorem kTwoNatMatroid_def : kTwoNatMatroid = kTwoNatGraph.cycleMatroid := rfl

/-- The ground set of `kTwoNatMatroid` is `Set.univ`. -/
@[simp, grind =]
theorem kTwoNatMatroid_ground : kTwoNatMatroid.E = Set.univ := by
  rw [kTwoNatMatroid_def, Graph.cycleMatroid_ground, edgeSet_kTwoNatGraph]

/-- A set `I : Set (Bool × ℕ)` is independent in `kTwoNatMatroid` if and only if
`{n : ℕ | (false, n) ∈ I ∧ (true, n) ∈ I}` is a subsingleton. -/
@[simp, grind =]
theorem kTwoNatMatroid_indep_iff {I : Set (Bool × ℕ)} :
    kTwoNatMatroid.Indep I ↔ {n : ℕ | (false, n) ∈ I ∧ (true, n) ∈ I}.Subsingleton := by
  rw [kTwoNatMatroid_def, Graph.cycleMatroid_indep_iff, edgeSet_kTwoNatGraph,
    and_iff_right (subset_univ I), isForest_kTwoNatGraph_restrict_iff]

/-- `kTwoNatMatroid` is finitary, inherited directly from
`Graph.instFinitaryCycleMatroid`. -/
scoped instance instFinitaryKTwoNatMatroid : kTwoNatMatroid.Finitary :=
  Graph.instFinitaryCycleMatroid kTwoNatGraph

end KTwoNatMatroid

/-! ### 3. Connectedness, Infinite Rank, and Strict Intended-Domain Separation -/

section KTwoNatSeparation

open Matroid

/-- For any two distinct right-hand vertices `m ≠ n`, the `4`-cycle edge set
`{(false, m), (true, m), (false, n), (true, n)}` is a circuit of `kTwoNatMatroid`. -/
theorem kTwoNatMatroid_isCircuit_of_ne {m n : ℕ} (hmn : m ≠ n) :
    kTwoNatMatroid.IsCircuit {(false, m), (true, m), (false, n), (true, n)} := by
  rw [kTwoNatMatroid_def, Graph.cycleMatroid_isCircuit_iff]
  exact ⟨Sum.inl false, mem_univ _, kTwoNatFourCycle m n,
    isCycle_kTwoNatFourCycle hmn, edges_kTwoNatFourCycle m n⟩

/-- `kTwoNatMatroid` has infinite rank, witnessed by the infinite star
`range (Prod.mk false)`. -/
theorem not_rankFinite_kTwoNatMatroid : ¬ kTwoNatMatroid.RankFinite := by
  intro hrf
  have hI : kTwoNatMatroid.Indep (range (Prod.mk false)) := by
    rw [kTwoNatMatroid_indep_iff]
    refine subsingleton_empty.anti fun n hn ↦ ?_
    obtain ⟨_, hfalse⟩ := hn.2
    cases hfalse
  exact infinite_range_of_injective (Prod.mk_right_injective false) hI.finite

/-- `kTwoNatMatroid` is `2`-connected (`Matroid.Connected`): any two edges lie in a common
`4`-circuit. -/
theorem kTwoNatMatroid_connected : kTwoNatMatroid.Connected := by
  refine connected_of_forall_circuitRel fun e _ f _ ↦ ?_
  rcases e with ⟨b₁, m⟩
  rcases f with ⟨b₂, n⟩
  by_cases hmn : m = n
  · subst hmn
    have hC := kTwoNatMatroid_isCircuit_of_ne (Nat.ne_add_one m)
    have heC : (b₁, m) ∈ ({(false, m), (true, m), (false, m + 1), (true, m + 1)} :
        Set (Bool × ℕ)) := by cases b₁ <;> simp
    have hfC : (b₂, m) ∈ ({(false, m), (true, m), (false, m + 1), (true, m + 1)} :
        Set (Bool × ℕ)) := by cases b₂ <;> simp
    exact hC.circuitRel heC hfC
  · have hC := kTwoNatMatroid_isCircuit_of_ne hmn
    have heC : (b₁, m) ∈ ({(false, m), (true, m), (false, n), (true, n)} : Set (Bool × ℕ)) := by
      cases b₁ <;> simp
    have hfC : (b₂, n) ∈ ({(false, m), (true, m), (false, n), (true, n)} : Set (Bool × ℕ)) := by
      cases b₂ <;> simp
    exact hC.circuitRel heC hfC

/-- Connectedness typeclass instance for `kTwoNatMatroid`. -/
scoped instance instConnectedKTwoNatMatroid : kTwoNatMatroid.Connected := kTwoNatMatroid_connected

/-- `kTwoNatMatroid` is not a direct sum of finite-rank matroids, since it is connected yet
of infinite rank. -/
theorem not_isDirectSumOfFiniteRank_kTwoNatMatroid :
    ¬ kTwoNatMatroid.IsDirectSumOfFiniteRank :=
  fun h ↦ not_rankFinite_kTwoNatMatroid (Connected.rankFinite_of_isDirectSumOfFiniteRank h)

/-- `kTwoNatMatroid` is not a direct sum of finite matroids. -/
theorem not_isDirectSumOfFinite_kTwoNatMatroid : ¬ kTwoNatMatroid.IsDirectSumOfFinite :=
  fun h ↦ not_isDirectSumOfFiniteRank_kTwoNatMatroid h.isDirectSumOfFiniteRank

private def boolProdNatToNat : Bool × ℕ ↪ ℕ where
  toFun p := 2 * p.2 + if p.1 then 1 else 0
  inj' := by
    rintro ⟨b₁, m⟩ ⟨b₂, n⟩ h
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · exact Prod.ext rfl (by omega)
    · omega
    · omega
    · exact Prod.ext rfl (by omega)

/-- On any infinite carrier `α`, there exists a finitary matroid that is not a direct sum of
finite-rank matroids. -/
theorem exists_not_isDirectSumOfFiniteRank (α : Type*) [Infinite α] :
    ∃ M : Matroid α, M.Finitary ∧ ¬ M.IsDirectSumOfFiniteRank := by
  let f : Bool × ℕ ↪ α := boolProdNatToNat.trans (Infinite.natEmbedding α)
  refine ⟨kTwoNatMatroid.mapEmbedding f, inferInstance, ?_⟩
  rw [mapEmbedding_isDirectSumOfFiniteRank_iff]
  exact not_isDirectSumOfFiniteRank_kTwoNatMatroid

private def kTwoTwistEquiv : Bool × ℕ ≃ Bool × ℕ where
  toFun
    | (false, n) => (false, n)
    | (true, 0) => (true, 1)
    | (true, 1) => (true, 0)
    | (true, n + 2) => (true, n + 2)
  invFun
    | (false, n) => (false, n)
    | (true, 0) => (true, 1)
    | (true, 1) => (true, 0)
    | (true, n + 2) => (true, n + 2)
  left_inv := by rintro ⟨(_ | _), (_ | _ | n)⟩ <;> rfl
  right_inv := by rintro ⟨(_ | _), (_ | _ | n)⟩ <;> rfl

/-- **Strict intended-domain separation**: there exist two distinct finitary matroids
`M, N : Matroid (Bool × ℕ)` on the common countable ground set `Set.univ` such that neither `M` nor
`N` is a direct sum of finite-rank matroids (so the Aharoni–Ziv direct-sum intersection theorem
applies in neither direction), while `M.HasIntersectionProperty N` holds by countable finitary
matroid intersection. -/
theorem exists_countable_finitary_hasIntersectionProperty_not_isDirectSumOfFiniteRank :
    ∃ M N : Matroid (Bool × ℕ),
      M.E = Set.univ ∧ N.E = Set.univ ∧ M.Finitary ∧ N.Finitary ∧ M ≠ N ∧
        ¬ M.IsDirectSumOfFiniteRank ∧ ¬ N.IsDirectSumOfFiniteRank ∧
        M.HasIntersectionProperty N := by
  let M : Matroid (Bool × ℕ) := kTwoNatMatroid
  let N : Matroid (Bool × ℕ) := kTwoNatMatroid.mapEquiv kTwoTwistEquiv
  have hME : M.E = Set.univ := kTwoNatMatroid_ground
  have hNE : N.E = Set.univ := by simp [N]
  have hne : M ≠ N := by
    intro hMN
    let I : Set (Bool × ℕ) := {(false, 0), (true, 1), (false, 2), (true, 2)}
    have hIM : M.Indep I := by
      rw [kTwoNatMatroid_indep_iff]
      refine subsingleton_singleton (a := 2) |>.anti fun k hk ↦ mem_singleton_iff.mpr ?_
      change (false, k) ∈ I ∧ (true, k) ∈ I at hk
      simp only [I, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, or_false, false_or] at hk
      omega
    have hIN : N.Indep I := hMN ▸ hIM
    rw [show N = kTwoNatMatroid.mapEquiv kTwoTwistEquiv from rfl, mapEquiv_indep_iff,
      kTwoNatMatroid_indep_iff] at hIN
    have h0 : 0 ∈ {n : ℕ | (false, n) ∈ kTwoTwistEquiv.symm '' I ∧
        (true, n) ∈ kTwoTwistEquiv.symm '' I} :=
      ⟨⟨(false, 0), by simp [I], rfl⟩, ⟨(true, 1), by simp [I], rfl⟩⟩
    have h2 : 2 ∈ {n : ℕ | (false, n) ∈ kTwoTwistEquiv.symm '' I ∧
        (true, n) ∈ kTwoTwistEquiv.symm '' I} :=
      ⟨⟨(false, 2), by simp [I], rfl⟩, ⟨(true, 2), by simp [I], rfl⟩⟩
    exact absurd (hIN h0 h2) (by decide)
  have hnotN : ¬ N.IsDirectSumOfFiniteRank := by
    rw [show N = kTwoNatMatroid.mapEquiv kTwoTwistEquiv from rfl,
      mapEquiv_isDirectSumOfFiniteRank_iff]
    exact not_isDirectSumOfFiniteRank_kTwoNatMatroid
  exact ⟨M, N, hME, hNE, inferInstance, inferInstance, hne,
    not_isDirectSumOfFiniteRank_kTwoNatMatroid, hnotN,
    HasIntersectionProperty.of_countable_finitary (hME.trans hNE.symm) (to_countable M.E)⟩

end KTwoNatSeparation

end Papers.arxiv_1912_13253
