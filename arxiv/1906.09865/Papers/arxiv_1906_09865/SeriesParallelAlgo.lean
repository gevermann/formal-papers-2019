module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_1906_09865.MintbHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Section 4: Series-Parallel Graphs, Algorithms 1–2, and Concrete Counterexamples

This module formalizes Definition 6 (series-parallel graphs and parse trees, `main.tex:535-548`),
Algorithm 1 (`ParallelLink`, `main.tex:554-573`), and Algorithm 2 (`PlaceTolls`, `main.tex:581-622`)
from Section 4 of Nickerl (2019), and proves three unconditional counterexamples demonstrating that
Algorithms 1–2 and the unrestricted claim of Theorem 2 (`main.tex:630-632`) fail on simple
two-terminal series-parallel networks:

1. `parallelLink_suboptimal_counterexample`: Algorithm 1 maximizes `l_e` over all edges including
   unused edges (`main.tex:558-559`), forcing `η_min = 1` on a 3-vertex two-terminal
   series-parallel game whose state is already a pure Nash equilibrium with `0` tollbooths.
2. `placeTolls_not_pureNash_counterexample`: Even on a symmetric 5-vertex simple two-terminal
   series-parallel game in which every edge is used under `S` and all latencies are constant,
   Algorithm 2 (`main.tex:584, 587-622`) outputs `η_min = 2` and a 2-toll vector that is NOT a pure
   Nash equilibrium, whereas the exact minimum number of tollbooths implementing `S` is `3`
   (witnessed by `sp5Game_optimal_tolls_eq_three`).
3. `multiTerminal_seriesParallel_unimplementable`: On the simple two-terminal series-parallel graph
   `K_3 = cycleGraph 3` with two players having distinct terminal pairs, there exists a state `S`
   that cannot be implemented by ANY nonnegative toll vector.

## Main definitions

* `Papers.arxiv_1906_09865.seriesCompose`, `Papers.arxiv_1906_09865.parallelCompose`
* `Papers.arxiv_1906_09865.IsTwoTerminalSeriesParallel` (Definition 6)
* `Papers.arxiv_1906_09865.IsSeriesParallel`
* `Papers.arxiv_1906_09865.SeriesParallelParseTree`
* `Papers.arxiv_1906_09865.parallelLink` (Algorithm 1)
* `Papers.arxiv_1906_09865.computeDPTable`, `Papers.arxiv_1906_09865.placeTolls` (Algorithm 2)

## Main results

* `Papers.arxiv_1906_09865.parallelLink_suboptimal_counterexample`
* `Papers.arxiv_1906_09865.placeTolls_not_pureNash_counterexample`
* `Papers.arxiv_1906_09865.sp5Game_optimal_tolls_eq_three`
* `Papers.arxiv_1906_09865.multiTerminal_seriesParallel_unimplementable`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.GameTheory

universe u

private local instance instDecidableRelEncodedAdj (g : EncodedNetworkGame) :
    DecidableRel g.toSimpleGraph.Adj :=
  fun _ _ => decidable_of_iff' _ EncodedNetworkGame.toSimpleGraph_adj

private local instance instDecidableRelGameAdj (g : EncodedNetworkGame) (hwf : g.WellFormed) :
    DecidableRel (g.toGame hwf).graph.Adj :=
  instDecidableRelEncodedAdj g

/-! ### Definition 6: Series-Parallel Graphs and Parse Trees (`main.tex:535-548`) -/

/-- Series composition of two-terminal graphs `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`
(Definition 6(ii), `main.tex:539, 543`): identifies the sink `t₁` of `G₁` with the source `s₂`
of `G₂`, yielding a `SimpleGraph` on `V₁ ⊕ {y : V₂ // y ≠ s₂}`. -/
@[expose] def seriesCompose {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) : SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ s₂}) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
    | Sum.inl x, Sum.inr y => x = t₁ ∧ G₂.Adj s₂ y.1
    | Sum.inr y, Sum.inl x => x = t₁ ∧ G₂.Adj s₂ y.1
  symm := ⟨by
    intro a b h
    rcases a with x | y <;> rcases b with z | w
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | y
    · exact G₁.loopless.irrefl x h
    · exact G₂.loopless.irrefl y.1 h⟩

theorem seriesCompose_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (x y : V₁) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.Adj x y := Iff.rfl

theorem seriesCompose_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (y w : {y : V₂ // y ≠ s₂}) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr y) (Sum.inr w) ↔ G₂.Adj y.1 w.1 := Iff.rfl

theorem seriesCompose_adj_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (x : V₁) (y : {y : V₂ // y ≠ s₂}) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inl x) (Sum.inr y) ↔
      x = t₁ ∧ G₂.Adj s₂ y.1 := Iff.rfl

theorem seriesCompose_adj_inr_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ : V₂) (y : {y : V₂ // y ≠ s₂}) (x : V₁) :
    (seriesCompose G₁ t₁ G₂ s₂).Adj (Sum.inr y) (Sum.inl x) ↔
      x = t₁ ∧ G₂.Adj s₂ y.1 := Iff.rfl

/-- Parallel composition of two-terminal graphs `(G₁, s₁, t₁)` and `(G₂, s₂, t₂)`
(Definition 6(iii), `main.tex:540, 545`): identifies `s₁` with `s₂` and `t₁` with `t₂`, collapsing
any duplicate terminal edge into a single simple-graph edge. -/
@[expose] def parallelCompose {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) : SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) where
  Adj a b :=
    match a, b with
    | Sum.inl x, Sum.inl y =>
        G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂)
    | Sum.inr y, Sum.inr w => G₂.Adj y.1 w.1
    | Sum.inl x, Sum.inr y => (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1)
    | Sum.inr y, Sum.inl x => (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂)
  symm := ⟨by
    intro a b h
    rcases a with x | y <;> rcases b with z | w
    · rcases h with h | ⟨hne, hpair, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hne.symm, hpair.symm.imp And.symm And.symm, h2⟩
    · exact h.imp (And.imp_right SimpleGraph.Adj.symm) (And.imp_right SimpleGraph.Adj.symm)
    · exact h.imp (And.imp_right SimpleGraph.Adj.symm) (And.imp_right SimpleGraph.Adj.symm)
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    rcases a with x | y
    · rcases h with h | ⟨hne, _⟩
      · exact G₁.loopless.irrefl x h
      · exact hne rfl
    · exact G₂.loopless.irrefl y.1 h⟩

theorem parallelCompose_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (x y : V₁) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl x) (Sum.inl y) ↔
      G₁.Adj x y ∨ (x ≠ y ∧ ((x = s₁ ∧ y = t₁) ∨ (x = t₁ ∧ y = s₁)) ∧ G₂.Adj s₂ t₂) := Iff.rfl

theorem parallelCompose_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (y w : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr y) (Sum.inr w) ↔ G₂.Adj y.1 w.1 := Iff.rfl

theorem parallelCompose_adj_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (x : V₁) (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inl x) (Sum.inr y) ↔
      (x = s₁ ∧ G₂.Adj s₂ y.1) ∨ (x = t₁ ∧ G₂.Adj t₂ y.1) := Iff.rfl

theorem parallelCompose_adj_inr_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (s₁ t₁ : V₁)
    (G₂ : SimpleGraph V₂) (s₂ t₂ : V₂) (y : {y : V₂ // y ≠ s₂ ∧ y ≠ t₂}) (x : V₁) :
    (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂).Adj (Sum.inr y) (Sum.inl x) ↔
      (x = s₁ ∧ G₂.Adj y.1 s₂) ∨ (x = t₁ ∧ G₂.Adj y.1 t₂) := Iff.rfl

/-- Two-terminal series-parallel graph (Definition 6, `main.tex:535-546`): generated from a single
edge (`K₂`) by graph isomorphisms, series compositions (`seriesCompose`), and parallel compositions
(`parallelCompose`). -/
inductive IsTwoTerminalSeriesParallel : ∀ {V : Type u}, SimpleGraph V → V → V → Prop where
  | edge {V : Type u} {G : SimpleGraph V} {s t : V} (hst : s ≠ t)
      (e : G ≃g SimpleGraph.completeGraph (Fin 2)) :
      IsTwoTerminalSeriesParallel G s t
  | iso {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂} (e : G₁ ≃g G₂) (hs : e s₁ = s₂) (ht : e t₁ = t₂) :
      IsTwoTerminalSeriesParallel G₁ s₁ t₁ → IsTwoTerminalSeriesParallel G₂ s₂ t₂
  | series {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂)
      (hne₂ : s₂ ≠ t₂) :
      IsTwoTerminalSeriesParallel (seriesCompose G₁ t₁ G₂ s₂) (Sum.inl s₁)
        (Sum.inr ⟨t₂, hne₂.symm⟩)
  | parallel {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      {s₁ t₁ : V₁} {s₂ t₂ : V₂}
      (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁)
      (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂) :
      IsTwoTerminalSeriesParallel (parallelCompose G₁ s₁ t₁ G₂ s₂ t₂) (Sum.inl s₁) (Sum.inl t₁)

theorem IsTwoTerminalSeriesParallel.ne {V : Type u} {G : SimpleGraph V} {s t : V}
    (h : IsTwoTerminalSeriesParallel G s t) : s ≠ t := by
  induction h with
  | edge hst _ => exact hst
  | iso e hs ht _ ih => exact fun hst => ih (e.injective (hs.trans (hst.trans ht.symm)))
  | series _ _ _ _ _ => exact Sum.inl_ne_inr
  | parallel _ _ ih₁ _ => exact fun h => ih₁ (Sum.inl.inj h)

theorem IsTwoTerminalSeriesParallel.series' {V₁ V₂ : Type u}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {s₁ t₁ : V₁} {s₂ t₂ : V₂}
    (h₁ : IsTwoTerminalSeriesParallel G₁ s₁ t₁) (h₂ : IsTwoTerminalSeriesParallel G₂ s₂ t₂) :
    IsTwoTerminalSeriesParallel (seriesCompose G₁ t₁ G₂ s₂) (Sum.inl s₁)
      (Sum.inr ⟨t₂, h₂.ne.symm⟩) :=
  IsTwoTerminalSeriesParallel.series h₁ h₂ h₂.ne

/-- A graph is series-parallel if it is two-terminal series-parallel for some pair of terminals. -/
def IsSeriesParallel {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ s t : V, IsTwoTerminalSeriesParallel G s t

theorem isTwoTerminalSeriesParallel_completeGraph_fin_two {s t : Fin 2} (hst : s ≠ t) :
    IsTwoTerminalSeriesParallel (SimpleGraph.completeGraph (Fin 2)) s t :=
  IsTwoTerminalSeriesParallel.edge hst SimpleGraph.Iso.refl

theorem isTwoTerminalSeriesParallel_pathGraph_three :
    IsTwoTerminalSeriesParallel (SimpleGraph.pathGraph 3) ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  have hK2 : IsTwoTerminalSeriesParallel (SimpleGraph.completeGraph (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    isTwoTerminalSeriesParallel_completeGraph_fin_two (by decide)
  let S := seriesCompose (SimpleGraph.completeGraph (Fin 2)) ⟨1, by decide⟩
    (SimpleGraph.completeGraph (Fin 2)) ⟨0, by decide⟩
  have hS : IsTwoTerminalSeriesParallel S (Sum.inl ⟨0, by decide⟩)
      (Sum.inr ⟨⟨1, by decide⟩, by decide⟩) :=
    hK2.series' hK2
  let e : S ≃g SimpleGraph.pathGraph 3 :=
    { toFun := fun
        | Sum.inl ⟨0, _⟩ => ⟨0, by decide⟩
        | Sum.inl ⟨1, _⟩ => ⟨1, by decide⟩
        | Sum.inr ⟨⟨1, _⟩, _⟩ => ⟨2, by decide⟩
        | Sum.inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
      invFun := fun
        | ⟨0, _⟩ => Sum.inl ⟨0, by decide⟩
        | ⟨1, _⟩ => Sum.inl ⟨1, by decide⟩
        | ⟨2, _⟩ => Sum.inr ⟨⟨1, by decide⟩, by decide⟩
      left_inv := fun x => by
        rcases x with ⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0⟩
        · interval_cases a <;> rfl
        · interval_cases a
          · exact absurd rfl ha0
          · rfl
      right_inv := fun x => by rcases x with ⟨a, ha⟩; interval_cases a <;> rfl
      map_rel_iff' := by
        intro x y
        rcases x with ⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0⟩ <;>
        rcases y with ⟨b, hb⟩ | ⟨⟨b, hb⟩, hb0⟩
        · interval_cases a <;> interval_cases b <;>
            simp [S, seriesCompose_adj_inl_inl, SimpleGraph.pathGraph_adj]
        · interval_cases a <;> interval_cases b <;>
            first | exact absurd rfl hb0 |
              simp [S, seriesCompose_adj_inl_inr, SimpleGraph.pathGraph_adj]
        · interval_cases a <;> interval_cases b <;>
            first | exact absurd rfl ha0 |
              simp [S, seriesCompose_adj_inr_inl, SimpleGraph.pathGraph_adj]
        · interval_cases a <;> interval_cases b <;>
            first | exact absurd rfl ha0 | exact absurd rfl hb0 |
              simp [S] }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hS

theorem isTwoTerminalSeriesParallel_completeGraph_fin_three :
    IsTwoTerminalSeriesParallel (SimpleGraph.completeGraph (Fin 3))
      ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hK2 : IsTwoTerminalSeriesParallel (SimpleGraph.completeGraph (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    isTwoTerminalSeriesParallel_completeGraph_fin_two (by decide)
  have hP3 := isTwoTerminalSeriesParallel_pathGraph_three
  let B := parallelCompose (SimpleGraph.completeGraph (Fin 2)) ⟨0, by decide⟩ ⟨1, by decide⟩
    (SimpleGraph.pathGraph 3) ⟨0, by decide⟩ ⟨2, by decide⟩
  have hB : IsTwoTerminalSeriesParallel B (Sum.inl ⟨0, by decide⟩) (Sum.inl ⟨1, by decide⟩) :=
    IsTwoTerminalSeriesParallel.parallel hK2 hP3
  let eB : B ≃g SimpleGraph.completeGraph (Fin 3) :=
    { toFun := fun
        | Sum.inl ⟨0, _⟩ => ⟨0, by decide⟩
        | Sum.inl ⟨1, _⟩ => ⟨1, by decide⟩
        | Sum.inr _ => ⟨2, by decide⟩
      invFun := fun
        | ⟨0, _⟩ => Sum.inl ⟨0, by decide⟩
        | ⟨1, _⟩ => Sum.inl ⟨1, by decide⟩
        | ⟨2, _⟩ => Sum.inr ⟨⟨1, by decide⟩, by decide, by decide⟩
      left_inv := fun x => by
        rcases x with ⟨a, ha⟩ | ⟨⟨b, hb⟩, hb0, hb2⟩
        · interval_cases a <;> rfl
        · interval_cases b
          · exact absurd rfl hb0
          · rfl
          · exact absurd rfl hb2
      right_inv := fun x => by rcases x with ⟨a, ha⟩; interval_cases a <;> rfl
      map_rel_iff' := by
        intro x y
        rcases x with ⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0, ha2⟩ <;>
        rcases y with ⟨b, hb⟩ | ⟨⟨b, hb⟩, hb0, hb2⟩
        · interval_cases a <;> interval_cases b <;>
            simp [B, parallelCompose_adj_inl_inl]
        · interval_cases a <;> interval_cases b <;>
            first | exact absurd rfl hb0 | exact absurd rfl hb2 |
              simp [B, parallelCompose_adj_inl_inr, SimpleGraph.pathGraph_adj]
        · interval_cases a <;> interval_cases b <;>
            first | exact absurd rfl ha0 | exact absurd rfl ha2 |
              simp [B, parallelCompose_adj_inr_inl, SimpleGraph.pathGraph_adj]
        · interval_cases a <;> interval_cases b <;>
            first | exact absurd rfl ha0 | exact absurd rfl ha2 |
              exact absurd rfl hb0 | exact absurd rfl hb2 |
              simp [B] }
  exact IsTwoTerminalSeriesParallel.iso eB rfl rfl hB

/-- A series-parallel parse tree (Definition 6, `main.tex:547-548`): leaves represent parallel-link
networks (lists of labeled links) and inner nodes represent series or parallel composition of their
two children. -/
inductive SeriesParallelParseTree (α : Type*) where
  | leaf (links : List α)
  | series (left right : SeriesParallelParseTree α)
  | parallel (left right : SeriesParallelParseTree α)
  deriving DecidableEq, Repr

/-! ### Algorithm 1 (`ParallelLink`) and Algorithm 2 (`PlaceTolls`) (`main.tex:550-622`) -/

/-- One tuple `(η, λ, idx_v, idx_w)` in a parse-tree node's DP list (`main.tex:550, 579-585`).
`lam = none` represents `∞` (all paths through the component are tolled). -/
@[ext] structure DPNodeEntry where
  /-- Tollbooth count `η` for this DP entry. -/
  eta : ℕ
  /-- Minimum cost `λ` (`none` represents `∞`) achievable on untolled paths. -/
  lam : Option ℚ
  /-- Backpointer index into the left child table (`idx_v`). -/
  idxLeft : ℕ
  /-- Backpointer index into the right child table (`idx_w`). -/
  idxRight : ℕ
  deriving DecidableEq, Repr

/-- The DP summary of a parse-tree node: the list `entries` of `(η, λ, idx_v, idx_w)` tuples
ordered by `η`, together with `lam0` (`λ_0`, lowest cost enforceable on a newly entering player). -/
@[ext] structure DPNodeTable where
  /-- Ordered list of DP entries `(η, λ, idx_v, idx_w)`. -/
  entries : List DPNodeEntry
  /-- Lowest cost `λ_0` enforceable on a newly entering player. -/
  lam0 : ℚ
  deriving DecidableEq, Repr

/-- Comparison `c ≤ x` on `ℚ ∪ {∞}` (`none = ∞`). -/
@[expose] def optGe (x : Option ℚ) (c : ℚ) : Bool :=
  match x with
  | none => true
  | some q => decide (c ≤ q)

/-- Addition on `ℚ ∪ {∞}` (`none = ∞`). -/
@[expose] def optAdd (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Minimum on `ℚ ∪ {∞}` (`none = ∞`). -/
@[expose] def optMin (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (if x ≤ y then x else y)

/-- Strict comparison `a < b` on `ℚ ∪ {∞}` (`none = ∞`). -/
@[expose] def optLt (a b : Option ℚ) : Bool :=
  match a, b with
  | none, _ => false
  | some _, none => true
  | some x, some y => decide (x < y)

/-- A leaf link annotated with its identifier, current latency `l_e = c_e(n_e(S))`, and
marginal latency `l_e^+ = c_e(n_e(S) + 1)` (`main.tex:552`). -/
@[ext] structure LinkSpec (α : Type*) where
  /-- Identifier of this leaf link. -/
  id : α
  /-- Current latency `l_e = c_e(n_e(S))` on this link. -/
  curCost : ℚ
  /-- Marginal latency `l_e^+ = c_e(n_e(S) + 1)` on this link. -/
  nextCost : ℚ
  deriving DecidableEq, Repr

/-- Insert `x` into a sorted list of rationals. -/
@[expose] def insertRat (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertRat x ys

/-- Structural insertion sort on `List ℚ` (reducible in the kernel). -/
@[expose] def sortRat : List ℚ → List ℚ
  | [] => []
  | x :: xs => insertRat x (sortRat xs)

/-- Algorithm 1 (`ParallelLink`, `main.tex:554-573`): given the links of a leaf parallel-link
network, computes `l_max = max { l_e | e ∈ E }`, `η_min = |{ e ∈ E | l_e^+ < l_max }|`,
`η_max = |E|`, `λ_0 = max (max { l_e }) (min { l_e^+ })`, and the ordered list of `(η, λ)` pairs
for `η = η_min .. η_max`. -/
@[expose] def parallelLink {α : Type*} (links : List (LinkSpec α)) : DPNodeTable :=
  let lMax : ℚ := match links with
    | [] => 0
    | x :: xs => xs.foldl (fun acc y => if acc ≤ y.curCost then y.curCost else acc) x.curCost
  let minNext : ℚ := match links with
    | [] => 0
    | x :: xs => xs.foldl (fun acc y => if acc ≤ y.nextCost then acc else y.nextCost) x.nextCost
  let etaMin : ℕ := (links.filter fun x => decide (x.nextCost < lMax)).length
  let etaMax : ℕ := links.length
  let lam0 : ℚ := if lMax ≤ minNext then minNext else lMax
  let sortedNext : List ℚ := sortRat (links.map fun x => x.nextCost)
  let entries : List DPNodeEntry :=
    (List.range (etaMax - etaMin + 1)).map fun d =>
      let eta := etaMin + d
      let lam : Option ℚ := if eta = etaMax then none else some (sortedNext.getD eta 0)
      ⟨eta, lam, 0, 0⟩
  ⟨entries, lam0⟩

/-- Best pair `(idx_v, idx_w)` with `ev.eta + ew.eta = η` maximizing `combine ev.lam ew.lam`. -/
@[expose] def bestPairForEta (tv tw : DPNodeTable) (combine : Option ℚ → Option ℚ → Option ℚ)
    (eta : ℕ) : DPNodeEntry :=
  let cands : List (Option ℚ × ℕ × ℕ) :=
    tv.entries.zipIdx.flatMap fun (ev, iv) =>
      tw.entries.zipIdx.filterMap fun (ew, iw) =>
        if ev.eta + ew.eta = eta then some (combine ev.lam ew.lam, iv, iw) else none
  match cands with
  | [] => ⟨eta, some 0, 0, 0⟩
  | x :: xs =>
    let best := xs.foldl (fun acc y => if optLt acc.1 y.1 then y else acc) x
    ⟨eta, best.1, best.2.1, best.2.2⟩

/-- Series composition DP step (`main.tex:581`). -/
@[expose] def combineSeries (tv tw : DPNodeTable) : DPNodeTable :=
  let e1v := (tv.entries.headD ⟨0, none, 0, 0⟩).eta
  let emv := (tv.entries.getLastD ⟨0, none, 0, 0⟩).eta
  let e1w := (tw.entries.headD ⟨0, none, 0, 0⟩).eta
  let emw := (tw.entries.getLastD ⟨0, none, 0, 0⟩).eta
  let etaMin := e1v + e1w
  let etaMax := min (e1v + emw) (emv + e1w)
  let entries := (List.range (etaMax - etaMin + 1)).map fun d =>
    bestPairForEta tv tw optAdd (etaMin + d)
  ⟨entries, tv.lam0 + tw.lam0⟩

/-- Parallel composition DP step (`main.tex:584`) given the maximum untolled player cost `cMax`
across the two parallel subcomponents. -/
@[expose] def combineParallel (tv tw : DPNodeTable) (cMax : ℚ) : DPNodeTable :=
  let e1v := match tv.entries.find? (fun e => optGe e.lam cMax) with
    | some e => e.eta
    | none => (tv.entries.getLastD ⟨0, none, 0, 0⟩).eta
  let e1w := match tw.entries.find? (fun e => optGe e.lam cMax) with
    | some e => e.eta
    | none => (tw.entries.getLastD ⟨0, none, 0, 0⟩).eta
  let emv := (tv.entries.getLastD ⟨0, none, 0, 0⟩).eta
  let emw := (tw.entries.getLastD ⟨0, none, 0, 0⟩).eta
  let etaMin := e1v + e1w
  let etaMax := emv + emw
  let entries := (List.range (etaMax - etaMin + 1)).map fun d =>
    bestPairForEta tv tw optMin (etaMin + d)
  let minLam0 : ℚ := if tv.lam0 ≤ tw.lam0 then tv.lam0 else tw.lam0
  ⟨entries, if cMax ≤ minLam0 then minLam0 else cMax⟩

/-- A parse tree annotated at parallel nodes with the maximum untolled player cost `cMax`
(`main.tex:584`) and at leaves with `LinkSpec α` entries. -/
inductive AnnotatedSPTree (α : Type*) where
  | leaf (links : List (LinkSpec α))
  | series (left right : AnnotatedSPTree α)
  | parallel (cMax : ℚ) (left right : AnnotatedSPTree α)
  deriving DecidableEq, Repr

/-- Bottom-up DP computation on an `AnnotatedSPTree` (`main.tex:554-585`). -/
@[expose] def computeDPTable {α : Type*} : AnnotatedSPTree α → DPNodeTable
  | .leaf links => parallelLink links
  | .series l r => combineSeries (computeDPTable l) (computeDPTable r)
  | .parallel cMax l r => combineParallel (computeDPTable l) (computeDPTable r) cMax

/-- Algorithm 2 (`PlaceTolls`, `main.tex:587-622`): recursively assigns nonnegative tolls to leaf
links given target input cost `cIn`. At a series node (`main.tex:606-610`), splits `cIn` into
`cOutV + cOutW = cIn` respecting `tv.lam0` and `tw.lam0` (and child table thresholds when
`j > 0` or `k > 0`); at a parallel node (`main.tex:613-614`), passes `max cIn tv.lam0` and
`max cIn tw.lam0`. -/
@[expose] def placeTolls {α : Type*} : AnnotatedSPTree α → ℚ → List (α × ℚ)
  | .leaf links, cIn =>
    links.map fun x => (x.id, if x.nextCost < cIn then cIn - x.nextCost else 0)
  | .series l r, cIn =>
    let tv := computeDPTable l
    let tw := computeDPTable r
    let tr := combineSeries tv tw
    let entry := (tr.entries.find? fun e => optGe e.lam cIn).getD
      (tr.entries.getLastD ⟨0, none, 0, 0⟩)
    let j := entry.idxLeft
    let k := entry.idxRight
    let cOutV : ℚ :=
      if j = 0 ∧ k = 0 then tv.lam0
      else match tv.entries[j]? with
        | some ev => match ev.lam with
          | some q => if q ≤ cIn - tw.lam0 then q else cIn - tw.lam0
          | none => cIn - tw.lam0
        | none => tv.lam0
    let cOutW : ℚ := cIn - cOutV
    placeTolls l cOutV ++ placeTolls r cOutW
  | .parallel _cMax l r, cIn =>
    let tv := computeDPTable l
    let tw := computeDPTable r
    let cl := if cIn ≤ tv.lam0 then tv.lam0 else cIn
    let cr := if cIn ≤ tw.lam0 then tw.lam0 else cIn
    placeTolls l cl ++ placeTolls r cr

/-- Full execution of Algorithm 2 from the root with initial cost `c_in = λ_0^r`
(`main.tex:585-586`). -/
@[expose] def runPlaceTolls {α : Type*} (T : AnnotatedSPTree α) : List (α × ℚ) :=
  placeTolls T (computeDPTable T).lam0

/-! ### Counterexample 1: Unused-Edge Suboptimality in Algorithm 1 (`main.tex:558-559`) -/

/-- A 3-vertex simple two-terminal series-parallel game (`cycleGraph 3` with terminals `0, 1`):
player `0` uses edge `{0, 1}` (constant latency `1`), while the parallel path `0 - 2 - 1`
(constant latency `10`) is unused. -/
@[expose] def unusedEdgeGame : EncodedNetworkGame where
  numVertices := 3
  edges :=
    [ ⟨0, 1, EncodedLatency.const 1⟩,
      ⟨0, 2, EncodedLatency.const 10⟩,
      ⟨2, 1, EncodedLatency.const 0⟩ ]
  players := [(0, 1)]

/-- Source vertex `0` of `unusedEdgeGame`. -/
abbrev ueV0 : Fin unusedEdgeGame.numVertices := ⟨0, by decide⟩
/-- Sink vertex `1` of `unusedEdgeGame`. -/
abbrev ueV1 : Fin unusedEdgeGame.numVertices := ⟨1, by decide⟩
/-- Subdivision vertex `2` of `unusedEdgeGame`. -/
abbrev ueV2 : Fin unusedEdgeGame.numVertices := ⟨2, by decide⟩
/-- Unique player `0` of `unusedEdgeGame`. -/
abbrev ueP0 : Fin unusedEdgeGame.players.length := ⟨0, by decide⟩

private def unusedEdgeGame_iso_K3 :
    unusedEdgeGame.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 3) where
  toFun := fun x => ⟨x.1, x.2⟩
  invFun := fun x => ⟨x.1, x.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

/-- `unusedEdgeGame` is a simple two-terminal series-parallel graph with terminals `0` and `1`. -/
theorem unusedEdgeGame_isTwoTerminalSP :
    IsTwoTerminalSeriesParallel unusedEdgeGame.toSimpleGraph ueV0 ueV1 :=
  IsTwoTerminalSeriesParallel.iso unusedEdgeGame_iso_K3.symm rfl rfl
    isTwoTerminalSeriesParallel_completeGraph_fin_three

private theorem unusedEdgeGame_adj_01 : unusedEdgeGame.toSimpleGraph.Adj ueV0 ueV1 := by decide
private theorem unusedEdgeGame_adj_02 : unusedEdgeGame.toSimpleGraph.Adj ueV0 ueV2 := by decide

theorem unusedEdgeGame_wellFormed : unusedEdgeGame.WellFormed := by
  intro i
  have hi : i = ueP0 := by fin_cases i; rfl
  subst hi
  exact ⟨by decide, by decide, SimpleGraph.Adj.reachable unusedEdgeGame_adj_01⟩

/-- The state in `unusedEdgeGame` where the unique player takes `{0, 1}` (leaving `0 - 2 - 1`
unused). -/
noncomputable def unusedEdgeState : (unusedEdgeGame.toGame unusedEdgeGame_wellFormed).State :=
  fun i =>
    pathCast (G := unusedEdgeGame.toSimpleGraph)
      (by fin_cases i; rfl) (by fin_cases i; rfl) (edgePath unusedEdgeGame_adj_01)

/-- **Counterexample 1 (Algorithm 1 unused-edge defect, `main.tex:558-559`)**:
On the 3-vertex two-terminal series-parallel game `unusedEdgeGame`, the state `unusedEdgeState`
is already a pure Nash equilibrium with `0` tollbooths (`zero` toll vector), yet Algorithm 1
(`parallelLink`) computes `η_min = 1 > 0` because line 2 (`main.tex:558`) maximizes `l_e` over all
edges including the unused link of latency `10`. -/
theorem parallelLink_suboptimal_counterexample :
    let Γ := unusedEdgeGame.toGame unusedEdgeGame_wellFormed
    let leaf : List (LinkSpec ℕ) := [⟨0, 1, 1⟩, ⟨1, 10, 10⟩]
    IsTwoTerminalSeriesParallel unusedEdgeGame.toSimpleGraph ueV0 ueV1 ∧
    Γ.ImplementsState (TollVector.zero _) unusedEdgeState ∧
    Γ.tolledCount (TollVector.zero _) = 0 ∧
    ((parallelLink leaf).entries.headD ⟨0, none, 0, 0⟩).eta = 1 := by
  refine ⟨unusedEdgeGame_isTwoTerminalSP, ?_, ?_, by decide⟩
  · let Γ := unusedEdgeGame.toGame unusedEdgeGame_wellFormed
    rw [implementsState_iff]
    intro i p'
    have hi : i = ueP0 := by fin_cases i; rfl
    subst hi
    have hcur : (Γ.withTolls (TollVector.zero _)).playerCost ueP0 unusedEdgeState = 1 := by
      rw [AtomicNetworkCongestionGame.withTolls_playerCost]
      have hedge : Γ.pathEdges (unusedEdgeState ueP0) = {s(ueV0, ueV1)} := by
        dsimp only [unusedEdgeState]
        rw [toGame_pathEdges_pathCast]
        ext e
        simp only [edgePath_edges, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_singleton]
      rw [hedge, Finset.sum_singleton]
      have hlat : Γ.latency s(ueV0, ueV1) (Γ.congestion unusedEdgeState s(ueV0, ueV1)) = 1 := by
        change ((unusedEdgeGame.lookupLatency s(ueV0, ueV1)).eval _ : ℝ) = 1
        have hl : unusedEdgeGame.lookupLatency s(ueV0, ueV1) = EncodedLatency.const 1 := by
          rw [EncodedNetworkGame.lookupLatency_mk]; simp [unusedEdgeGame]
        rw [hl]; norm_num
      change Γ.latency _ (Γ.congestion _ _) + 0 = 1
      linarith
    rw [hcur]
    have hne : ueV0 ≠ ueV1 := by decide
    obtain ⟨b, hadj, _, hw⟩ := walk_ne_cases hne p'.1
    have hmem : s(ueV0, b) ∈ Γ.pathEdges (Function.update unusedEdgeState ueP0 p' ueP0) := by
      rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, hw]
      exact List.mem_cons_self
    have hle := latency_le_playerCost_of_mem (Γ.withTolls (TollVector.zero _))
      (Function.update unusedEdgeState ueP0 p') ueP0 hmem
    rcases b with ⟨bv, hbv⟩
    have hbv' : bv < 3 := hbv
    interval_cases bv
    · exact absurd hadj ((unusedEdgeGame.toGame unusedEdgeGame_wellFormed).graph.loopless.irrefl _)
    · have hl : unusedEdgeGame.lookupLatency s(ueV0, ueV1) = EncodedLatency.const 1 := by
        rw [EncodedNetworkGame.lookupLatency_mk]; simp [unusedEdgeGame]
      have hv : (Γ.withTolls (TollVector.zero _)).latency s(ueV0, ueV1)
          ((Γ.withTolls (TollVector.zero _)).congestion
            (Function.update unusedEdgeState ueP0 p') s(ueV0, ueV1)) = 1 := by
        change ((unusedEdgeGame.lookupLatency s(ueV0, ueV1)).eval _ : ℝ) + 0 = 1
        rw [hl]; norm_num
      linarith
    · have hl : unusedEdgeGame.lookupLatency s(ueV0, ueV2) = EncodedLatency.const 10 := by
        rw [EncodedNetworkGame.lookupLatency_mk]; simp [unusedEdgeGame]
      have hv : (Γ.withTolls (TollVector.zero _)).latency s(ueV0, ueV2)
          ((Γ.withTolls (TollVector.zero _)).congestion
            (Function.update unusedEdgeState ueP0 p') s(ueV0, ueV2)) = 10 := by
        change ((unusedEdgeGame.lookupLatency s(ueV0, ueV2)).eval _ : ℝ) + 0 = 10
        rw [hl]; norm_num
      linarith
  · rw [AtomicNetworkCongestionGame.tolledCount_eq_card]
    have hempty : (unusedEdgeGame.toGame unusedEdgeGame_wellFormed).tolledEdges
        (TollVector.zero _) = ∅ := by
      ext e; simp [AtomicNetworkCongestionGame.mem_tolledEdges_iff, TollVector.zero_toll]
    rw [hempty, Finset.card_empty]

/-! ### Counterexample 2: Algorithm 2 Parallel-Composition Defect (`main.tex:584, 587-622`) -/

/-- A 5-vertex, 7-edge, 3-player symmetric simple two-terminal series-parallel network congestion
game `((A_1 ∥ A_2) series (B_1 ∥ B_2)) ∥ W` with terminals `0 = s`, `2 = t`, middle node `1 = m`,
and subdivision vertices `3 = mid(A_2)`, `4 = mid(B_2)`:
- `A_1 = {0, 1}` (const `0`), `A_2 = 0 - 3 - 1` (const `10` + `0`)
- `B_1 = {1, 2}` (const `10`), `B_2 = 1 - 4 - 2` (const `0` + `0`)
- `W = {0, 2}` (const `15`)
All 3 players travel from `0` to `2`. -/
@[expose] def sp5Game : EncodedNetworkGame where
  numVertices := 5
  edges :=
    [ ⟨0, 1, EncodedLatency.const 0⟩,
      ⟨0, 3, EncodedLatency.const 10⟩,
      ⟨3, 1, EncodedLatency.const 0⟩,
      ⟨1, 2, EncodedLatency.const 10⟩,
      ⟨1, 4, EncodedLatency.const 0⟩,
      ⟨4, 2, EncodedLatency.const 0⟩,
      ⟨0, 2, EncodedLatency.const 15⟩ ]
  players := [(0, 2), (0, 2), (0, 2)]

/-- Source vertex `0` of `sp5Game`. -/
abbrev sp5V0 : Fin sp5Game.numVertices := ⟨0, by decide⟩
/-- Middle cut vertex `1` of `sp5Game`. -/
abbrev sp5V1 : Fin sp5Game.numVertices := ⟨1, by decide⟩
/-- Sink vertex `2` of `sp5Game`. -/
abbrev sp5V2 : Fin sp5Game.numVertices := ⟨2, by decide⟩
/-- Subdivision vertex `3` (`mid(A_2)`) of `sp5Game`. -/
abbrev sp5V3 : Fin sp5Game.numVertices := ⟨3, by decide⟩
/-- Subdivision vertex `4` (`mid(B_2)`) of `sp5Game`. -/
abbrev sp5V4 : Fin sp5Game.numVertices := ⟨4, by decide⟩
/-- Player `0` of `sp5Game`. -/
abbrev sp5P0 : Fin sp5Game.players.length := ⟨0, by decide⟩
/-- Player `1` of `sp5Game`. -/
abbrev sp5P1 : Fin sp5Game.players.length := ⟨1, by decide⟩
/-- Player `2` of `sp5Game`. -/
abbrev sp5P2 : Fin sp5Game.players.length := ⟨2, by decide⟩

/-- `sp5Game.toSimpleGraph` is two-terminal series-parallel between `0` and `2`, built via
`((K_2 ∥ P_3) series (K_2 ∥ P_3)) ∥ K_2`. -/
theorem sp5Game_isTwoTerminalSP :
    IsTwoTerminalSeriesParallel sp5Game.toSimpleGraph sp5V0 sp5V2 := by
  have hK2 : IsTwoTerminalSeriesParallel (SimpleGraph.completeGraph (Fin 2))
      ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    isTwoTerminalSeriesParallel_completeGraph_fin_two (by decide)
  have hK3 := isTwoTerminalSeriesParallel_completeGraph_fin_three
  -- Series composition `S = K_3 series K_3` (5 vertices) and parallel `P = S ∥ K_2` (5 vertices)
  let S := seriesCompose (SimpleGraph.completeGraph (Fin 3)) ⟨1, by decide⟩
    (SimpleGraph.completeGraph (Fin 3)) ⟨0, by decide⟩
  have hS : IsTwoTerminalSeriesParallel S (Sum.inl ⟨0, by decide⟩)
      (Sum.inr ⟨⟨1, by decide⟩, by decide⟩) :=
    hK3.series' hK3
  let P := parallelCompose S (Sum.inl ⟨0, by decide⟩)
    (Sum.inr ⟨⟨1, by decide⟩, by decide⟩) (SimpleGraph.completeGraph (Fin 2))
    ⟨0, by decide⟩ ⟨1, by decide⟩
  have hP : IsTwoTerminalSeriesParallel P (Sum.inl (Sum.inl ⟨0, by decide⟩))
      (Sum.inl (Sum.inr ⟨⟨1, by decide⟩, by decide⟩)) :=
    IsTwoTerminalSeriesParallel.parallel hS hK2
  -- Isomorphism `P ≃g sp5Game.toSimpleGraph`
  let toF : ((Fin 3 ⊕ {y : Fin 3 // y ≠ ⟨0, by decide⟩}) ⊕
      {y : Fin 2 // y ≠ ⟨0, by decide⟩ ∧ y ≠ ⟨1, by decide⟩}) → Fin sp5Game.numVertices := fun
    | Sum.inl (Sum.inl a) =>
        if a.1 = 0 then sp5V0 else if a.1 = 1 then sp5V1 else sp5V3
    | Sum.inl (Sum.inr a) =>
        if a.1.1 = 1 then sp5V2 else sp5V4
    | Sum.inr ⟨⟨0, _⟩, h, _⟩ => absurd rfl h
    | Sum.inr ⟨⟨1, _⟩, _, h⟩ => absurd rfl h
  let eP : P ≃g sp5Game.toSimpleGraph :=
    { toFun := toF
      invFun := fun
        | ⟨0, _⟩ => Sum.inl (Sum.inl ⟨0, by decide⟩)
        | ⟨1, _⟩ => Sum.inl (Sum.inl ⟨1, by decide⟩)
        | ⟨2, _⟩ => Sum.inl (Sum.inr ⟨⟨1, by decide⟩, by decide⟩)
        | ⟨3, _⟩ => Sum.inl (Sum.inl ⟨2, by decide⟩)
        | ⟨4, _⟩ => Sum.inl (Sum.inr ⟨⟨2, by decide⟩, by decide⟩)
      left_inv := fun x => by
        rcases x with (⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0⟩) | ⟨⟨a, ha⟩, ha0, ha1⟩
        · interval_cases a <;> rfl
        · interval_cases a
          · exact absurd rfl ha0
          · rfl
          · rfl
        · interval_cases a
          · exact absurd rfl ha0
          · exact absurd rfl ha1
      right_inv := fun x => by
        rcases x with ⟨a, ha⟩; have ha' : a < 5 := ha; interval_cases a <;> rfl
      map_rel_iff' := by
        intro x y
        change sp5Game.toSimpleGraph.Adj (toF x) (toF y) ↔ P.Adj x y
        rcases x with (x1 | ⟨x2, hx2⟩) | ⟨x3, hx30, hx31⟩ <;>
        rcases y with (y1 | ⟨y2, hy2⟩) | ⟨y3, hy30, hy31⟩
        · fin_cases x1 <;> fin_cases y1 <;>
            (dsimp only [P, S, toF]
             rw [parallelCompose_adj_inl_inl, seriesCompose_adj_inl_inl]
             decide)
        · fin_cases x1 <;> fin_cases y2 <;> dsimp only at * <;>
            first | exact absurd rfl hy2 |
              (dsimp only [P, S, toF]
               rw [parallelCompose_adj_inl_inl, seriesCompose_adj_inl_inr]
               simp only [ne_eq, SimpleGraph.top_adj, Sum.inl.injEq, Sum.inr.injEq,
                 Subtype.mk.injEq, Fin.mk.injEq, reduceCtorEq]
               norm_num
               decide)
        · fin_cases y3
          · exact absurd rfl hy30
          · exact absurd rfl hy31
        · fin_cases x2 <;> fin_cases y1 <;> dsimp only at * <;>
            first | exact absurd rfl hx2 |
              (dsimp only [P, S, toF]
               rw [parallelCompose_adj_inl_inl, seriesCompose_adj_inr_inl]
               simp only [ne_eq, SimpleGraph.top_adj, Sum.inl.injEq, Sum.inr.injEq,
                 Subtype.mk.injEq, Fin.mk.injEq, reduceCtorEq]
               norm_num
               decide)
        · fin_cases x2 <;> fin_cases y2 <;> dsimp only at * <;>
            first | exact absurd rfl hx2 | exact absurd rfl hy2 |
              (dsimp only [P, S, toF]
               rw [parallelCompose_adj_inl_inl, seriesCompose_adj_inr_inr]
               simp only [ne_eq, SimpleGraph.top_adj, Sum.inr.injEq,
                 Subtype.mk.injEq, Fin.mk.injEq, reduceCtorEq]
               first | (norm_num; done) | (norm_num; decide))
        · fin_cases y3
          · exact absurd rfl hy30
          · exact absurd rfl hy31
        · fin_cases x3
          · exact absurd rfl hx30
          · exact absurd rfl hx31
        · fin_cases x3
          · exact absurd rfl hx30
          · exact absurd rfl hx31
        · fin_cases x3
          · exact absurd rfl hx30
          · exact absurd rfl hx31 }
  exact IsTwoTerminalSeriesParallel.iso eP rfl rfl hP

private theorem sp5_adj_01 : sp5Game.toSimpleGraph.Adj sp5V0 sp5V1 := by decide
private theorem sp5_adj_03 : sp5Game.toSimpleGraph.Adj sp5V0 sp5V3 := by decide
private theorem sp5_adj_31 : sp5Game.toSimpleGraph.Adj sp5V3 sp5V1 := by decide
private theorem sp5_adj_12 : sp5Game.toSimpleGraph.Adj sp5V1 sp5V2 := by decide
private theorem sp5_adj_14 : sp5Game.toSimpleGraph.Adj sp5V1 sp5V4 := by decide
private theorem sp5_adj_42 : sp5Game.toSimpleGraph.Adj sp5V4 sp5V2 := by decide
private theorem sp5_adj_02 : sp5Game.toSimpleGraph.Adj sp5V0 sp5V2 := by decide

theorem sp5Game_wellFormed : sp5Game.WellFormed := by
  intro i
  rcases i with ⟨k, hk⟩
  have hk' : k < 3 := hk
  interval_cases k <;>
    exact ⟨by simp [sp5Game], by simp [sp5Game], SimpleGraph.Adj.reachable sp5_adj_02⟩

/-- Path `0 - 1 - 2` (`A_1, B_1`, untolled cost `10`). -/
private def sp5Path_A1B1 : sp5Game.toSimpleGraph.Path sp5V0 sp5V2 :=
  twoEdgePath sp5_adj_01 sp5_adj_12 (by decide)

/-- Path `0 - 3 - 1 - 4 - 2` (`A_2, B_2`, untolled cost `10`). -/
private def sp5Path_A2B2 : sp5Game.toSimpleGraph.Path sp5V0 sp5V2 :=
  ⟨SimpleGraph.Walk.cons sp5_adj_03
    (SimpleGraph.Walk.cons sp5_adj_31
      (SimpleGraph.Walk.cons sp5_adj_14
        (SimpleGraph.Walk.cons sp5_adj_42 .nil))),
    by
      refine SimpleGraph.Walk.IsPath.cons ?_ (by decide)
      refine SimpleGraph.Walk.IsPath.cons ?_ (by decide)
      refine SimpleGraph.Walk.IsPath.cons ?_ (by decide)
      exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by decide)⟩

/-- Path `0 - 1 - 4 - 2` (`A_1, B_2`, untolled cost `0`). -/
private def sp5Path_A1B2 : sp5Game.toSimpleGraph.Path sp5V0 sp5V2 :=
  threeEdgePath sp5_adj_01 sp5_adj_14 sp5_adj_42 (by decide) (by decide) (by decide)

/-- Path `0 - 2` (`W`, untolled cost `15`). -/
private def sp5Path_W : sp5Game.toSimpleGraph.Path sp5V0 sp5V2 :=
  edgePath sp5_adj_02

private theorem sp5_source (i : Fin sp5Game.players.length) :
    (sp5Game.toGame sp5Game_wellFormed).source i = sp5V0 := by
  rcases i with ⟨k, hk⟩; have hk' : k < 3 := hk; interval_cases k <;> rfl

private theorem sp5_sink (i : Fin sp5Game.players.length) :
    (sp5Game.toGame sp5Game_wellFormed).sink i = sp5V2 := by
  rcases i with ⟨k, hk⟩; have hk' : k < 3 := hk; interval_cases k <;> rfl

/-- Strategy profile `sp5State`: `P0` takes `(A_1, B_1)`, `P1` takes `(A_2, B_2)`, `P2` takes `W`.
Every edge of `sp5Game` is used by exactly one player. -/
noncomputable def sp5State : (sp5Game.toGame sp5Game_wellFormed).State := fun i =>
  (if i.1 = 0 then
    pathCast (G := sp5Game.toSimpleGraph) (sp5_source i).symm (sp5_sink i).symm sp5Path_A1B1
  else if i.1 = 1 then
    pathCast (G := sp5Game.toSimpleGraph) (sp5_source i).symm (sp5_sink i).symm sp5Path_A2B2
  else
    pathCast (G := sp5Game.toSimpleGraph) (sp5_source i).symm (sp5_sink i).symm sp5Path_W :
    sp5Game.toSimpleGraph.Path ((sp5Game.toGame sp5Game_wellFormed).source i)
      ((sp5Game.toGame sp5Game_wellFormed).sink i))

private theorem sp5State_edges_0 :
    (sp5Game.toGame sp5Game_wellFormed).pathEdges (sp5State sp5P0) =
      {s(sp5V0, sp5V1), s(sp5V1, sp5V2)} := by
  dsimp only [sp5State]
  rw [ite_eq_left_iff.2 (fun h => absurd rfl h), toGame_pathEdges_pathCast]
  ext e
  simp only [sp5Path_A1B1, twoEdgePath_edges, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]

private theorem sp5State_edges_1 :
    (sp5Game.toGame sp5Game_wellFormed).pathEdges (sp5State sp5P1) =
      {s(sp5V0, sp5V3), s(sp5V3, sp5V1), s(sp5V1, sp5V4), s(sp5V4, sp5V2)} := by
  dsimp only [sp5State]
  rw [ite_eq_right_iff.2 (by decide), ite_eq_left_iff.2 (fun h => absurd rfl h),
    toGame_pathEdges_pathCast]
  ext e
  simp only [sp5Path_A2B2, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false,
    Finset.mem_singleton]

private theorem sp5State_edges_2 :
    (sp5Game.toGame sp5Game_wellFormed).pathEdges (sp5State sp5P2) = {s(sp5V0, sp5V2)} := by
  dsimp only [sp5State]
  rw [ite_eq_right_iff.2 (by decide), ite_eq_right_iff.2 (by decide), toGame_pathEdges_pathCast]
  ext e
  simp only [sp5Path_W, edgePath_edges, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, Finset.mem_singleton]

/-- Every edge of `sp5Game` is used by some player under `sp5State` (so the unused-edge defect of
Algorithm 1 does not occur here). -/
theorem sp5State_uses_every_edge (a b : Fin sp5Game.numVertices)
    (hadj : sp5Game.toSimpleGraph.Adj a b) :
    ∃ i : Fin sp5Game.players.length,
      s(a, b) ∈ (sp5Game.toGame sp5Game_wellFormed).pathEdges (sp5State i) := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd hadj (by decide)
    | exact ⟨sp5P0, by rw [sp5State_edges_0]; decide⟩
    | exact ⟨sp5P1, by rw [sp5State_edges_1]; decide⟩
    | exact ⟨sp5P2, by rw [sp5State_edges_2]; decide⟩

/-- The parse tree of `sp5Game` with edge identifiers `0..4` for links `A_1, A_2, B_1, B_2, W`
and `c_max = 15` (`P2`'s untolled cost on `W`; `P0` and `P1` have untolled cost `10`). -/
@[expose] def sp5ParseTree : AnnotatedSPTree ℕ :=
  .parallel 15
    (.series
      (.leaf [⟨0, 0, 0⟩, ⟨1, 10, 10⟩])
      (.leaf [⟨2, 10, 10⟩, ⟨3, 0, 0⟩]))
    (.leaf [⟨4, 15, 15⟩])

/-- Toll vector produced by Algorithm 2 (`PlaceTolls`) on `sp5ParseTree`: tolls `{0, 1}` (`A_1`)
by `10` and `{1, 4}` (`B_2`) by `10`, and levies `0` everywhere else (in particular `0` on `W`). -/
@[expose] def sp5Alg2Toll : TollVector (Fin sp5Game.numVertices) where
  toll e := if e = s(sp5V0, sp5V1) ∨ e = s(sp5V1, sp5V4) then 10 else 0
  nonneg e := by split_ifs <;> norm_num

private theorem sp5_lat_01 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V0, sp5V1) k = 0 := by
  change ((sp5Game.lookupLatency s(sp5V0, sp5V1)).eval k : ℝ) = 0
  have h : sp5Game.lookupLatency s(sp5V0, sp5V1) = EncodedLatency.const 0 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

private theorem sp5_lat_03 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V0, sp5V3) k = 10 := by
  change ((sp5Game.lookupLatency s(sp5V0, sp5V3)).eval k : ℝ) = 10
  have h : sp5Game.lookupLatency s(sp5V0, sp5V3) = EncodedLatency.const 10 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

private theorem sp5_lat_31 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V3, sp5V1) k = 0 := by
  change ((sp5Game.lookupLatency s(sp5V3, sp5V1)).eval k : ℝ) = 0
  have h : sp5Game.lookupLatency s(sp5V3, sp5V1) = EncodedLatency.const 0 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

private theorem sp5_lat_12 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V1, sp5V2) k = 10 := by
  change ((sp5Game.lookupLatency s(sp5V1, sp5V2)).eval k : ℝ) = 10
  have h : sp5Game.lookupLatency s(sp5V1, sp5V2) = EncodedLatency.const 10 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

private theorem sp5_lat_14 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V1, sp5V4) k = 0 := by
  change ((sp5Game.lookupLatency s(sp5V1, sp5V4)).eval k : ℝ) = 0
  have h : sp5Game.lookupLatency s(sp5V1, sp5V4) = EncodedLatency.const 0 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

private theorem sp5_lat_42 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V4, sp5V2) k = 0 := by
  change ((sp5Game.lookupLatency s(sp5V4, sp5V2)).eval k : ℝ) = 0
  have h : sp5Game.lookupLatency s(sp5V4, sp5V2) = EncodedLatency.const 0 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

private theorem sp5_lat_02 (k : ℕ) :
    (sp5Game.toGame sp5Game_wellFormed).latency s(sp5V0, sp5V2) k = 15 := by
  change ((sp5Game.lookupLatency s(sp5V0, sp5V2)).eval k : ℝ) = 15
  have h : sp5Game.lookupLatency s(sp5V0, sp5V2) = EncodedLatency.const 15 := by
    rw [EncodedNetworkGame.lookupLatency_mk]; simp [sp5Game]
  rw [h]; norm_num

/-- **Counterexample 2 (Algorithm 2 parallel-composition defect, `main.tex:584, 587-622`)**:
On the symmetric 5-vertex two-terminal series-parallel game `sp5Game` (where every edge is used
under `sp5State`), Algorithm 2 (`runPlaceTolls`) predicts `η_min = 2` and assigns tolls
`[(0, 10), (1, 0), (2, 0), (3, 10), (4, 0)]` (zero toll on `W`), which fails to implement
`sp5State` because player `0` pays `20` on `(A_1, B_1)` and strictly improves to `15` on `W`. -/
theorem placeTolls_not_pureNash_counterexample :
    let Γ := sp5Game.toGame sp5Game_wellFormed
    IsTwoTerminalSeriesParallel sp5Game.toSimpleGraph sp5V0 sp5V2 ∧
    ((computeDPTable sp5ParseTree).entries.headD ⟨0, none, 0, 0⟩).eta = 2 ∧
    runPlaceTolls sp5ParseTree = [(0, 10), (1, 0), (2, 0), (3, 10), (4, 0)] ∧
    ¬ Γ.ImplementsState sp5Alg2Toll sp5State := by
  have hA : computeDPTable (.leaf [⟨0, 0, 0⟩, ⟨1, 10, 10⟩]) =
      ⟨[⟨1, some 10, 0, 0⟩, ⟨2, none, 0, 0⟩], 10⟩ := by decide
  have hB : computeDPTable (.leaf [⟨2, 10, 10⟩, ⟨3, 0, 0⟩]) =
      ⟨[⟨1, some 10, 0, 0⟩, ⟨2, none, 0, 0⟩], 10⟩ := by decide
  have hW : computeDPTable (.leaf [⟨4, 15, 15⟩]) =
      ⟨[⟨0, some 15, 0, 0⟩, ⟨1, none, 0, 0⟩], 15⟩ := by decide
  have hAB : computeDPTable (.series (.leaf [⟨0, 0, 0⟩, ⟨1, 10, 10⟩])
      (.leaf [⟨2, 10, 10⟩, ⟨3, 0, 0⟩])) =
      ⟨[⟨2, some 20, 0, 0⟩, ⟨3, none, 0, 1⟩], 20⟩ := by
    change combineSeries (computeDPTable _) (computeDPTable _) = _
    rw [hA, hB]
    simp [combineSeries, bestPairForEta, optAdd, optLt, List.range_succ]
    norm_num
  have hRoot : computeDPTable sp5ParseTree =
      ⟨[⟨2, some 15, 0, 0⟩, ⟨3, some 20, 0, 1⟩, ⟨4, none, 1, 1⟩], 15⟩ := by
    change combineParallel (computeDPTable _) (computeDPTable _) 15 = _
    rw [hAB, hW]
    decide
  have hEta : ((computeDPTable sp5ParseTree).entries.headD ⟨0, none, 0, 0⟩).eta = 2 := by
    rw [hRoot]; rfl
  have hTolls : runPlaceTolls sp5ParseTree = [(0, 10), (1, 0), (2, 0), (3, 10), (4, 0)] := by
    unfold runPlaceTolls
    rw [hRoot]
    dsimp only [sp5ParseTree, placeTolls]
    rw [hAB, hW, hA, hB]
    simp [combineSeries, bestPairForEta, optGe, optAdd, optLt, List.range_succ]
    norm_num
  refine ⟨sp5Game_isTwoTerminalSP, hEta, hTolls, ?_⟩
  intro himp
  let Γ := sp5Game.toGame sp5Game_wellFormed
  let pW : Γ.Path sp5P0 :=
    pathCast (G := sp5Game.toSimpleGraph) (sp5_source sp5P0).symm (sp5_sink sp5P0).symm sp5Path_W
  have hnash := (implementsState_iff Γ sp5Alg2Toll sp5State).1 himp sp5P0 pW
  have hcur : (Γ.withTolls sp5Alg2Toll).playerCost sp5P0 sp5State = 20 := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, sp5State_edges_0]
    rw [Finset.sum_pair (by decide)]
    change (Γ.latency s(sp5V0, sp5V1) _ + sp5Alg2Toll.toll s(sp5V0, sp5V1)) +
      (Γ.latency s(sp5V1, sp5V2) _ + sp5Alg2Toll.toll s(sp5V1, sp5V2)) = 20
    rw [sp5_lat_01, sp5_lat_12]
    have ht1 : sp5Alg2Toll.toll s(sp5V0, sp5V1) = 10 := by simp [sp5Alg2Toll]
    have ht2 : sp5Alg2Toll.toll s(sp5V1, sp5V2) = 0 := by
      simp only [sp5Alg2Toll, ite_eq_right_iff]; intro h; exact absurd h (by decide)
    rw [ht1, ht2]; norm_num
  have hdev : (Γ.withTolls sp5Alg2Toll).playerCost sp5P0
      (Function.update sp5State sp5P0 pW) = 15 := by
    rw [withTolls_playerCost_update]
    have hedge : Γ.pathEdges pW = {s(sp5V0, sp5V2)} := by
      dsimp only [pW]; rw [toGame_pathEdges_pathCast]
      ext e
      simp only [sp5Path_W, edgePath_edges, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    rw [hedge, Finset.sum_singleton]
    change Γ.latency s(sp5V0, sp5V2) _ + sp5Alg2Toll.toll s(sp5V0, sp5V2) = 15
    rw [sp5_lat_02]
    have ht : sp5Alg2Toll.toll s(sp5V0, sp5V2) = 0 := by
      simp only [sp5Alg2Toll, ite_eq_right_iff]; intro h; exact absurd h (by decide)
    rw [ht]; norm_num
  linarith

/-- Optimal 3-toll vector for `sp5Game`: `θ(0, 1) = 10`, `θ(1, 4) = 10`, `θ(0, 2) = 5`. -/
@[expose] def sp5OptToll : TollVector (Fin sp5Game.numVertices) where
  toll e :=
    if e = s(sp5V0, sp5V1) ∨ e = s(sp5V1, sp5V4) then 10
    else if e = s(sp5V0, sp5V2) then 5
    else 0
  nonneg e := by split_ifs <;> norm_num

/-- Every `0 → 2` path in `sp5Game` has tolled cost at least `20` under `sp5OptToll`. -/
private theorem sp5OptToll_path_ge20 (i : Fin sp5Game.players.length)
    (p : (sp5Game.toGame sp5Game_wellFormed).Path i)
    (S : (sp5Game.toGame sp5Game_wellFormed).State) :
    20 ≤ ((sp5Game.toGame sp5Game_wellFormed).withTolls sp5OptToll).playerCost i
      (Function.update S i p) := by
  let Γ := sp5Game.toGame sp5Game_wellFormed
  let pc := pathCast (sp5_source i) (sp5_sink i) p
  have hpc_edges : pc.1.edges = p.1.edges := pathCast_edges _ _ _
  have hne02 : sp5V0 ≠ sp5V2 := by decide
  obtain ⟨b, hadj1, w1, hw1_eq, hw1_path⟩ := path_ne_cases hne02 pc
  have hw1_edges : (SimpleGraph.Walk.cons hadj1 w1).edges = p.1.edges := by
    rw [← hw1_eq]; exact hpc_edges
  have hmem1 : s(sp5V0, b) ∈ Γ.pathEdges (Function.update S i p i) := by
    rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw1_edges]
    exact List.mem_cons_self
  have edge_val : ∀ (x y : Fin sp5Game.numVertices),
      (Γ.withTolls sp5OptToll).latency s(x, y)
        ((Γ.withTolls sp5OptToll).congestion (Function.update S i p) s(x, y)) =
      Γ.latency s(x, y) (Γ.congestion (Function.update S i p) s(x, y)) +
        sp5OptToll.toll s(x, y) := fun _ _ => rfl
  -- Inspect first vertex `b` adjacent to `0` (`1`, `2`, or `3`)
  fin_cases b <;> dsimp only at *
  · exact absurd hadj1 (by decide)
  · -- First edge `{0, 1}` (tolled cost `0 + 10 = 10`); must leave `1` to `2` or `4` (each ≥ 10!)
    -- Notice: can also go `1 → 3`, which leads back to `0` (already visited, impossible!)
    have hne12 : sp5V1 ≠ sp5V2 := by decide
    obtain ⟨c, hbc, w2, rfl⟩ := walk_ne_cases hne12 w1
    have hmem2 : s(sp5V1, c) ∈ Γ.pathEdges (Function.update S i p i) := by
      rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw1_edges]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    fin_cases c <;> dsimp only at *
    · exfalso
      have hnd := hw1_path.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w2))
    · exact absurd hbc (by decide)
    · have hle := add_latency_le_playerCost (Γ.withTolls sp5OptToll) (Function.update S i p) i
        (by decide) hmem1 hmem2
      rw [edge_val, edge_val, sp5_lat_01, sp5_lat_12] at hle
      have ht1 : sp5OptToll.toll s(sp5V0, sp5V1) = 10 := by simp [sp5OptToll]
      have ht2 := sp5OptToll.nonneg s(sp5V1, sp5V2)
      linarith
    · -- `0 - 1 - 3 - ...`: only neighbors of `3` are `0` (visited) and `1` (visited)!
      have hne32 : sp5V3 ≠ sp5V2 := by decide
      obtain ⟨d, hcd, w3, rfl⟩ := walk_ne_cases hne32 w2
      exfalso
      have hnd := hw1_path.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      fin_cases d <;> dsimp only at *
      · exact hnd.1 (Or.inr (Or.inr (SimpleGraph.Walk.start_mem_support w3)))
      · exact hnd.2.1 (Or.inr (SimpleGraph.Walk.start_mem_support w3))
      · exact absurd hcd (by decide)
      · exact absurd hcd (by decide)
      · exact absurd hcd (by decide)
    · have hle := add_latency_le_playerCost (Γ.withTolls sp5OptToll) (Function.update S i p) i
        (by decide) hmem1 hmem2
      rw [edge_val, edge_val, sp5_lat_01, sp5_lat_14] at hle
      have ht1 : sp5OptToll.toll s(sp5V0, sp5V1) = 10 := by simp [sp5OptToll]
      have ht2 : sp5OptToll.toll s(sp5V1, sp5V4) = 10 := by simp [sp5OptToll]
      linarith
  · -- First edge `{0, 2}`: latency 15 + toll 5 = 20!
    have hle := latency_le_playerCost_of_mem (Γ.withTolls sp5OptToll)
      (Function.update S i p) i hmem1
    rw [edge_val, sp5_lat_02] at hle
    have ht : sp5OptToll.toll s(sp5V0, sp5V2) = 5 := by
      dsimp only [sp5OptToll]
      rw [ite_eq_right_iff.2 (by decide), ite_eq_left_iff.2 (fun h => absurd rfl h)]
    linarith
  · -- First edge `{0, 3}` (cost 10): next MUST be `3 → 1`, then `1 → 2` or `1 → 4`!
    have hne32 : sp5V3 ≠ sp5V2 := by decide
    obtain ⟨c, hbc, w2, rfl⟩ := walk_ne_cases hne32 w1
    fin_cases c <;> dsimp only at *
    · exfalso
      have hnd := hw1_path.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support w2))
    · have hne12 : sp5V1 ≠ sp5V2 := by decide
      obtain ⟨d, hcd, w3, rfl⟩ := walk_ne_cases hne12 w2
      have hmem3 : s(sp5V1, d) ∈ Γ.pathEdges (Function.update S i p i) := by
        rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hw1_edges]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      fin_cases d <;> dsimp only at *
      · exfalso
        have hnd := hw1_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (Or.inr (SimpleGraph.Walk.start_mem_support w3)))
      · exact absurd hcd (by decide)
      · have hle := add_latency_le_playerCost (Γ.withTolls sp5OptToll) (Function.update S i p) i
          (by decide) hmem1 hmem3
        rw [edge_val, edge_val, sp5_lat_03, sp5_lat_12] at hle
        have ht1 := sp5OptToll.nonneg s(sp5V0, sp5V3)
        have ht2 := sp5OptToll.nonneg s(sp5V1, sp5V2)
        linarith
      · exfalso
        have hnd := hw1_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.2.1 (Or.inr (SimpleGraph.Walk.start_mem_support w3))
      · have hle := add_latency_le_playerCost (Γ.withTolls sp5OptToll) (Function.update S i p) i
          (by decide) hmem1 hmem3
        rw [edge_val, edge_val, sp5_lat_03, sp5_lat_14] at hle
        have ht1 := sp5OptToll.nonneg s(sp5V0, sp5V3)
        have ht2 : sp5OptToll.toll s(sp5V1, sp5V4) = 10 := by simp [sp5OptToll]
        linarith
    · exact absurd hbc (by decide)
    · exact absurd hbc (by decide)
    · exact absurd hbc (by decide)
  · exact absurd hadj1 (by decide)

/-- On `sp5Game`, EVERY toll vector implementing `sp5State` tolls at least `3` edges, and
`sp5OptToll` achieves this optimum with exactly `3` tolled edges. -/
theorem sp5Game_optimal_tolls_eq_three :
    let Γ := sp5Game.toGame sp5Game_wellFormed
    (∀ θ : TollVector (Fin sp5Game.numVertices),
      Γ.ImplementsState θ sp5State → 3 ≤ Γ.tolledCount θ) ∧
    Γ.ImplementsState sp5OptToll sp5State ∧
    Γ.tolledCount sp5OptToll = 3 := by
  let Γ := sp5Game.toGame sp5Game_wellFormed
  refine ⟨?_, ?_, ?_⟩
  · intro θ himp
    let pA1B2_0 : Γ.Path sp5P0 :=
      pathCast (G := sp5Game.toSimpleGraph)
        (sp5_source sp5P0).symm (sp5_sink sp5P0).symm sp5Path_A1B2
    let pA1B2_1 : Γ.Path sp5P1 :=
      pathCast (G := sp5Game.toSimpleGraph)
        (sp5_source sp5P1).symm (sp5_sink sp5P1).symm sp5Path_A1B2
    let pW_0 : Γ.Path sp5P0 :=
      pathCast (G := sp5Game.toSimpleGraph) (sp5_source sp5P0).symm (sp5_sink sp5P0).symm sp5Path_W
    have hedge_A1B2_0 : Γ.pathEdges pA1B2_0 =
        {s(sp5V0, sp5V1), s(sp5V1, sp5V4), s(sp5V4, sp5V2)} := by
      dsimp only [pA1B2_0]; rw [toGame_pathEdges_pathCast]
      ext e
      simp only [sp5Path_A1B2, threeEdgePath_edges, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    have hedge_A1B2_1 : Γ.pathEdges pA1B2_1 =
        {s(sp5V0, sp5V1), s(sp5V1, sp5V4), s(sp5V4, sp5V2)} := by
      dsimp only [pA1B2_1]; rw [toGame_pathEdges_pathCast]
      ext e
      simp only [sp5Path_A1B2, threeEdgePath_edges, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    have hedge_W_0 : Γ.pathEdges pW_0 = {s(sp5V0, sp5V2)} := by
      dsimp only [pW_0]; rw [toGame_pathEdges_pathCast]
      ext e
      simp only [sp5Path_W, edgePath_edges, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    -- Deviation 1: P1 → A1B2 forces θ(0, 1) ≥ 10
    have h1 := (implementsState_iff Γ θ sp5State).1 himp sp5P1 pA1B2_1
    have h1_lhs : (Γ.withTolls θ).playerCost sp5P1 sp5State =
        10 + θ.toll s(sp5V0, sp5V3) + θ.toll s(sp5V3, sp5V1) +
          θ.toll s(sp5V1, sp5V4) + θ.toll s(sp5V4, sp5V2) := by
      rw [AtomicNetworkCongestionGame.withTolls_playerCost, sp5State_edges_1]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change (Γ.latency s(sp5V0, sp5V3) _ + θ.toll _) +
        ((Γ.latency s(sp5V3, sp5V1) _ + θ.toll _) +
          ((Γ.latency s(sp5V1, sp5V4) _ + θ.toll _) +
            (Γ.latency s(sp5V4, sp5V2) _ + θ.toll _))) = _
      rw [sp5_lat_03, sp5_lat_31, sp5_lat_14, sp5_lat_42]; ring
    have h1_rhs : (Γ.withTolls θ).playerCost sp5P1 (Function.update sp5State sp5P1 pA1B2_1) =
        θ.toll s(sp5V0, sp5V1) + θ.toll s(sp5V1, sp5V4) + θ.toll s(sp5V4, sp5V2) := by
      rw [withTolls_playerCost_update, hedge_A1B2_1,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change (Γ.latency s(sp5V0, sp5V1) _ + θ.toll _) +
        ((Γ.latency s(sp5V1, sp5V4) _ + θ.toll _) +
          (Γ.latency s(sp5V4, sp5V2) _ + θ.toll _)) = _
      rw [sp5_lat_01, sp5_lat_14, sp5_lat_42]; ring
    have ht01 : 10 ≤ θ.toll s(sp5V0, sp5V1) := by
      linarith [θ.nonneg s(sp5V0, sp5V3), θ.nonneg s(sp5V3, sp5V1)]
    -- Deviation 2: P0 → A1B2 forces θ(1, 4) + θ(4, 2) ≥ 10
    have h2 := (implementsState_iff Γ θ sp5State).1 himp sp5P0 pA1B2_0
    have h0_lhs : (Γ.withTolls θ).playerCost sp5P0 sp5State =
        10 + θ.toll s(sp5V0, sp5V1) + θ.toll s(sp5V1, sp5V2) := by
      rw [AtomicNetworkCongestionGame.withTolls_playerCost, sp5State_edges_0,
        Finset.sum_pair (by decide)]
      change (Γ.latency s(sp5V0, sp5V1) _ + θ.toll _) +
        (Γ.latency s(sp5V1, sp5V2) _ + θ.toll _) = _
      rw [sp5_lat_01, sp5_lat_12]; ring
    have h2_rhs : (Γ.withTolls θ).playerCost sp5P0 (Function.update sp5State sp5P0 pA1B2_0) =
        θ.toll s(sp5V0, sp5V1) + θ.toll s(sp5V1, sp5V4) + θ.toll s(sp5V4, sp5V2) := by
      rw [withTolls_playerCost_update, hedge_A1B2_0,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change (Γ.latency s(sp5V0, sp5V1) _ + θ.toll _) +
        ((Γ.latency s(sp5V1, sp5V4) _ + θ.toll _) +
          (Γ.latency s(sp5V4, sp5V2) _ + θ.toll _)) = _
      rw [sp5_lat_01, sp5_lat_14, sp5_lat_42]; ring
    have htB2 : 10 ≤ θ.toll s(sp5V1, sp5V4) + θ.toll s(sp5V4, sp5V2) := by
      linarith [θ.nonneg s(sp5V1, sp5V2)]
    -- Deviation 3: P0 → W forces θ(0, 2) ≥ 5
    have h3 := (implementsState_iff Γ θ sp5State).1 himp sp5P0 pW_0
    have h3_rhs : (Γ.withTolls θ).playerCost sp5P0 (Function.update sp5State sp5P0 pW_0) =
        15 + θ.toll s(sp5V0, sp5V2) := by
      rw [withTolls_playerCost_update, hedge_W_0, Finset.sum_singleton]
      rw [sp5_lat_02]
    have ht02 : 5 ≤ θ.toll s(sp5V0, sp5V2) := by linarith [θ.nonneg s(sp5V1, sp5V2)]
    -- Assemble 3 distinct tolled edges
    have hm1 : s(sp5V0, sp5V1) ∈ Γ.tolledEdges θ :=
      (Γ.mem_tolledEdges_iff).2 ⟨sp5_adj_01, by linarith⟩
    have hm3 : s(sp5V0, sp5V2) ∈ Γ.tolledEdges θ :=
      (Γ.mem_tolledEdges_iff).2 ⟨sp5_adj_02, by linarith⟩
    rw [Γ.tolledCount_eq_card]
    by_cases ht14 : 0 < θ.toll s(sp5V1, sp5V4)
    · have hm2 : s(sp5V1, sp5V4) ∈ Γ.tolledEdges θ := (Γ.mem_tolledEdges_iff).2 ⟨sp5_adj_14, ht14⟩
      have hsub : ({s(sp5V0, sp5V1), s(sp5V1, sp5V4), s(sp5V0, sp5V2)} : Finset _) ⊆
          Γ.tolledEdges θ := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hcard : ({s(sp5V0, sp5V1), s(sp5V1, sp5V4), s(sp5V0, sp5V2)} : Finset _).card = 3 := by
        decide
      exact hcard ▸ Finset.card_le_card hsub
    · have ht42 : 0 < θ.toll s(sp5V4, sp5V2) := by linarith [θ.nonneg s(sp5V1, sp5V4)]
      have hm2 : s(sp5V4, sp5V2) ∈ Γ.tolledEdges θ := (Γ.mem_tolledEdges_iff).2 ⟨sp5_adj_42, ht42⟩
      have hsub : ({s(sp5V0, sp5V1), s(sp5V4, sp5V2), s(sp5V0, sp5V2)} : Finset _) ⊆
          Γ.tolledEdges θ := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hcard : ({s(sp5V0, sp5V1), s(sp5V4, sp5V2), s(sp5V0, sp5V2)} : Finset _).card = 3 := by
        decide
      exact hcard ▸ Finset.card_le_card hsub
  · -- `sp5OptToll` implements `sp5State`: every player pays `20`, and every path costs `≥ 20`
    rw [implementsState_iff]
    intro i p'
    have hcur : (Γ.withTolls sp5OptToll).playerCost i sp5State = 20 := by
      rcases i with ⟨k, hk⟩
      have hk' : k < 3 := hk
      interval_cases k
      · change (Γ.withTolls sp5OptToll).playerCost sp5P0 sp5State = 20
        rw [AtomicNetworkCongestionGame.withTolls_playerCost, sp5State_edges_0,
          Finset.sum_pair (by decide)]
        change (Γ.latency s(sp5V0, sp5V1) _ + sp5OptToll.toll _) +
          (Γ.latency s(sp5V1, sp5V2) _ + sp5OptToll.toll _) = 20
        rw [sp5_lat_01, sp5_lat_12]
        have ht1 : sp5OptToll.toll s(sp5V0, sp5V1) = 10 := by simp [sp5OptToll]
        have ht2 : sp5OptToll.toll s(sp5V1, sp5V2) = 0 := by
          dsimp only [sp5OptToll]
          rw [ite_eq_right_iff.2 (by decide), ite_eq_right_iff.2 (by decide)]
        rw [ht1, ht2]; norm_num
      · change (Γ.withTolls sp5OptToll).playerCost sp5P1 sp5State = 20
        rw [AtomicNetworkCongestionGame.withTolls_playerCost, sp5State_edges_1,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        change (Γ.latency s(sp5V0, sp5V3) _ + sp5OptToll.toll _) +
          ((Γ.latency s(sp5V3, sp5V1) _ + sp5OptToll.toll _) +
            ((Γ.latency s(sp5V1, sp5V4) _ + sp5OptToll.toll _) +
              (Γ.latency s(sp5V4, sp5V2) _ + sp5OptToll.toll _))) = 20
        rw [sp5_lat_03, sp5_lat_31, sp5_lat_14, sp5_lat_42]
        have ht1 : sp5OptToll.toll s(sp5V0, sp5V3) = 0 := by
          dsimp only [sp5OptToll]
          rw [ite_eq_right_iff.2 (by decide), ite_eq_right_iff.2 (by decide)]
        have ht2 : sp5OptToll.toll s(sp5V3, sp5V1) = 0 := by
          dsimp only [sp5OptToll]
          rw [ite_eq_right_iff.2 (by decide), ite_eq_right_iff.2 (by decide)]
        have ht3 : sp5OptToll.toll s(sp5V1, sp5V4) = 10 := by simp [sp5OptToll]
        have ht4 : sp5OptToll.toll s(sp5V4, sp5V2) = 0 := by
          dsimp only [sp5OptToll]
          rw [ite_eq_right_iff.2 (by decide), ite_eq_right_iff.2 (by decide)]
        rw [ht1, ht2, ht3, ht4]; norm_num
      · change (Γ.withTolls sp5OptToll).playerCost sp5P2 sp5State = 20
        rw [AtomicNetworkCongestionGame.withTolls_playerCost, sp5State_edges_2,
          Finset.sum_singleton]
        rw [sp5_lat_02]
        have ht : sp5OptToll.toll s(sp5V0, sp5V2) = 5 := by
          dsimp only [sp5OptToll]
          rw [ite_eq_right_iff.2 (by decide), ite_eq_left_iff.2 (fun h => absurd rfl h)]
        rw [ht]; norm_num
    rw [hcur]
    exact sp5OptToll_path_ge20 i p' sp5State
  · rw [Γ.tolledCount_eq_card]
    have hset : Γ.tolledEdges sp5OptToll = {s(sp5V0, sp5V1), s(sp5V1, sp5V4), s(sp5V0, sp5V2)} := by
      ext e
      rw [Γ.mem_tolledEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpos⟩
        dsimp only [sp5OptToll] at hpos
        split_ifs at hpos with h1 h2
        · rcases h1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2)
        · linarith
      · rintro (rfl | rfl | rfl)
        · exact ⟨sp5_adj_01, by simp [sp5OptToll]⟩
        · exact ⟨sp5_adj_14, by simp [sp5OptToll]⟩
        · exact ⟨sp5_adj_02, by
            dsimp only [sp5OptToll]
            rw [ite_eq_right_iff.2 (by decide), ite_eq_left_iff.2 (fun h => absurd rfl h)]
            norm_num⟩
    rw [hset]; decide

/-! ### Counterexample 3: Multi-Terminal Series-Parallel Unimplementability (`K_3`) -/

/-- A 3-vertex simple series-parallel game (`K_3 = cycleGraph 3`) with unit constant latencies and
two players having distinct terminal pairs (`0 → 1` and `1 → 2`). -/
@[expose] def multiTermK3Game : EncodedNetworkGame where
  numVertices := 3
  edges :=
    [ ⟨0, 1, EncodedLatency.const 1⟩,
      ⟨1, 2, EncodedLatency.const 1⟩,
      ⟨0, 2, EncodedLatency.const 1⟩ ]
  players := [(0, 1), (1, 2)]

/-- Vertex `0` of `multiTermK3Game`. -/
abbrev k3V0 : Fin multiTermK3Game.numVertices := ⟨0, by decide⟩
/-- Vertex `1` of `multiTermK3Game`. -/
abbrev k3V1 : Fin multiTermK3Game.numVertices := ⟨1, by decide⟩
/-- Vertex `2` of `multiTermK3Game`. -/
abbrev k3V2 : Fin multiTermK3Game.numVertices := ⟨2, by decide⟩
/-- Player `0` (`0 → 1`) of `multiTermK3Game`. -/
abbrev k3P0 : Fin multiTermK3Game.players.length := ⟨0, by decide⟩
/-- Player `1` (`1 → 2`) of `multiTermK3Game`. -/
abbrev k3P1 : Fin multiTermK3Game.players.length := ⟨1, by decide⟩

private def k3_iso_complete3 :
    multiTermK3Game.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 3) where
  toFun := fun x => ⟨x.1, x.2⟩
  invFun := fun x => ⟨x.1, x.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

theorem multiTermK3Game_wellFormed : multiTermK3Game.WellFormed := by
  intro i
  rcases i with ⟨k, hk⟩
  have hk' : k < 2 := hk
  interval_cases k
  · exact ⟨by simp [multiTermK3Game], by simp [multiTermK3Game],
      SimpleGraph.Adj.reachable (by decide : multiTermK3Game.toSimpleGraph.Adj k3V0 k3V1)⟩
  · exact ⟨by simp [multiTermK3Game], by simp [multiTermK3Game],
      SimpleGraph.Adj.reachable (by decide : multiTermK3Game.toSimpleGraph.Adj k3V1 k3V2)⟩

/-- State on `K_3` where `P0 : 0 → 1` takes `0 - 2 - 1` and `P1 : 1 → 2` takes `1 - 0 - 2`. -/
noncomputable def multiTermK3State :
    (multiTermK3Game.toGame multiTermK3Game_wellFormed).State := fun i =>
  (if h : i.1 = 0 then
    pathCast (G := multiTermK3Game.toSimpleGraph)
      (by have : i = k3P0 := Fin.ext h; subst this; rfl)
      (by have : i = k3P0 := Fin.ext h; subst this; rfl)
      (twoEdgePath (by decide : multiTermK3Game.toSimpleGraph.Adj k3V0 k3V2)
        (by decide : multiTermK3Game.toSimpleGraph.Adj k3V2 k3V1) (by decide))
  else
    pathCast (G := multiTermK3Game.toSimpleGraph)
      (by
        have hi : i.1 < 2 := i.2
        have : i = k3P1 := Fin.ext (by change i.1 = 1; omega)
        subst this; rfl)
      (by
        have hi : i.1 < 2 := i.2
        have : i = k3P1 := Fin.ext (by change i.1 = 1; omega)
        subst this; rfl)
      (twoEdgePath (by decide : multiTermK3Game.toSimpleGraph.Adj k3V1 k3V0)
        (by decide : multiTermK3Game.toSimpleGraph.Adj k3V0 k3V2) (by decide)) :
    multiTermK3Game.toSimpleGraph.Path
      ((multiTermK3Game.toGame multiTermK3Game_wellFormed).source i)
      ((multiTermK3Game.toGame multiTermK3Game_wellFormed).sink i))

/-- **Counterexample 3 (Multi-terminal series-parallel unimplementability)**:
On the simple series-parallel graph `K_3 = cycleGraph 3` with unit constant latencies and two
players having distinct origin-destination pairs (`0 → 1` and `1 → 2`), the state
`multiTermK3State` cannot be implemented as a pure Nash equilibrium by ANY nonnegative toll
vector. -/
theorem multiTerminal_seriesParallel_unimplementable :
    let Γ := multiTermK3Game.toGame multiTermK3Game_wellFormed
    IsSeriesParallel multiTermK3Game.toSimpleGraph ∧
    ¬ ∃ θ : TollVector (Fin multiTermK3Game.numVertices), Γ.ImplementsState θ multiTermK3State := by
  refine ⟨⟨k3V0, k3V1, IsTwoTerminalSeriesParallel.iso k3_iso_complete3.symm rfl rfl
    isTwoTerminalSeriesParallel_completeGraph_fin_three⟩, ?_⟩
  rintro ⟨θ, himp⟩
  let Γ := multiTermK3Game.toGame multiTermK3Game_wellFormed
  have hlat : ∀ (a b : Fin multiTermK3Game.numVertices) (k : ℕ),
      multiTermK3Game.toSimpleGraph.Adj a b → Γ.latency s(a, b) k = 1 := by
    intro a b k hadj
    change ((multiTermK3Game.lookupLatency s(a, b)).eval k : ℝ) = 1
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd hadj (by decide)
      | (rw [EncodedNetworkGame.lookupLatency_mk]; simp [multiTermK3Game])
  let p0_dir : Γ.Path k3P0 :=
    pathCast (G := multiTermK3Game.toSimpleGraph) rfl rfl
      (edgePath (by decide : multiTermK3Game.toSimpleGraph.Adj k3V0 k3V1))
  let p1_dir : Γ.Path k3P1 :=
    pathCast (G := multiTermK3Game.toSimpleGraph) rfl rfl
      (edgePath (by decide : multiTermK3Game.toSimpleGraph.Adj k3V1 k3V2))
  have h0 := (implementsState_iff Γ θ multiTermK3State).1 himp k3P0 p0_dir
  have h1 := (implementsState_iff Γ θ multiTermK3State).1 himp k3P1 p1_dir
  have he0 : Γ.pathEdges (multiTermK3State k3P0) = {s(k3V0, k3V2), s(k3V2, k3V1)} := by
    dsimp only [multiTermK3State]
    rw [dite_eq_left rfl, toGame_pathEdges_pathCast]
    ext e
    simp only [twoEdgePath_edges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have he1 : Γ.pathEdges (multiTermK3State k3P1) = {s(k3V1, k3V0), s(k3V0, k3V2)} := by
    dsimp only [multiTermK3State]
    rw [dite_eq_right (by decide), toGame_pathEdges_pathCast]
    ext e
    simp only [twoEdgePath_edges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have hp0d : Γ.pathEdges p0_dir = {s(k3V0, k3V1)} := by
    dsimp only [p0_dir]; rw [toGame_pathEdges_pathCast]
    change ([s(k3V0, k3V1)] : List _).toFinset = {s(k3V0, k3V1)}
    ext e; simp
  have hp1d : Γ.pathEdges p1_dir = {s(k3V1, k3V2)} := by
    dsimp only [p1_dir]; rw [toGame_pathEdges_pathCast]
    change ([s(k3V1, k3V2)] : List _).toFinset = {s(k3V1, k3V2)}
    ext e; simp
  have hc0_l : (Γ.withTolls θ).playerCost k3P0 multiTermK3State =
      2 + θ.toll s(k3V0, k3V2) + θ.toll s(k3V1, k3V2) := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, he0, Finset.sum_pair (by decide)]
    change (Γ.latency s(k3V0, k3V2) _ + θ.toll s(k3V0, k3V2)) +
      (Γ.latency s(k3V2, k3V1) _ + θ.toll s(k3V2, k3V1)) = _
    rw [hlat k3V0 k3V2 _ (by decide), hlat k3V2 k3V1 _ (by decide),
      show s(k3V2, k3V1) = s(k3V1, k3V2) from Sym2.eq_swap]; ring
  have hc0_r : (Γ.withTolls θ).playerCost k3P0 (Function.update multiTermK3State k3P0 p0_dir) =
      1 + θ.toll s(k3V0, k3V1) := by
    rw [withTolls_playerCost_update, hp0d, Finset.sum_singleton]
    rw [hlat k3V0 k3V1 _ (by decide)]
  have hc1_l : (Γ.withTolls θ).playerCost k3P1 multiTermK3State =
      2 + θ.toll s(k3V0, k3V1) + θ.toll s(k3V0, k3V2) := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, he1, Finset.sum_pair (by decide)]
    change (Γ.latency s(k3V1, k3V0) _ + θ.toll s(k3V1, k3V0)) +
      (Γ.latency s(k3V0, k3V2) _ + θ.toll s(k3V0, k3V2)) = _
    rw [hlat k3V1 k3V0 _ (by decide), hlat k3V0 k3V2 _ (by decide),
      show s(k3V1, k3V0) = s(k3V0, k3V1) from Sym2.eq_swap]; ring
  have hc1_r : (Γ.withTolls θ).playerCost k3P1 (Function.update multiTermK3State k3P1 p1_dir) =
      1 + θ.toll s(k3V1, k3V2) := by
    rw [withTolls_playerCost_update, hp1d, Finset.sum_singleton]
    rw [hlat k3V1 k3V2 _ (by decide)]
  linarith [θ.nonneg s(k3V0, k3V2)]

end Papers.arxiv_1906_09865
