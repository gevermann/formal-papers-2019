module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixie Yu, Kai Zhou, P. Jeffrey Brantingham,
   Yevgeniy Vorobeychik, "Computing Equilibria in Binary Networked Public Goods Games",
   arXiv:1911.05788, https://arxiv.org/abs/1911.05788. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_05788.Defs
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary Networked Public Goods Games on Trees (`TreePSNE`)

Formalizes Section 3.2 (Theorem 3.3, `main.tex:360-499`) of *Computing
Equilibria in Binary Networked Public Goods Games* (`arXiv:1911.05788`).

Given a heterogeneous BNPG on a finite tree `G.graph` (`hT : G.graph.IsTree`), represented by an
adjacency list `adj : V → List V`, the two-pass dynamic program `treePSNE` runs:

1. **Downstream pass (`treePSNEDownstream`)**: DFS from an arbitrary root `r` computing at every
   non-root vertex `v` its `2 × 2` conditional best-response table `T_v(x_h, x_v)` via the child
   counts `n¹_{v=a}` (children forced to invest) and `n⁰_{v=a}` (children forced not to invest),
   scanning only the contiguous feasible interval `[n¹_{v=a}, m - n⁰_{v=a}]`, and recording a
   witnessing count for each valid table entry.
2. **Upstream pass (`treePSNEUpstream`)**: top-down reconstruction from the root assigning actions
   to all children so that each vertex realizes its stored witnessing investing-child count.

Every edge scan, child-table inspection, oracle comparison `Δg_v(n) ◇ c_v`, and upstream
assignment is accounted for in the returned operation count, yielding total work
`≤ 18 * |E| + 5 * |V|`, which is `O(d_max * |V| + |E|)` (specifically
`≤ 18 * (d_max * |V| + |E|)` for every tree with `|V| ≥ 2`, and `≤ 18 * (d_max * |V| + |E| + 1)`
for all trees).

## Main definitions

* `Papers.arxiv_1911_05788.IsAdjListRep`: adjacency-list representation of a `SimpleGraph V`.
* `Papers.arxiv_1911_05788.maxDegree`: maximum degree `d_max` of a finite simple graph.
* `Papers.arxiv_1911_05788.DPNode`: downstream dynamic-programming tree node storing the
  conditional best-response table and witnessing counts.
* `Papers.arxiv_1911_05788.treePSNE`: full two-pass `TreePSNE` algorithm returning
  `(Option (V → Bool)) × ℕ`.

## Main results

* `Papers.arxiv_1911_05788.treePSNE_spec`: **Theorem 3.3 (`\ref{th:TreePSNE}`)** — soundness,
  completeness, linear work bound `≤ 18 * |E| + 5 * |V|`, and `O(d_max * |V| + |E|)` bound
  (`≤ 18 * (d_max * |V| + |E|)` for `2 ≤ |V|`).
* `Papers.arxiv_1911_05788.treePSNE_nonvacuity`: concrete 4-vertex tree witness exercising the
  full two-pass algorithm on a non-degenerate heterogeneous BNPG.
-/

public section

namespace Papers.arxiv_1911_05788

open Finset

/-! ### Graph Representation and Maximum Degree -/

/-- `IsAdjListRep G adj` states that `adj : V → List V` is a duplicate-free adjacency-list
representation of the simple graph `G`. -/
def IsAdjListRep {V : Type*} (G : SimpleGraph V) (adj : V → List V) : Prop :=
  ∀ u : V, (adj u).Nodup ∧ ∀ v : V, v ∈ adj u ↔ G.Adj u v

/-- Maximum degree `d_max` of a finite simple graph (`main.tex:374`). -/
def maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun v ↦ G.degree v

private theorem adj_length_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {adj : V → List V} (hadj : IsAdjListRep G adj) (u : V) :
    (adj u).length = G.degree u := by
  classical
  have hset : (adj u).toFinset = G.neighborFinset u := by
    ext v
    simp [(hadj u).2 v, SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hset,
    List.toFinset_card_of_nodup (hadj u).1]

private theorem one_le_maxDegree_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ maxDegree G := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := hnt
  obtain ⟨w⟩ := hT.connected u v
  cases w with
  | nil => exact False.elim (huv rfl)
  | @cons _ z _ h _ =>
    have hdeg : 1 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G u z).mpr h⟩
    exact hdeg.trans (Finset.le_sup (f := fun x ↦ G.degree x) (Finset.mem_univ u))

private theorem list_sum_map_le_sum_map {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb ↦ h b (by simp [hb])
    omega

/-! ### Executable Two-Pass `TreePSNE` Algorithm -/

/-- A node in the memoized downstream DP tree produced by `treePSNEDownstream`, storing the vertex
`v`, its `2 × 2` conditional best-response table `table x_parent x_self` (or root table ignoring
`x_parent`), a witnessing count `witness x_parent x_self : Option ℕ` of investing children whenever
the table entry is `true`, and the recursively computed child DP nodes. -/
inductive DPNode (V : Type*) where
  /-- Construct a DP node for vertex `v`. -/
  | mk (v : V) (table : Bool → Bool → Bool) (witness : Bool → Bool → Option ℕ)
      (children : List (DPNode V)) : DPNode V

namespace DPNode

/-- Root vertex stored in a `DPNode`. -/
def vertex {V : Type*} : DPNode V → V
  | .mk v _ _ _ => v

/-- Conditional best-response table stored in a `DPNode`. -/
def table {V : Type*} : DPNode V → Bool → Bool → Bool
  | .mk _ t _ _ => t

/-- Witnessing count of investing children stored in a `DPNode`. -/
def witness {V : Type*} : DPNode V → Bool → Bool → Option ℕ
  | .mk _ _ w _ => w

/-- Child DP nodes stored in a `DPNode`. -/
def children {V : Type*} : DPNode V → List (DPNode V)
  | .mk _ _ _ cs => cs

end DPNode

/-- Find the smallest `s ∈ [lo, hi]` satisfying `p s = true`, returning `(option_s, steps)` where
every evaluation of `p` is counted (`steps ≤ hi - lo + 1`). -/
private def searchRange (p : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  if lo ≤ hi then
    let rec go : ℕ → ℕ → Option ℕ × ℕ
      | _, 0 => (none, 0)
      | cur, k + 1 =>
        if p cur then
          (some cur, 1)
        else
          let r := go (cur + 1) k
          (r.1, r.2 + 1)
    go lo (hi - lo + 1)
  else
    (none, 0)

private theorem searchRange_go_spec (p : ℕ → Bool) :
    ∀ k cur,
      (∀ s, (searchRange.go p cur k).1 = some s → cur ≤ s ∧ s < cur + k ∧ p s = true) ∧
      ((searchRange.go p cur k).1 = none → ∀ s, cur ≤ s → s < cur + k → p s = false) ∧
      (searchRange.go p cur k).2 ≤ k
  | 0, cur => ⟨fun _ h ↦ False.elim (by simp [searchRange.go] at h),
      fun _ _ h1 h2 ↦ by omega, by simp [searchRange.go]⟩
  | k + 1, cur => by
    have ih := searchRange_go_spec p k (cur + 1)
    unfold searchRange.go
    split_ifs with hp
    · refine ⟨fun s hs ↦ ?_, (fun h ↦ False.elim (by simp at h)), by omega⟩
      injection hs with hs
      subst hs
      exact ⟨le_rfl, by omega, hp⟩
    · refine ⟨fun s hs ↦ ?_, fun hnone s hs1 hs2 ↦ ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := ih.1 s hs
        exact ⟨by omega, by omega, h3⟩
      · by_cases hcur : s = cur
        · subst hcur
          exact Bool.eq_false_iff.mpr hp
        · exact ih.2.1 hnone s (by omega) (by omega)
      · dsimp only
        have := ih.2.2
        omega

private theorem searchRange_spec (p : ℕ → Bool) (lo hi : ℕ) :
    (∀ s, (searchRange p lo hi).1 = some s → lo ≤ s ∧ s ≤ hi ∧ p s = true) ∧
    ((searchRange p lo hi).1 = none → ∀ s, lo ≤ s → s ≤ hi → p s = false) ∧
    (searchRange p lo hi).2 ≤ hi + 1 := by
  unfold searchRange
  split_ifs with h
  · have hgo := searchRange_go_spec p (hi - lo + 1) lo
    refine ⟨fun s hs ↦ ?_, fun hnone s hs1 hs2 ↦ ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hgo.1 s hs
      exact ⟨h1, by omega, h3⟩
    · exact hgo.2.1 hnone s hs1 (by omega)
    · have := hgo.2.2; omega
  · refine ⟨(fun _ hs ↦ False.elim (by simp at hs)), fun _ s hs1 hs2 ↦ by omega, Nat.zero_le _⟩

/-- Classify child DP nodes given `v`'s action `a_v`: checks that every child admits at least one
valid action (`allFeas`), and counts `n¹` (children forced to invest) and `n⁰` (children forced
not to invest), costing `cs.length` table inspections (`main.tex:464-470`). -/
private def childSummary {V : Type*} (cs : List (DPNode V)) (a_v : Bool) :
    Bool × ℕ × ℕ × ℕ :=
  let allFeas := cs.all fun nd ↦ nd.table a_v false || nd.table a_v true
  let n1 := cs.countP fun nd ↦ nd.table a_v true && !nd.table a_v false
  let n0 := cs.countP fun nd ↦ !nd.table a_v true && nd.table a_v false
  (allFeas, n1, n0, cs.length)

/-- Evaluate one `(a_h, a_v)` entry of the conditional best-response table. -/
private def evalTableEntry {V : Type*} (brCheck : V → Bool → ℕ → Bool) (v : V) (isRoot : Bool)
    (cs : List (DPNode V)) (a_h a_v : Bool) : Option ℕ × ℕ :=
  let sm := childSummary cs a_v
  if sm.1 then
    searchRange (fun s ↦ brCheck v a_v (s + if isRoot then 0 else a_h.toNat))
      sm.2.1 (cs.length - sm.2.2.1)
  else
    (none, 0)

/-- Compute the `2 × 2` conditional best-response table and witness counts for a node `v` from its
children's DP nodes (`isRoot = true` ignores `a_h` and evaluates `brCheck v a_v s`;
`isRoot = false` evaluates `brCheck v a_v (s + a_h.toNat)`). -/
private def buildNodeTable {V : Type*} (brCheck : V → Bool → ℕ → Bool) (v : V) (isRoot : Bool)
    (cs : List (DPNode V)) : (Bool → Bool → Bool) × (Bool → Bool → Option ℕ) × ℕ :=
  let rFF := evalTableEntry brCheck v isRoot cs false false
  let rFT := evalTableEntry brCheck v isRoot cs false true
  let rTF := evalTableEntry brCheck v isRoot cs true false
  let rTT := evalTableEntry brCheck v isRoot cs true true
  let wit : Bool → Bool → Option ℕ := fun a_h a_v ↦
    match a_h, a_v with
    | false, false => rFF.1
    | false, true => rFT.1
    | true, false => rTF.1
    | true, true => rTT.1
  let tbl : Bool → Bool → Bool := fun a_h a_v ↦ (wit a_h a_v).isSome
  let totalCost :=
    (childSummary cs false).2.2.2 + (childSummary cs true).2.2.2 +
      rFF.2 + rFT.2 + rTF.2 + rTT.2
  (tbl, wit, totalCost)

/-- Downstream DFS pass of `TreePSNE` (`main.tex:382-489`), structurally recursive on `fuel`.
Visits each vertex once, scans its adjacency list to discover its children, recurses on children,
and builds its conditional best-response table and witness counts. -/
def treePSNEDownstream {V : Type*} [DecidableEq V] (adj : V → List V)
    (brCheck : V → Bool → ℕ → Bool) : ℕ → V → Option V → DPNode V × ℕ
  | 0, v, _ => (DPNode.mk v (fun _ _ ↦ false) (fun _ _ ↦ none) [], 0)
  | fuel + 1, v, parent? =>
    let nbrs := adj v
    let childVerts := match parent? with
      | none => nbrs
      | some p => nbrs.filter fun u ↦ decide (u ≠ p)
    let childResults := childVerts.map fun c ↦ treePSNEDownstream adj brCheck fuel c (some v)
    let childNodes := childResults.map Prod.fst
    let childCost := (childResults.map Prod.snd).sum
    let bt := buildNodeTable brCheck v parent?.isNone childNodes
    (DPNode.mk v bt.1 bt.2.1 childNodes, nbrs.length + childCost + bt.2.2)

/-- Upstream reconstruction pass of `TreePSNE` (`main.tex:492-496`), updating an action profile
`acc` over the subtree rooted at `node` so that `node.vertex` plays `a_self` and every vertex in
the subtree plays a best response. Returns `(updated_profile, steps)`. -/
def treePSNEUpstream {V : Type*} [DecidableEq V] :
    DPNode V → Bool → Bool → (V → Bool) → (V → Bool) × ℕ
  | .mk v _ wit cs, a_parent, a_self, acc =>
    let acc₀ := Function.update acc v a_self
    let target := (wit a_parent a_self).getD 0
    let n1 := cs.countP fun nd ↦ nd.table a_self true && !nd.table a_self false
    let rec assignChildren : List (DPNode V) → ℕ → (V → Bool) → (V → Bool) × ℕ
      | [], _, cur => (cur, 0)
      | nd :: rest, remIndiff, cur =>
        let canT := nd.table a_self true
        let canF := nd.table a_self false
        let p :=
          if canT && !canF then (true, remIndiff)
          else if !canT && canF then (false, remIndiff)
          else if remIndiff > 0 then (true, remIndiff - 1)
          else (false, 0)
        let r₁ := treePSNEUpstream nd a_self p.1 cur
        let r₂ := assignChildren rest p.2 r₁.1
        (r₂.1, 1 + r₁.2 + r₂.2)
    let r := assignChildren cs (target - n1) acc₀
    (r.1, 1 + cs.length + r.2)

/-- Full two-pass `TreePSNE` algorithm (`main.tex:372-499`) on a tree represented by adjacency
lists `adj` rooted at `r` with recursion budget `n` (`|V|`) and best-response oracle `brCheck`.
Returns `(some x, steps)` with a PSNE `x` if one exists, or `(none, steps)` otherwise. -/
def treePSNE {V : Type*} [DecidableEq V] (n : ℕ) (adj : V → List V)
    (brCheck : V → Bool → ℕ → Bool) (r : V) : Option (V → Bool) × ℕ :=
  let down := treePSNEDownstream adj brCheck n r none
  if down.1.table false false then
    let up := treePSNEUpstream down.1 false false (fun _ ↦ false)
    (some up.1, down.2 + up.2)
  else if down.1.table false true then
    let up := treePSNEUpstream down.1 false true (fun _ ↦ false)
    (some up.1, down.2 + up.2)
  else
    (none, down.2)

/-! ### Combinatorial Interval Lemma for Child Action Counts -/

private theorem childSummary_feasible_partition {V : Type*} (cs : List (DPNode V)) (a : Bool)
    (hfeas : (childSummary cs a).1 = true) :
    (childSummary cs a).2.1 + (childSummary cs a).2.2.1 +
      cs.countP (fun nd ↦ nd.table a true && nd.table a false) = cs.length := by
  induction cs with
  | nil => simp [childSummary]
  | cons nd rest ih =>
    simp only [childSummary, List.all_cons, Bool.and_eq_true] at hfeas
    have ih' := ih hfeas.2
    simp only [childSummary, List.countP_cons, List.length_cons] at ih' ⊢
    have hnd := hfeas.1
    cases h1 : nd.table a false <;> cases h2 : nd.table a true <;> simp_all <;> omega

private theorem list_sum_map_one_add {α β : Type*} (l : List α) (f : α → β) (g : β → ℕ) :
    (l.map fun a ↦ 1 + g (f a)).sum = l.length + ((l.map f).map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

private theorem countP_valid_bounds {V : Type*} (cs : List (DPNode V)) (a : Bool)
    (act : DPNode V → Bool) (hval : ∀ nd ∈ cs, nd.table a (act nd) = true) :
    (childSummary cs a).1 = true ∧
    (childSummary cs a).2.1 ≤ cs.countP (fun nd ↦ act nd) ∧
    cs.countP (fun nd ↦ act nd) ≤ cs.length - (childSummary cs a).2.2.1 := by
  induction cs with
  | nil => simp [childSummary]
  | cons nd rest ih =>
    have hnd := hval nd (by simp)
    have hrest := ih (fun x hx ↦ hval x (by simp [hx]))
    have hrest1 : (rest.all fun x ↦ x.table a false || x.table a true) = true := hrest.1
    have hrest2 : (rest.countP fun x ↦ x.table a true && !x.table a false) ≤
        rest.countP (fun x ↦ act x) := hrest.2.1
    have hrest3 : rest.countP (fun x ↦ act x) ≤
        rest.length - rest.countP (fun x ↦ !x.table a true && x.table a false) := hrest.2.2
    have hle : rest.countP (fun x ↦ !x.table a true && x.table a false) ≤ rest.length :=
      List.countP_le_length
    change ((nd :: rest).all fun x ↦ x.table a false || x.table a true) = true ∧
      ((nd :: rest).countP fun x ↦ x.table a true && !x.table a false) ≤
        (nd :: rest).countP (fun x ↦ act x) ∧
      (nd :: rest).countP (fun x ↦ act x) ≤
        (nd :: rest).length - ((nd :: rest).countP fun x ↦ !x.table a true && x.table a false)
    simp only [List.all_cons, List.countP_cons, List.length_cons, Bool.and_eq_true]
    have hndFeas : (nd.table a false || nd.table a true) = true := by
      cases hact : act nd <;> simp_all
    have h1 : (if nd.table a true = true ∧ (!nd.table a false) = true then 1 else 0) ≤
        if act nd = true then 1 else 0 := by
      cases hact : act nd <;> cases ht : nd.table a true <;> cases hf : nd.table a false <;>
        simp_all
    have h2 : (if act nd = true then 1 else 0) +
        (if (!nd.table a true) = true ∧ nd.table a false = true then 1 else 0) ≤ 1 := by
      cases hact : act nd <;> cases ht : nd.table a true <;> cases hf : nd.table a false <;>
        simp_all
    exact ⟨⟨hndFeas, hrest1⟩, by omega, by omega⟩

private theorem evalTableEntry_spec {V : Type*} (brCheck : V → Bool → ℕ → Bool) (v : V)
    (isRoot : Bool) (cs : List (DPNode V)) (a_h a_v : Bool) :
    let r := evalTableEntry brCheck v isRoot cs a_h a_v
    (∀ s, r.1 = some s →
      (childSummary cs a_v).1 = true ∧
      (childSummary cs a_v).2.1 ≤ s ∧
      s ≤ cs.length - (childSummary cs a_v).2.2.1 ∧
      brCheck v a_v (s + if isRoot then 0 else a_h.toNat) = true) ∧
    (r.1 = none → (childSummary cs a_v).1 = true →
      ∀ s, (childSummary cs a_v).2.1 ≤ s → s ≤ cs.length - (childSummary cs a_v).2.2.1 →
        brCheck v a_v (s + if isRoot then 0 else a_h.toNat) = false) ∧
    r.2 ≤ cs.length + 1 := by
  unfold evalTableEntry
  dsimp only
  by_cases hf : (childSummary cs a_v).1 = true
  · simp only [hf, ↓reduceIte]
    have hs := searchRange_spec
      (fun s ↦ brCheck v a_v (s + if isRoot = true then 0 else a_h.toNat))
      (childSummary cs a_v).2.1 (cs.length - (childSummary cs a_v).2.2.1)
    refine ⟨fun s hsome ↦ ?_, fun hnone _ s hs1 hs2 ↦ hs.2.1 hnone s hs1 hs2, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hs.1 s hsome
      exact ⟨trivial, h1, h2, h3⟩
    · have := hs.2.2; omega
  · have hff : (childSummary cs a_v).1 = false := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun _ h ↦ False.elim (by simp at h)), (fun _ h ↦ False.elim h), Nat.zero_le _⟩

private theorem buildNodeTable_spec {V : Type*} (brCheck : V → Bool → ℕ → Bool) (v : V)
    (isRoot : Bool) (cs : List (DPNode V)) :
    let res := buildNodeTable brCheck v isRoot cs
    (∀ a_h a_v,
      (res.1 a_h a_v = true ↔ (res.2.1 a_h a_v).isSome = true) ∧
      (∀ s, res.2.1 a_h a_v = some s →
        (childSummary cs a_v).1 = true ∧
        (childSummary cs a_v).2.1 ≤ s ∧
        s ≤ cs.length - (childSummary cs a_v).2.2.1 ∧
        brCheck v a_v (s + if isRoot then 0 else a_h.toNat) = true) ∧
      (res.2.1 a_h a_v = none → (childSummary cs a_v).1 = true →
        ∀ s, (childSummary cs a_v).2.1 ≤ s → s ≤ cs.length - (childSummary cs a_v).2.2.1 →
          brCheck v a_v (s + if isRoot then 0 else a_h.toNat) = false)) ∧
    res.2.2 ≤ 6 * cs.length + 4 := by
  have hFF := evalTableEntry_spec brCheck v isRoot cs false false
  have hFT := evalTableEntry_spec brCheck v isRoot cs false true
  have hTF := evalTableEntry_spec brCheck v isRoot cs true false
  have hTT := evalTableEntry_spec brCheck v isRoot cs true true
  constructor
  · intro a_h a_v
    refine ⟨Iff.rfl, ?_, ?_⟩
    · cases a_h <;> cases a_v
      · exact hFF.1
      · exact hFT.1
      · exact hTF.1
      · exact hTT.1
    · cases a_h <;> cases a_v
      · exact hFF.2.1
      · exact hFT.2.1
      · exact hTF.2.1
      · exact hTT.2.1
  · unfold buildNodeTable
    dsimp only
    have hcostF : (childSummary cs false).2.2.2 = cs.length := rfl
    have hcostT : (childSummary cs true).2.2.2 = cs.length := rfl
    have h1 := hFF.2.2
    have h2 := hFT.2.2
    have h3 := hTF.2.2
    have h4 := hTT.2.2
    omega

/-! ### Tree Structural Lemmas Reusing `CslibFrontier` `TreeSide` -/

section TreeLemmas

variable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)

private theorem mem_children_iff {v c : V} (hv : v ≠ r) :
    (T.Adj v c ∧ c ≠ hT.parent r v) ↔ (c ≠ r ∧ hT.parent r c = v) := by
  constructor
  · rintro ⟨hadj, hne⟩
    rcases (hT.adj_iff_parent r).mp hadj with ⟨_, hp⟩ | h
    · exact False.elim (hne hp.symm)
    · exact h
  · rintro ⟨hcr, hp⟩
    refine ⟨(hT.adj_iff_parent r).mpr (Or.inr ⟨hcr, hp⟩), fun heq ↦ ?_⟩
    have h1 := hT.length_pathTo_parent r hv
    have h2 := hT.length_pathTo_parent r hcr
    rw [hp, heq] at h2
    omega

private theorem mem_root_children_iff {c : V} :
    T.Adj r c ↔ (c ≠ r ∧ hT.parent r c = r) := by
  constructor
  · intro hadj
    rcases (hT.adj_iff_parent r).mp hadj with ⟨hr, _⟩ | h
    · exact False.elim (hr rfl)
    · exact h
  · rintro ⟨hcr, hp⟩
    exact (hT.adj_iff_parent r).mpr (Or.inr ⟨hcr, hp⟩)

private theorem exists_child_of_root_mem_treeSide {z : V} (hz : z ≠ r) :
    ∃ c : V, T.Adj r c ∧ z ∈ hT.treeSide c r := by
  suffices ∀ d (z : V), (hT.pathTo r z).length = d → z ≠ r →
      ∃ c : V, T.Adj r c ∧ z ∈ hT.treeSide c r from
    this (hT.pathTo r z).length z rfl hz
  intro d
  induction d with
  | zero =>
    intro z hlen hzr
    cases hp : hT.pathTo r z with
    | nil => exact False.elim (hzr rfl)
    | cons _ _ => simp [hp] at hlen
  | succ d ih =>
    intro z hlen hzr
    by_cases hp : hT.parent r z = r
    · have hadj : T.Adj r z := (hT.adj_iff_parent r).mpr (Or.inr ⟨hzr, hp⟩)
      exact ⟨z, hadj, hT.self_mem_treeSide_of_adj hadj.symm⟩
    · have hplen : (hT.pathTo r (hT.parent r z)).length = d := by
        have := hT.length_pathTo_parent r hzr
        omega
      obtain ⟨c, hrc, hpmem⟩ := ih (hT.parent r z) hplen hp
      refine ⟨c, hrc, ?_⟩
      by_contra hznot
      have hadj : T.Adj (hT.parent r z) z := (hT.adj_parent r hzr).symm
      have heq := hT.eq_of_mem_treeSide_of_adj_notMem hrc.symm hpmem hznot hadj
      exact hzr heq.2

private theorem parent_not_mem_treeSide {v : V} (hv : v ≠ r) :
    hT.parent r v ∉ hT.treeSide v (hT.parent r v) := by
  have hadj := hT.adj_parent r hv
  have hm := hT.self_mem_treeSide_of_adj hadj.symm
  rwa [hT.treeSide_compl_of_adj hadj] at hm

private theorem mem_treeSide_parent_of_child {v c u : V} (hv : v ≠ r)
    (hc : c ≠ r ∧ hT.parent r c = v) (hu : u ∈ hT.treeSide c v) :
    u ∈ hT.treeSide v (hT.parent r v) := by
  have hset := hT.treeSide_eq_insert_biUnion (hT.adj_parent r hv)
  rw [hset]
  right
  rw [Set.mem_iUnion₂]
  exact ⟨c, (mem_children_iff hT r hv).mpr hc, hu⟩

private theorem not_mem_child_treeSide_self {v c : V} (hc : c ≠ r ∧ hT.parent r c = v) :
    v ∉ hT.treeSide c v := by
  have hadj := hT.adj_parent r hc.1
  rw [hc.2] at hadj
  have hm := hT.self_mem_treeSide_of_adj hadj.symm
  rwa [hT.treeSide_compl_of_adj hadj] at hm

private theorem not_mem_child_treeSide_parent {v c : V} (hv : v ≠ r)
    (hc : c ≠ r ∧ hT.parent r c = v) :
    hT.parent r v ∉ hT.treeSide c v :=
  fun hmem ↦ parent_not_mem_treeSide hT r hv (mem_treeSide_parent_of_child hT r hv hc hmem)

end TreeLemmas

section FiniteTreeLemmas

variable {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)

/-- The finite set of vertices in the tree component `hT.treeSide u v`. -/
private noncomputable def treeSideFinset (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ z ∈ hT.treeSide u v

private theorem mem_treeSideFinset {u v z : V} :
    z ∈ treeSideFinset hT u v ↔ z ∈ hT.treeSide u v := by
  classical
  simp [treeSideFinset]

private theorem sum_children_treeSide_root (r : V) {cs : List V}
    (hcsNodup : cs.Nodup) (hcsMem : ∀ c, c ∈ cs ↔ T.Adj r c) (f : V → ℕ) :
    ∑ u : V, f u = f r + (cs.map fun c ↦ ∑ u ∈ treeSideFinset hT c r, f u).sum := by
  classical
  let F : V → Finset V := fun c ↦ treeSideFinset hT c r
  have huniv : (Finset.univ : Finset V) = insert r (cs.toFinset.biUnion F) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, F,
      mem_treeSideFinset, true_iff]
    by_cases hur : u = r
    · exact Or.inl hur
    · obtain ⟨c, hrc, hmem⟩ := exists_child_of_root_mem_treeSide hT r hur
      exact Or.inr ⟨c, (hcsMem c).mpr hrc, hmem⟩
  have hrNotMem : r ∉ cs.toFinset.biUnion F := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, F, mem_treeSideFinset, not_exists, not_and]
    intro c hc
    exact not_mem_child_treeSide_self hT r ((mem_root_children_iff hT r).mp ((hcsMem c).mp hc))
  have hdisj : Set.PairwiseDisjoint (cs.toFinset : Set V) F := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (F c₁) (F c₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [F, mem_treeSideFinset] at hu₁ hu₂
    have h1 := (hcsMem c₁).mp (List.mem_toFinset.mp hc₁)
    have h2 := (hcsMem c₂).mp (List.mem_toFinset.mp hc₂)
    exact Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj h1 h2 hne) hu₁ hu₂
  calc ∑ u : V, f u = ∑ u ∈ insert r (cs.toFinset.biUnion F), f u := by rw [← huniv]
    _ = f r + ∑ u ∈ cs.toFinset.biUnion F, f u := Finset.sum_insert hrNotMem
    _ = f r + ∑ c ∈ cs.toFinset, ∑ u ∈ F c, f u := by rw [Finset.sum_biUnion hdisj]
    _ = f r + (cs.map fun c ↦ ∑ u ∈ F c, f u).sum := by rw [List.sum_toFinset _ hcsNodup]

private theorem sum_children_treeSide_nonroot (r : V) {v : V} (hv : v ≠ r)
    {cs : List V} (hcsNodup : cs.Nodup)
    (hcsMem : ∀ c, c ∈ cs ↔ c ≠ r ∧ hT.parent r c = v) (f : V → ℕ) :
    ∑ u ∈ treeSideFinset hT v (hT.parent r v), f u =
      f v + (cs.map fun c ↦ ∑ u ∈ treeSideFinset hT c v, f u).sum := by
  classical
  have hset := hT.treeSide_eq_insert_biUnion (hT.adj_parent r hv)
  let S := treeSideFinset hT v (hT.parent r v)
  let F : V → Finset V := fun c ↦ treeSideFinset hT c v
  have hSeq : S = insert v (cs.toFinset.biUnion F) := by
    ext u
    simp only [S, F, mem_treeSideFinset, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
      hset, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨c, hc, hu⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (hcsMem c).mpr ((mem_children_iff hT r hv).mp hc), hu⟩
    · rintro (rfl | ⟨c, hc, hu⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (mem_children_iff hT r hv).mpr ((hcsMem c).mp hc), hu⟩
  have hvNotMem : v ∉ cs.toFinset.biUnion F := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, F, mem_treeSideFinset, not_exists, not_and]
    intro c hc
    exact not_mem_child_treeSide_self hT r ((hcsMem c).mp hc)
  have hdisj : Set.PairwiseDisjoint (cs.toFinset : Set V) F := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (F c₁) (F c₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [F, mem_treeSideFinset] at hu₁ hu₂
    have h1 := (hcsMem c₁).mp (List.mem_toFinset.mp hc₁)
    have h2 := (hcsMem c₂).mp (List.mem_toFinset.mp hc₂)
    have hadj1 : T.Adj v c₁ := (hT.adj_iff_parent r).mpr (Or.inr h1)
    have hadj2 : T.Adj v c₂ := (hT.adj_iff_parent r).mpr (Or.inr h2)
    exact Set.disjoint_left.mp (hT.disjoint_treeSide_of_adj hadj1 hadj2 hne) hu₁ hu₂
  change ∑ u ∈ S, f u = f v + (cs.map fun c ↦ ∑ u ∈ F c, f u).sum
  rw [hSeq, Finset.sum_insert hvNotMem, Finset.sum_biUnion hdisj, List.sum_toFinset _ hcsNodup]

end FiniteTreeLemmas

/-! ### Correctness, Completeness, and Work Bound of `TreePSNE` -/

section TreePSNEProof

variable {V : Type*} [Fintype V] (G : BNPG V) [DecidableRel G.graph.Adj]

/-- Local validity of `node` as a downstream DP node for a non-root vertex `v ≠ r` in tree `hT`
rooted at `r`. -/
private inductive ValidNonRootNode (hT : G.graph.IsTree) (r : V) : V → DPNode V → Prop
  | mk {v : V} {tbl : Bool → Bool → Bool} {wit : Bool → Bool → Option ℕ} {cs : List (DPNode V)}
      (hv : v ≠ r)
      (hcsNodup : (cs.map DPNode.vertex).Nodup)
      (hcsMem : ∀ c : V, c ∈ cs.map DPNode.vertex ↔ c ≠ r ∧ hT.parent r c = v)
      (hcsVal : ∀ nd ∈ cs, ValidNonRootNode hT r nd.vertex nd)
      (htblSpec : ∀ a_h a_v : Bool,
        (tbl a_h a_v = true ↔ (wit a_h a_v).isSome = true) ∧
        (∀ s, wit a_h a_v = some s →
          (childSummary cs a_v).1 = true ∧
          (childSummary cs a_v).2.1 ≤ s ∧
          s ≤ cs.length - (childSummary cs a_v).2.2.1 ∧
          G.IsLocalBestResponse v a_v (s + a_h.toNat)) ∧
        (wit a_h a_v = none → (childSummary cs a_v).1 = true →
          ∀ s, (childSummary cs a_v).2.1 ≤ s →
            s ≤ cs.length - (childSummary cs a_v).2.2.1 →
            ¬ G.IsLocalBestResponse v a_v (s + a_h.toNat))) :
      ValidNonRootNode hT r v (DPNode.mk v tbl wit cs)

omit [Fintype V] [DecidableRel G.graph.Adj] in
private theorem ValidNonRootNode.vertex_eq {hT : G.graph.IsTree} {r v : V}
    {node : DPNode V} (h : ValidNonRootNode G hT r v node) : node.vertex = v := by
  cases h
  rfl

private theorem investingNeighbors_nonroot_eq {hT : G.graph.IsTree} {r v : V} (hv : v ≠ r)
    {cs : List (DPNode V)} (hcsNodup : (cs.map DPNode.vertex).Nodup)
    (hcsMem : ∀ c, c ∈ cs.map DPNode.vertex ↔ c ≠ r ∧ hT.parent r c = v)
    (x : V → Bool) :
    G.investingNeighbors x v =
      cs.countP (fun nd ↦ x nd.vertex) + (x (hT.parent r v)).toNat := by
  classical
  have hN : G.graph.neighborFinset v =
      insert (hT.parent r v) (cs.map DPNode.vertex).toFinset := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, List.mem_toFinset, hcsMem]
    rw [hT.adj_iff_parent r]
    constructor
    · rintro (⟨_, hp⟩ | h)
      · exact Or.inl hp.symm
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl ⟨hv, rfl⟩
      · exact Or.inr h
  have hpNotMem : hT.parent r v ∉ (cs.map DPNode.vertex).toFinset := by
    rw [List.mem_toFinset, hcsMem]
    rintro ⟨hpne, hpp⟩
    have h1 := hT.length_pathTo_parent r hv
    have h2 := hT.length_pathTo_parent r hpne
    rw [hpp] at h2
    omega
  rw [G.investingNeighbors_eq_sum, hN, Finset.sum_insert hpNotMem,
    List.sum_toFinset _ hcsNodup, add_comm]
  congr 1
  clear hN hpNotMem hcsNodup hcsMem
  induction cs with
  | nil => simp
  | cons nd rest ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases x nd.vertex with
    | false => simp
    | true => simp; omega

private theorem investingNeighbors_root_eq {r : V}
    {cs : List (DPNode V)} (hcsNodup : (cs.map DPNode.vertex).Nodup)
    (hcsMem : ∀ c, c ∈ cs.map DPNode.vertex ↔ G.graph.Adj r c)
    (x : V → Bool) :
    G.investingNeighbors x r = cs.countP (fun nd ↦ x nd.vertex) := by
  classical
  have hN : G.graph.neighborFinset r = (cs.map DPNode.vertex).toFinset := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, List.mem_toFinset, hcsMem]
  rw [G.investingNeighbors_eq_sum, hN, List.sum_toFinset _ hcsNodup]
  clear hN hcsNodup hcsMem
  induction cs with
  | nil => simp
  | cons nd rest ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases x nd.vertex with
    | false => simp
    | true => simp; omega

/-- Downstream pass invariant for non-root nodes: establishes `ValidNonRootNode` and the exact
subtree work bound `≤ ∑_{u ∈ S_v} (7 * deg(u) + 4)`. -/
private theorem downstream_nonroot_spec [DecidableEq V] {hT : G.graph.IsTree} {r : V}
    {adj : V → List V} (hadj : IsAdjListRep G.graph adj)
    {brCheck : V → Bool → ℕ → Bool}
    (hbr : ∀ v a m, brCheck v a m = true ↔ G.IsLocalBestResponse v a m) :
    ∀ (fuel : ℕ) (v : V), v ≠ r →
      Fintype.card V - (hT.pathTo r v).length ≤ fuel →
      let res := treePSNEDownstream adj brCheck fuel v (some (hT.parent r v))
      ValidNonRootNode G hT r v res.1 ∧
      res.2 ≤ ∑ u ∈ treeSideFinset hT v (hT.parent r v), (7 * G.graph.degree u + 4)
  | 0, v, _, hfuel => by
    have hlt := (hT.isPath_pathTo r v).length_lt
    omega
  | fuel + 1, v, hv, hfuel => by
    unfold treePSNEDownstream
    dsimp only
    set childVerts := (adj v).filter fun u ↦ decide (u ≠ hT.parent r v)
    have hcvNodup : childVerts.Nodup := (hadj v).1.filter _
    have hcvMem : ∀ c, c ∈ childVerts ↔ c ≠ r ∧ hT.parent r c = v := by
      intro c
      simp only [childVerts, List.mem_filter, decide_eq_true_eq, (hadj v).2]
      exact mem_children_iff hT r hv
    have hchild : ∀ c ∈ childVerts,
        let r_c := treePSNEDownstream adj brCheck fuel c (some v)
        ValidNonRootNode G hT r c r_c.1 ∧
        r_c.2 ≤ ∑ u ∈ treeSideFinset hT c v, (7 * G.graph.degree u + 4) := by
      intro c hc
      have ⟨hcr, hpc⟩ := (hcvMem c).mp hc
      have hlen : (hT.pathTo r v).length + 1 = (hT.pathTo r c).length := by
        have hstep := hT.length_pathTo_parent r hcr
        rw [hpc] at hstep
        exact hstep
      have hfuel' : Fintype.card V - (hT.pathTo r c).length ≤ fuel := by omega
      have ih := downstream_nonroot_spec hadj hbr fuel c hcr hfuel'
      rw [hpc] at ih
      exact ih
    set childResults := childVerts.map fun c ↦ treePSNEDownstream adj brCheck fuel c (some v)
    set childNodes := childResults.map Prod.fst
    have hmapVert : childNodes.map DPNode.vertex = childVerts := by
      have hcomp : childNodes.map DPNode.vertex =
          childVerts.map fun c ↦ (treePSNEDownstream adj brCheck fuel c (some v)).1.vertex := by
        simp [childNodes, childResults, List.map_map, Function.comp_def]
      rw [hcomp]
      conv_rhs => rw [← List.map_id childVerts]
      refine List.map_congr_left fun c hc ↦ (hchild c hc).1.vertex_eq
    have hbt := buildNodeTable_spec brCheck v false childNodes
    constructor
    · refine ValidNonRootNode.mk hv ?_ ?_ ?_ ?_
      · rw [hmapVert]; exact hcvNodup
      · intro c; rw [hmapVert]; exact hcvMem c
      · intro nd hnd
        simp only [childNodes, childResults, List.mem_map] at hnd
        obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hnd
        have hval := (hchild c hc).1
        simpa only [hval.vertex_eq] using hval
      · intro a_h a_v
        have hspec := hbt.1 a_h a_v
        refine ⟨hspec.1, fun s hs ↦ ?_, fun hnone hfeas s hs1 hs2 hbr_true ↦ ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hspec.2.1 s hs
          simp only [Bool.false_eq_true, ↓reduceIte] at h4
          exact ⟨h1, h2, h3, (hbr v a_v (s + a_h.toNat)).mp h4⟩
        · have hfalse := hspec.2.2 hnone hfeas s hs1 hs2
          simp only [Bool.false_eq_true, ↓reduceIte] at hfalse
          have htrue := (hbr v a_v (s + a_h.toNat)).mpr hbr_true
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
    · have hsum_le :
          (childResults.map Prod.snd).sum ≤
            (childVerts.map fun c ↦
              ∑ u ∈ treeSideFinset hT c v, (7 * G.graph.degree u + 4)).sum := by
        have hrew : childResults.map Prod.snd =
            childVerts.map fun c ↦ (treePSNEDownstream adj brCheck fuel c (some v)).2 := by
          simp [childResults, List.map_map, Function.comp_def]
        rw [hrew]
        exact list_sum_map_le_sum_map fun c hc ↦ (hchild c hc).2
      have hpart := sum_children_treeSide_nonroot hT r hv hcvNodup hcvMem
        (fun u ↦ 7 * G.graph.degree u + 4)
      have hdeg := adj_length_eq_degree hadj v
      have hclen : childNodes.length ≤ G.graph.degree v := by
        have hlen1 : childNodes.length = childVerts.length := by
          simp [childNodes, childResults]
        rw [hlen1, ← hdeg]
        exact List.length_filter_le _ _
      have hnodeCost :
          (buildNodeTable brCheck v false childNodes).2.2 ≤ 6 * childNodes.length + 4 :=
        hbt.2
      simp only [Option.isNone_some]
      omega

/-- Completeness of `ValidNonRootNode`: if `x` is a PSNE on `G`, then every non-root vertex's
DP table accepts `(x (parent v), x v)`. -/
private theorem validNonRootNode_complete {hT : G.graph.IsTree} {r : V}
    {x : V → Bool} (hx : G.IsPSNE x) {v : V} {node : DPNode V}
    (hval : ValidNonRootNode G hT r v node) :
    node.table (x (hT.parent r v)) (x v) = true := by
  induction hval with
  | @mk u tbl wit cs hu hcsNodup hcsMem _ htblSpec ih =>
    have hchildTab : ∀ nd ∈ cs, nd.table (x u) (x nd.vertex) = true := by
      intro nd hnd
      have hpar : hT.parent r nd.vertex = u :=
        ((hcsMem nd.vertex).mp (List.mem_map.mpr ⟨nd, hnd, rfl⟩)).2
      have hih := ih nd hnd
      rwa [hpar] at hih
    have hbounds := countP_valid_bounds cs (x u) (fun nd ↦ x nd.vertex) hchildTab
    have hbrU : G.IsLocalBestResponse u (x u)
        (cs.countP (fun nd ↦ x nd.vertex) + (x (hT.parent r u)).toNat) := by
      have := hx.localBestResponse u
      rwa [investingNeighbors_nonroot_eq G hu hcsNodup hcsMem x] at this
    have hspec := htblSpec (x (hT.parent r u)) (x u)
    change tbl (x (hT.parent r u)) (x u) = true
    rw [hspec.1]
    cases hw : wit (x (hT.parent r u)) (x u) with
    | some _ => rfl
    | none =>
      exact False.elim (hspec.2.2 hw hbounds.1 _ hbounds.2.1 hbounds.2.2 hbrU)

/-- Auxiliary lemma for `treePSNEUpstream.assignChildren`: processes a suffix `cs` of children
using budget `remIndiff`, preserving all vertices outside the union of their subtrees, assigning
each child a valid action so the total investing count is `n1(cs) + remIndiff`, and costing
`≤ ∑_{nd ∈ cs} (1 + upCost(nd))`. -/
private theorem assignChildren_spec [DecidableEq V] {hT : G.graph.IsTree} {r : V}
    (v : V) (a_v : Bool)
    (cs : List (DPNode V))
    (hcsNodup : (cs.map DPNode.vertex).Nodup)
    (hcsPar : ∀ nd ∈ cs, nd.vertex ≠ r ∧ hT.parent r nd.vertex = v)
    (hfeas : (childSummary cs a_v).1 = true)
    (remIndiff : ℕ)
    (hrem : remIndiff ≤ cs.countP fun nd ↦ nd.table a_v true && nd.table a_v false)
    (acc : V → Bool)
    (haccV : acc v = a_v)
    (hstep : ∀ nd ∈ cs, ∀ a_c (cur : V → Bool),
      nd.table a_v a_c = true → cur v = a_v →
      let res := treePSNEUpstream nd a_v a_c cur
      res.1 nd.vertex = a_c ∧
      (∀ u, u ∉ hT.treeSide nd.vertex v → res.1 u = cur u) ∧
      (∀ u ∈ hT.treeSide nd.vertex v,
        G.IsLocalBestResponse u (res.1 u) (G.investingNeighbors res.1 u)) ∧
      res.2 ≤ ∑ u ∈ treeSideFinset hT nd.vertex v, (2 * G.graph.degree u + 1)) :
    let res := treePSNEUpstream.assignChildren a_v cs remIndiff acc
    res.1 v = a_v ∧
    (∀ u, (∀ nd ∈ cs, u ∉ hT.treeSide nd.vertex v) → res.1 u = acc u) ∧
    (∀ nd ∈ cs, ∀ u ∈ hT.treeSide nd.vertex v,
      G.IsLocalBestResponse u (res.1 u) (G.investingNeighbors res.1 u)) ∧
    cs.countP (fun nd ↦ res.1 nd.vertex) = (childSummary cs a_v).2.1 + remIndiff ∧
    res.2 ≤ (cs.map fun nd ↦
      1 + ∑ u ∈ treeSideFinset hT nd.vertex v, (2 * G.graph.degree u + 1)).sum := by
  induction cs generalizing remIndiff acc with
  | nil =>
    simp only [treePSNEUpstream.assignChildren, childSummary, List.countP_nil, List.map_nil,
      List.sum_nil, List.not_mem_nil, false_implies, implies_true, true_and]
    simp only [List.countP_nil] at hrem
    exact ⟨haccV, by omega, le_rfl⟩
  | cons nd rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hcsNodup
    obtain ⟨hndNotInRest, hrestNodup⟩ := hcsNodup
    obtain ⟨hndNeR, hndPar⟩ := hcsPar nd (by simp)
    have hndAdj : G.graph.Adj v nd.vertex :=
      (hT.adj_iff_parent r).mpr (Or.inr ⟨hndNeR, hndPar⟩)
    simp only [childSummary, List.all_cons, Bool.and_eq_true] at hfeas
    have hndFeas : (nd.table a_v false || nd.table a_v true) = true := hfeas.1
    have hrestFeas : (childSummary rest a_v).1 = true := hfeas.2
    simp only [List.countP_cons] at hrem
    set pair : Bool × ℕ :=
      if nd.table a_v true && !nd.table a_v false then (true, remIndiff)
      else if !nd.table a_v true && nd.table a_v false then (false, remIndiff)
      else if remIndiff > 0 then (true, remIndiff - 1)
      else (false, 0)
    have hpair :
        nd.table a_v pair.1 = true ∧
        pair.2 ≤ rest.countP (fun x ↦ x.table a_v true && x.table a_v false) ∧
        (if pair.1 = true then 1 else 0) + pair.2 =
          (if (nd.table a_v true && !nd.table a_v false) = true then 1 else 0) + remIndiff := by
      have hpairDef : pair =
          if nd.table a_v true && !nd.table a_v false then (true, remIndiff)
          else if !nd.table a_v true && nd.table a_v false then (false, remIndiff)
          else if remIndiff > 0 then (true, remIndiff - 1)
          else (false, 0) := rfl
      rw [hpairDef]
      cases ht : nd.table a_v true <;> cases hf : nd.table a_v false
      · simp [ht, hf] at hndFeas
      · simp only [ht, hf] at hrem
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          at hrem ⊢
        exact ⟨hf, by omega, by simp⟩
      · simp only [ht, hf] at hrem
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.and_false,
          Bool.false_eq_true] at hrem ⊢
        exact ⟨ht, by omega, by simp⟩
      · simp only [ht, hf] at hrem
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_true] at hrem ⊢
        by_cases hpos : remIndiff > 0
        · simp only [hpos, ↓reduceIte]
          exact ⟨ht, by omega, by omega⟩
        · simp only [hpos, ↓reduceIte, Bool.false_eq_true]
          exact ⟨hf, by omega, by omega⟩
    have hndStep := hstep nd (by simp) pair.1 acc hpair.1 haccV
    set res₁ := treePSNEUpstream nd a_v pair.1 acc
    have hres₁V : res₁.1 v = a_v := by
      rw [hndStep.2.1 v (not_mem_child_treeSide_self hT r ⟨hndNeR, hndPar⟩), haccV]
    have hih := ih hrestNodup (fun x hx ↦ hcsPar x (by simp [hx])) hrestFeas
      pair.2 hpair.2.1 res₁.1 hres₁V (fun x hx ↦ hstep x (by simp [hx]))
    set res₂ := treePSNEUpstream.assignChildren a_v rest pair.2 res₁.1
    have hdisjWithRest : ∀ x ∈ rest,
        Disjoint (hT.treeSide nd.vertex v) (hT.treeSide x.vertex v) := by
      intro x hx
      obtain ⟨hxNeR, hxPar⟩ := hcsPar x (by simp [hx])
      have hxAdj : G.graph.Adj v x.vertex := (hT.adj_iff_parent r).mpr (Or.inr ⟨hxNeR, hxPar⟩)
      have hne : nd.vertex ≠ x.vertex := fun heq ↦
        hndNotInRest (List.mem_map.mpr ⟨x, hx, heq.symm⟩)
      exact hT.disjoint_treeSide_of_adj hndAdj hxAdj hne
    have hres₂AgreeOnNd : ∀ u ∈ hT.treeSide nd.vertex v, res₂.1 u = res₁.1 u := by
      intro u hu
      exact hih.2.1 u fun x hx huX ↦ Set.disjoint_left.mp (hdisjWithRest x hx) hu huX
    have hres₂NdVert : res₂.1 nd.vertex = pair.1 := by
      rw [hres₂AgreeOnNd nd.vertex (hT.self_mem_treeSide_of_adj hndAdj.symm), hndStep.1]
    change
      res₂.1 v = a_v ∧
      (∀ u, (∀ x ∈ nd :: rest, u ∉ hT.treeSide x.vertex v) → res₂.1 u = acc u) ∧
      (∀ x ∈ nd :: rest, ∀ u ∈ hT.treeSide x.vertex v,
        G.IsLocalBestResponse u (res₂.1 u) (G.investingNeighbors res₂.1 u)) ∧
      (nd :: rest).countP (fun x ↦ res₂.1 x.vertex) =
        (childSummary (nd :: rest) a_v).2.1 + remIndiff ∧
      1 + res₁.2 + res₂.2 ≤
        ((nd :: rest).map fun x ↦
          1 + ∑ u ∈ treeSideFinset hT x.vertex v, (2 * G.graph.degree u + 1)).sum
    refine ⟨hih.1, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hih.2.1 u (fun x hx ↦ hu x (by simp [hx])), hndStep.2.1 u (hu nd (by simp))]
    · intro x hx u hu
      rcases List.mem_cons.mp hx with hEq | hxRest
      · subst hEq
        have hbr₁ := hndStep.2.2.1 u hu
        have hcongr : G.investingNeighbors res₂.1 u = G.investingNeighbors res₁.1 u := by
          apply G.investingNeighbors_congr
          intro y hy
          by_cases hyS : y ∈ hT.treeSide x.vertex v
          · exact hres₂AgreeOnNd y hyS
          · have heq := hT.eq_of_mem_treeSide_of_adj_notMem hndAdj.symm hu hyS hy
            rw [heq.2, hih.1, hres₁V]
        rw [hres₂AgreeOnNd u hu, hcongr]
        exact hbr₁
      · exact hih.2.2.1 x hxRest u hu
    · simp only [List.countP_cons, childSummary, hres₂NdVert]
      have hcntRest : rest.countP (fun x ↦ res₂.1 x.vertex) =
          (childSummary rest a_v).2.1 + pair.2 := hih.2.2.2.1
      simp only [childSummary] at hcntRest
      have hsumEq := hpair.2.2
      cases h1 : pair.1 <;> cases h2 : (nd.table a_v true && !nd.table a_v false)
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hsumEq ⊢; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hsumEq ⊢; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hsumEq ⊢; omega
      · simp only [h1, h2, ↓reduceIte] at hsumEq ⊢; omega
    · simp only [List.map_cons, List.sum_cons]
      have h1 := hndStep.2.2.2
      have h2 := hih.2.2.2.2
      omega

/-- Upstream reconstruction correctness, frame property, and linear work bound on every
`ValidNonRootNode`. -/
private theorem upstream_nonroot_spec [DecidableEq V] {hT : G.graph.IsTree} {r : V}
    {v : V} {node : DPNode V} (hval : ValidNonRootNode G hT r v node) :
    ∀ (a_h a_v : Bool) (acc : V → Bool),
      node.table a_h a_v = true →
      acc (hT.parent r v) = a_h →
      let res := treePSNEUpstream node a_h a_v acc
      res.1 v = a_v ∧
      (∀ u, u ∉ hT.treeSide v (hT.parent r v) → res.1 u = acc u) ∧
      (∀ u ∈ hT.treeSide v (hT.parent r v),
        G.IsLocalBestResponse u (res.1 u) (G.investingNeighbors res.1 u)) ∧
      res.2 ≤ ∑ u ∈ treeSideFinset hT v (hT.parent r v), (2 * G.graph.degree u + 1) := by
  induction hval with
  | @mk w tbl wit cs hw hcsNodup hcsMem _ htblSpec ih =>
    intro a_h a_v acc htbl haccH
    have hsome : (wit a_h a_v).isSome = true := (htblSpec a_h a_v).1.mp htbl
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hfeas, hn1Le, hsLe, hbrW⟩ := (htblSpec a_h a_v).2.1 s hs
    have hpart := childSummary_feasible_partition cs a_v hfeas
    have hrem : s - (childSummary cs a_v).2.1 ≤
        cs.countP fun nd ↦ nd.table a_v true && nd.table a_v false := by
      omega
    have hcsPar : ∀ nd ∈ cs, nd.vertex ≠ r ∧ hT.parent r nd.vertex = w :=
      fun nd hnd ↦ (hcsMem nd.vertex).mp (List.mem_map.mpr ⟨nd, hnd, rfl⟩)
    let acc₀ := Function.update acc w a_v
    have hacc₀W : acc₀ w = a_v := by simp [acc₀]
    have hstep : ∀ nd ∈ cs, ∀ a_c (cur : V → Bool),
        nd.table a_v a_c = true → cur w = a_v →
        let res := treePSNEUpstream nd a_v a_c cur
        res.1 nd.vertex = a_c ∧
        (∀ u, u ∉ hT.treeSide nd.vertex w → res.1 u = cur u) ∧
        (∀ u ∈ hT.treeSide nd.vertex w,
          G.IsLocalBestResponse u (res.1 u) (G.investingNeighbors res.1 u)) ∧
        res.2 ≤ ∑ u ∈ treeSideFinset hT nd.vertex w, (2 * G.graph.degree u + 1) := by
      intro nd hnd a_c cur hndTab hcurW
      have ⟨_, hndPar⟩ := hcsPar nd hnd
      have hih := ih nd hnd a_v a_c cur hndTab (by rw [hndPar]; exact hcurW)
      simpa only [hndPar] using hih
    have hass := assignChildren_spec G (hT := hT) (r := r) w a_v cs hcsNodup hcsPar hfeas
      (s - (childSummary cs a_v).2.1) hrem acc₀ hacc₀W hstep
    unfold treePSNEUpstream
    dsimp only
    rw [hs]
    simp only [Option.getD_some]
    change
      let res := treePSNEUpstream.assignChildren a_v cs (s - (childSummary cs a_v).2.1) acc₀
      res.1 w = a_v ∧
      (∀ u, u ∉ hT.treeSide w (hT.parent r w) → res.1 u = acc u) ∧
      (∀ u ∈ hT.treeSide w (hT.parent r w),
        G.IsLocalBestResponse u (res.1 u) (G.investingNeighbors res.1 u)) ∧
      1 + cs.length + res.2 ≤
        ∑ u ∈ treeSideFinset hT w (hT.parent r w), (2 * G.graph.degree u + 1)
    dsimp only
    set res := treePSNEUpstream.assignChildren a_v cs (s - (childSummary cs a_v).2.1) acc₀
    have hresPar : res.1 (hT.parent r w) = a_h := by
      have hnotInChildren : ∀ nd ∈ cs, hT.parent r w ∉ hT.treeSide nd.vertex w := fun nd hnd ↦
        not_mem_child_treeSide_parent hT r hw (hcsPar nd hnd)
      rw [hass.2.1 (hT.parent r w) hnotInChildren]
      have hne : hT.parent r w ≠ w := (hT.adj_parent r hw).ne.symm
      simp [acc₀, hne, haccH]
    refine ⟨hass.1, ?_, ?_, ?_⟩
    · intro u hu
      have hnotW : u ≠ w := fun h ↦ hu (h.symm ▸ hT.self_mem_treeSide_of_adj (hT.adj_parent r hw))
      have hnotC : ∀ nd ∈ cs, u ∉ hT.treeSide nd.vertex w := fun nd hnd huC ↦
        hu (mem_treeSide_parent_of_child hT r hw (hcsPar nd hnd) huC)
      rw [hass.2.1 u hnotC]
      simp [acc₀, hnotW]
    · intro u hu
      have hset := hT.treeSide_eq_insert_biUnion (hT.adj_parent r hw)
      rw [hset] at hu
      rcases hu with rfl | huC
      · rw [hass.1, investingNeighbors_nonroot_eq G hw hcsNodup hcsMem res.1, hresPar]
        have hcnt : cs.countP (fun nd ↦ res.1 nd.vertex) = s := by
          have := hass.2.2.2.1
          omega
        rw [hcnt]
        exact hbrW
      · rw [Set.mem_iUnion₂] at huC
        obtain ⟨c, hc, huSub⟩ := huC
        have hcmem := (hcsMem c).mpr ((mem_children_iff hT r hw).mp hc)
        obtain ⟨nd, hnd, hndV⟩ := List.mem_map.mp hcmem
        rw [← hndV] at huSub
        exact hass.2.2.1 nd hnd u huSub
    · have hpartSum := sum_children_treeSide_nonroot hT r hw hcsNodup hcsMem
        (fun u ↦ 2 * G.graph.degree u + 1)
      have hdegW : cs.length ≤ G.graph.degree w := by
        have hsub : (cs.map DPNode.vertex).toFinset ⊆ G.graph.neighborFinset w := by
          intro c hc
          rw [List.mem_toFinset, hcsMem] at hc
          exact (SimpleGraph.mem_neighborFinset G.graph w c).mpr
            ((hT.adj_iff_parent r).mpr (Or.inr hc))
        calc cs.length = (cs.map DPNode.vertex).length := (List.length_map _).symm
          _ = (cs.map DPNode.vertex).toFinset.card := (List.toFinset_card_of_nodup hcsNodup).symm
          _ ≤ (G.graph.neighborFinset w).card := Finset.card_le_card hsub
          _ = G.graph.degree w := SimpleGraph.card_neighborFinset_eq_degree G.graph w
      have hstepMap := list_sum_map_one_add cs DPNode.vertex
        (fun c ↦ ∑ u ∈ treeSideFinset hT c w, (2 * G.graph.degree u + 1))
      have hassCost : res.2 ≤
          (cs.map fun nd ↦
            1 + ∑ u ∈ treeSideFinset hT nd.vertex w, (2 * G.graph.degree u + 1)).sum :=
        hass.2.2.2.2
      rw [hstepMap] at hassCost
      omega

/-- **Theorem 3.3 (`\ref{th:TreePSNE}`, `main.tex:372-499`)**:
Given a heterogeneous BNPG on a finite tree `G.graph` (`hT : G.graph.IsTree`), an adjacency-list
representation `adj` of `G.graph`, a root `r`, and a best-response oracle `brCheck`, the two-pass
algorithm `treePSNE` computes a PSNE if and only if one exists, using at most
`18 * |E| + 5 * |V|` primitive operations — hence at most `18 * (d_max * |V| + |E|)` for every
tree with `|V| ≥ 2` and `18 * (d_max * |V| + |E| + 1)` for all trees. -/
theorem treePSNE_spec [DecidableEq V] {hT : G.graph.IsTree} {adj : V → List V}
    (hadj : IsAdjListRep G.graph adj)
    {brCheck : V → Bool → ℕ → Bool}
    (hbr : ∀ v a m, brCheck v a m = true ↔ G.IsLocalBestResponse v a m)
    (r : V) :
    let res := treePSNE (Fintype.card V) adj brCheck r
    (∀ x, res.1 = some x → G.IsPSNE x) ∧
    (res.1 = none → ¬ ∃ x, G.IsPSNE x) ∧
    res.2 ≤ 18 * G.graph.edgeFinset.card + 5 * Fintype.card V ∧
    res.2 ≤ 18 * (maxDegree G.graph * Fintype.card V + G.graph.edgeFinset.card + 1) ∧
    (2 ≤ Fintype.card V →
      res.2 ≤ 18 * (maxDegree G.graph * Fintype.card V + G.graph.edgeFinset.card)) := by
  have hcardPos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hdownUnfold :
      treePSNEDownstream adj brCheck (Fintype.card V) r none =
        let childResults := (adj r).map fun c ↦ treePSNEDownstream adj brCheck m c (some r)
        let childNodes := childResults.map Prod.fst
        let childCost := (childResults.map Prod.snd).sum
        let bt := buildNodeTable brCheck r true childNodes
        (DPNode.mk r bt.1 bt.2.1 childNodes, (adj r).length + childCost + bt.2.2) := by
    rw [hm]
    rfl
  set childResults := (adj r).map fun c ↦ treePSNEDownstream adj brCheck m c (some r)
  set childNodes := childResults.map Prod.fst
  set rootBT := buildNodeTable brCheck r true childNodes
  set rootNode := DPNode.mk r rootBT.1 rootBT.2.1 childNodes
  have hchild : ∀ c ∈ adj r,
      let r_c := treePSNEDownstream adj brCheck m c (some r)
      (c ≠ r ∧ hT.parent r c = r ∧ ValidNonRootNode G hT r c r_c.1) ∧
      r_c.2 ≤ ∑ u ∈ treeSideFinset hT c r, (7 * G.graph.degree u + 4) := by
    intro c hc
    have hadjRC : G.graph.Adj r c := (hadj r).2 c |>.mp hc
    have ⟨hcr, hpc⟩ := (mem_root_children_iff hT r).mp hadjRC
    have hlen : (hT.pathTo r c).length = 1 := by
      have h1 := hT.length_pathTo_parent r hcr
      rw [hpc, SimpleGraph.IsTree.pathTo_self] at h1
      simpa using h1.symm
    have hfuel' : Fintype.card V - (hT.pathTo r c).length ≤ m := by omega
    have ih := downstream_nonroot_spec G hadj hbr m c hcr hfuel'
    rw [hpc] at ih
    exact ⟨⟨hcr, hpc, ih.1⟩, ih.2⟩
  have hmapVert : childNodes.map DPNode.vertex = adj r := by
    have hcomp : childNodes.map DPNode.vertex =
        (adj r).map fun c ↦ (treePSNEDownstream adj brCheck m c (some r)).1.vertex := by
      simp [childNodes, childResults, List.map_map, Function.comp_def]
    rw [hcomp]
    conv_rhs => rw [← List.map_id (adj r)]
    refine List.map_congr_left fun c hc ↦ (hchild c hc).1.2.2.vertex_eq
  have hcsNodup : (childNodes.map DPNode.vertex).Nodup := by
    rw [hmapVert]; exact (hadj r).1
  have hcsMem : ∀ c, c ∈ childNodes.map DPNode.vertex ↔ G.graph.Adj r c := by
    intro c; rw [hmapVert]; exact (hadj r).2 c
  have hcsVal : ∀ nd ∈ childNodes,
      nd.vertex ≠ r ∧ hT.parent r nd.vertex = r ∧ ValidNonRootNode G hT r nd.vertex nd := by
    intro nd hnd
    simp only [childNodes, childResults, List.mem_map] at hnd
    obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hnd
    obtain ⟨⟨hcr, hpc, hval⟩, _⟩ := hchild c hc
    have hv_eq := hval.vertex_eq
    exact ⟨hv_eq.symm ▸ hcr, hv_eq.symm ▸ hpc, by simpa only [hv_eq] using hval⟩
  have hcsPar : ∀ nd ∈ childNodes, nd.vertex ≠ r ∧ hT.parent r nd.vertex = r :=
    fun nd hnd ↦ ⟨(hcsVal nd hnd).1, (hcsVal nd hnd).2.1⟩
  have hbt := buildNodeTable_spec brCheck r true childNodes
  have hdownCost :
      (adj r).length + (childResults.map Prod.snd).sum + rootBT.2.2 ≤
        ∑ u : V, (7 * G.graph.degree u + 4) := by
    have hsum_le :
        (childResults.map Prod.snd).sum ≤
          ((adj r).map fun c ↦
            ∑ u ∈ treeSideFinset hT c r, (7 * G.graph.degree u + 4)).sum := by
      have hrew : childResults.map Prod.snd =
          (adj r).map fun c ↦ (treePSNEDownstream adj brCheck m c (some r)).2 := by
        simp [childResults, List.map_map, Function.comp_def]
      rw [hrew]
      exact list_sum_map_le_sum_map fun c hc ↦ (hchild c hc).2
    have hpart := sum_children_treeSide_root hT r (hadj r).1 (hadj r).2
      (fun u ↦ 7 * G.graph.degree u + 4)
    have hdegR : (adj r).length = G.graph.degree r := adj_length_eq_degree hadj r
    have hclen : childNodes.length = G.graph.degree r := by
      rw [← hdegR]; simp [childNodes, childResults]
    have hnc : rootBT.2.2 ≤ 6 * childNodes.length + 4 := hbt.2
    omega
  have hhand : ∑ u : V, G.graph.degree u = 2 * G.graph.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G.graph
  have hdownBound :
      (adj r).length + (childResults.map Prod.snd).sum + rootBT.2.2 ≤
        14 * G.graph.edgeFinset.card + 4 * Fintype.card V := by
    have hsumEval :
        ∑ u : V, (7 * G.graph.degree u + 4) =
          14 * G.graph.edgeFinset.card + 4 * Fintype.card V := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hhand, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
      ring
    omega
  have hupRoot (a_r : Bool) (hroot : rootBT.1 false a_r = true) :
      let up := treePSNEUpstream rootNode false a_r (fun _ ↦ false)
      G.IsPSNE up.1 ∧ up.2 ≤ 4 * G.graph.edgeFinset.card + Fintype.card V := by
    have hsome : (rootBT.2.1 false a_r).isSome = true := (hbt.1 false a_r).1.mp hroot
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hfeas, hn1Le, hsLe, hbrR⟩ := (hbt.1 false a_r).2.1 s hs
    simp only [↓reduceIte, Nat.add_zero] at hbrR
    have hbrR' : G.IsLocalBestResponse r a_r s := (hbr r a_r s).mp hbrR
    have hpart := childSummary_feasible_partition childNodes a_r hfeas
    have hrem : s - (childSummary childNodes a_r).2.1 ≤
        childNodes.countP fun nd ↦ nd.table a_r true && nd.table a_r false := by
      omega
    let acc₀ := Function.update (fun _ : V ↦ false) r a_r
    have hacc₀R : acc₀ r = a_r := by simp [acc₀]
    have hstep : ∀ nd ∈ childNodes, ∀ a_c (cur : V → Bool),
        nd.table a_r a_c = true → cur r = a_r →
        let res := treePSNEUpstream nd a_r a_c cur
        res.1 nd.vertex = a_c ∧
        (∀ u, u ∉ hT.treeSide nd.vertex r → res.1 u = cur u) ∧
        (∀ u ∈ hT.treeSide nd.vertex r,
          G.IsLocalBestResponse u (res.1 u) (G.investingNeighbors res.1 u)) ∧
        res.2 ≤ ∑ u ∈ treeSideFinset hT nd.vertex r, (2 * G.graph.degree u + 1) := by
      intro nd hnd a_c cur hndTab hcurR
      obtain ⟨_, hndPar, hndVal⟩ := hcsVal nd hnd
      have hup := upstream_nonroot_spec G hndVal a_r a_c cur hndTab
        (by rw [hndPar]; exact hcurR)
      simpa only [hndPar] using hup
    have hass := assignChildren_spec G (hT := hT) (r := r) r a_r childNodes hcsNodup hcsPar hfeas
      (s - (childSummary childNodes a_r).2.1) hrem acc₀ hacc₀R hstep
    dsimp only
    unfold treePSNEUpstream
    dsimp only [rootNode]
    rw [hs]
    simp only [Option.getD_some]
    change
      let res := treePSNEUpstream.assignChildren a_r childNodes
        (s - (childSummary childNodes a_r).2.1) acc₀
      G.IsPSNE res.1 ∧ 1 + childNodes.length + res.2 ≤ 4 * G.graph.edgeFinset.card + Fintype.card V
    dsimp only
    set res := treePSNEUpstream.assignChildren a_r childNodes
      (s - (childSummary childNodes a_r).2.1) acc₀
    constructor
    · rw [G.isPSNE_iff_localBestResponse]
      intro u
      by_cases hur : u = r
      · subst hur
        rw [hass.1, investingNeighbors_root_eq G hcsNodup hcsMem res.1]
        have hcnt : childNodes.countP (fun nd ↦ res.1 nd.vertex) = s := by
          have := hass.2.2.2.1
          omega
        rw [hcnt]
        exact hbrR'
      · obtain ⟨c, hrc, hmem⟩ := exists_child_of_root_mem_treeSide hT r hur
        have hcmem := (hcsMem c).mpr hrc
        obtain ⟨nd, hnd, hndV⟩ := List.mem_map.mp hcmem
        rw [← hndV] at hmem
        exact hass.2.2.1 nd hnd u hmem
    · have hpartSum := sum_children_treeSide_root hT r (hadj r).1 (hadj r).2
        (fun u ↦ 2 * G.graph.degree u + 1)
      have hclen : childNodes.length = G.graph.degree r := by
        rw [← adj_length_eq_degree hadj r]; simp [childNodes, childResults]
      have hstepMap := list_sum_map_one_add childNodes DPNode.vertex
        (fun c ↦ ∑ u ∈ treeSideFinset hT c r, (2 * G.graph.degree u + 1))
      rw [hmapVert] at hstepMap
      have hassCost : res.2 ≤
          (childNodes.map fun nd ↦
            1 + ∑ u ∈ treeSideFinset hT nd.vertex r, (2 * G.graph.degree u + 1)).sum :=
        hass.2.2.2.2
      rw [hstepMap] at hassCost
      have hsumEval :
          ∑ u : V, (2 * G.graph.degree u + 1) = 4 * G.graph.edgeFinset.card + Fintype.card V := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hhand, Finset.sum_const, Finset.card_univ,
          smul_eq_mul]
        ring
      omega
  have hcomplete (hf : rootBT.1 false false = false) (ht : rootBT.1 false true = false) :
      ¬ ∃ x : V → Bool, G.IsPSNE x := by
    rintro ⟨x, hx⟩
    have hchildTab : ∀ nd ∈ childNodes, nd.table (x r) (x nd.vertex) = true := by
      intro nd hnd
      obtain ⟨_, hndPar, hndVal⟩ := hcsVal nd hnd
      have hc := validNonRootNode_complete G hx hndVal
      rwa [hndPar] at hc
    have hbounds := countP_valid_bounds childNodes (x r) (fun nd ↦ x nd.vertex) hchildTab
    have hbrR : G.IsLocalBestResponse r (x r) (childNodes.countP (fun nd ↦ x nd.vertex)) := by
      have := hx.localBestResponse r
      rwa [investingNeighbors_root_eq G hcsNodup hcsMem x] at this
    have hspec := hbt.1 false (x r)
    have hfalse : rootBT.1 false (x r) = false := by
      cases hxr : x r
      · exact hf
      · exact ht
    have hnone : rootBT.2.1 false (x r) = none := by
      cases hw : rootBT.2.1 false (x r) with
      | none => rfl
      | some s =>
        have htrue : rootBT.1 false (x r) = true := hspec.1.mpr (by rw [hw]; rfl)
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
    have hcontra := hspec.2.2 hnone hbounds.1 _ hbounds.2.1 hbounds.2.2
    simp only [↓reduceIte, Nat.add_zero] at hcontra
    have htrue := (hbr r (x r) _).mpr hbrR
    rw [htrue] at hcontra
    exact Bool.noConfusion hcontra
  have hboundTransfer (steps : ℕ)
      (hlin : steps ≤ 18 * G.graph.edgeFinset.card + 5 * Fintype.card V) :
      steps ≤ 18 * (maxDegree G.graph * Fintype.card V + G.graph.edgeFinset.card + 1) ∧
      (2 ≤ Fintype.card V →
        steps ≤ 18 * (maxDegree G.graph * Fintype.card V + G.graph.edgeFinset.card)) := by
    constructor
    · by_cases h2 : 2 ≤ Fintype.card V
      · have hd := one_le_maxDegree_of_isTree hT h2
        have hmul : Fintype.card V ≤ maxDegree G.graph * Fintype.card V :=
          Nat.le_mul_of_pos_left _ hd
        omega
      · omega
    · intro h2
      have hd := one_le_maxDegree_of_isTree hT h2
      have hmul : Fintype.card V ≤ maxDegree G.graph * Fintype.card V :=
        Nat.le_mul_of_pos_left _ hd
      omega
  dsimp only
  unfold treePSNE
  rw [hdownUnfold]
  dsimp only
  split_ifs with hf ht
  · have ⟨hpsne, hupB⟩ := hupRoot false hf
    have hlin :
        (adj r).length + (childResults.map Prod.snd).sum + rootBT.2.2 +
          (treePSNEUpstream rootNode false false fun _ ↦ false).2 ≤
          18 * G.graph.edgeFinset.card + 5 * Fintype.card V := by
      omega
    have htr := hboundTransfer _ hlin
    exact ⟨fun x hx ↦ by injection hx with hx; exact hx ▸ hpsne,
      (fun h ↦ False.elim (by simp at h)), hlin, htr.1, htr.2⟩
  · have ⟨hpsne, hupB⟩ := hupRoot true ht
    have hlin :
        (adj r).length + (childResults.map Prod.snd).sum + rootBT.2.2 +
          (treePSNEUpstream rootNode false true fun _ ↦ false).2 ≤
          18 * G.graph.edgeFinset.card + 5 * Fintype.card V := by
      omega
    have htr := hboundTransfer _ hlin
    exact ⟨fun x hx ↦ by injection hx with hx; exact hx ▸ hpsne,
      (fun h ↦ False.elim (by simp at h)), hlin, htr.1, htr.2⟩
  · have hlin :
        (adj r).length + (childResults.map Prod.snd).sum + rootBT.2.2 ≤
          18 * G.graph.edgeFinset.card + 5 * Fintype.card V := by
      omega
    have htr := hboundTransfer _ hlin
    exact ⟨(fun _ hx ↦ False.elim (by simp at hx)),
      fun _ ↦ hcomplete (Bool.eq_false_iff.mpr hf) (Bool.eq_false_iff.mpr ht),
      hlin, htr.1, htr.2⟩

end TreePSNEProof

/-! ### Non-Degenerate Joint-Hypothesis Witness for Theorem 3.3 -/

/-- Concrete 4-vertex path tree `P₄` heterogeneous BNPG witnessing joint satisfiability of all
hypotheses of Theorem 3.3 (`treePSNE_spec`), with `treePSNE` computing a valid PSNE within the
`O(d_max * |V| + |E|)` step bound. -/
theorem treePSNE_nonvacuity :
    ∃ (G : BNPG (Fin 4)) (_ : DecidableRel G.graph.Adj) (adj : Fin 4 → List (Fin 4))
      (brCheck : Fin 4 → Bool → ℕ → Bool),
      G.graph.IsTree ∧
      IsAdjListRep G.graph adj ∧
      (∀ v a m, brCheck v a m = true ↔ G.IsLocalBestResponse v a m) ∧
      ∃ x : Fin 4 → Bool,
        (treePSNE 4 adj brCheck 0).1 = some x ∧
        G.IsPSNE x ∧
        (treePSNE 4 adj brCheck 0).2 ≤
          18 * (maxDegree G.graph * Fintype.card (Fin 4) + G.graph.edgeFinset.card) := by
  let extFn : Fin 4 → ℕ → ℝ := fun _ m ↦ if m = 0 then 0 else 2
  let costFn : Fin 4 → ℝ := fun _ ↦ 1
  let G : BNPG (Fin 4) :=
    { graph := SimpleGraph.pathGraph 4
      externality := extFn
      externality_mono := fun _ a b hab ↦ by
        simp only [extFn]
        split_ifs with h1 h2
        · exact le_rfl
        · norm_num
        · omega
        · exact le_rfl
      cost := costFn }
  let adj : Fin 4 → List (Fin 4) := fun v ↦
    match v with
    | ⟨0, _⟩ => [1]
    | ⟨1, _⟩ => [0, 2]
    | ⟨2, _⟩ => [1, 3]
    | ⟨3, _⟩ => [2]
  let brCheck : Fin 4 → Bool → ℕ → Bool := fun _ a m ↦
    if a then decide (m = 0) else decide (m ≠ 0)
  have hT : G.graph.IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  have hadj : IsAdjListRep G.graph adj := by
    intro u
    fin_cases u
    · refine ⟨by decide, fun v ↦ ?_⟩
      fin_cases v <;> simp [adj, G, SimpleGraph.pathGraph_adj]
    · refine ⟨by decide, fun v ↦ ?_⟩
      fin_cases v <;> simp [adj, G, SimpleGraph.pathGraph_adj]
    · refine ⟨by decide, fun v ↦ ?_⟩
      fin_cases v <;> simp [adj, G, SimpleGraph.pathGraph_adj]
    · refine ⟨by decide, fun v ↦ ?_⟩
      fin_cases v <;> simp [adj, G, SimpleGraph.pathGraph_adj]
  have hbr : ∀ v a m, brCheck v a m = true ↔ G.IsLocalBestResponse v a m := by
    intro v a m
    rw [G.isLocalBestResponse_iff_delta, G.deltaExternality_eq]
    cases a <;> cases m <;> simp [brCheck, G, extFn, costFn]
  have hspec := treePSNE_spec G (hT := hT) hadj hbr 0
  have hex : ∃ x : Fin 4 → Bool, G.IsPSNE x := by
    refine ⟨fun i ↦ decide (i = 0 ∨ i = 2), ?_⟩
    rw [G.isPSNE_iff_delta]
    intro i
    have hni : G.investingNeighbors (fun j : Fin 4 ↦ decide (j = 0 ∨ j = 2)) i =
        if i = 0 ∨ i = 2 then 0 else if i = 1 then 2 else 1 := by
      rw [BNPG.investingNeighbors_eq_sum]
      fin_cases i
      · change ∑ j ∈ G.graph.neighborFinset 0, (decide (j = 0 ∨ j = 2)).toNat = _
        have hN : G.graph.neighborFinset 0 = {1} := by
          ext j; fin_cases j <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
        rw [hN]; decide
      · change ∑ j ∈ G.graph.neighborFinset 1, (decide (j = 0 ∨ j = 2)).toNat = _
        have hN : G.graph.neighborFinset 1 = {0, 2} := by
          ext j; fin_cases j <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
        rw [hN]; decide
      · change ∑ j ∈ G.graph.neighborFinset 2, (decide (j = 0 ∨ j = 2)).toNat = _
        have hN : G.graph.neighborFinset 2 = {1, 3} := by
          ext j; fin_cases j <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
        rw [hN]; decide
      · change ∑ j ∈ G.graph.neighborFinset 3, (decide (j = 0 ∨ j = 2)).toNat = _
        have hN : G.graph.neighborFinset 3 = {2} := by
          ext j; fin_cases j <;> simp [G, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
        rw [hN]; decide
    rw [hni, G.deltaExternality_eq]
    fin_cases i <;> simp [G, extFn, costFn]
  cases hres : (treePSNE 4 adj brCheck 0).1 with
  | none =>
    exact False.elim (hspec.2.1 (by simpa [Fintype.card_fin] using hres) hex)
  | some x =>
    refine ⟨G, inferInstance, adj, brCheck, hT, hadj, hbr, x, hres, ?_, ?_⟩
    · exact hspec.1 x (by simpa [Fintype.card_fin] using hres)
    · exact hspec.2.2.2.2 (by simp)

end Papers.arxiv_1911_05788
