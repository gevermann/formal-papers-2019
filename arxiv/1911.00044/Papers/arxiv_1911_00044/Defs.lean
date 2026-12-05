module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Baier, Thomas Büchler, Enno Ohlebusch,
   Pascal Weber, "Edge minimization in de Bruijn graphs", arXiv:1911.00044,
   https://arxiv.org/abs/1911.00044. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Count
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Data.List.Lex
import CslibFrontier.Foundations.Data.List.SortedCount
import Mathlib.Data.List.Count

/-!
# Core Definitions for Edge Minimization in de Bruijn Graphs

This module defines the fundamental mathematical objects from Baier, Büchler, Ohlebusch, and Weber,
*Edge minimization in de Bruijn graphs* (`arXiv:1911.00044`):

* `IsNullTerminated`: standing assumption (Section 2) that a string `S` ends with a unique smallest
  EOF symbol `$`.
* `DirectedMultigraph`, `cyclicString`, `kmerSet`, `deBruijnGraph`: Definition 1
  (`def:debruijngraph`).
* `rtNodes`, `rtLevel`, `rtLevelsUpTo`, `rtLb`, `rtSize`, `rtRb`, `rtParent`, `rtChildren`,
  `rtHasSiblings`, `rtHasRightSibling`, `rtIsRightmostSibling`: the rotation-trie `RT(S)` of
  Definition 2 (`def:sufftrie`), built directly on
  `Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix`.
* `weinerTarget`, `IsWeinerLink`, `weinerChars`, `HasUniqueWeinerLink`: Weiner links of
  Definition 3 (`def:wlinks`).
* `IsFusibleEdge`, `edgeReducedDBG`, `reducedEdgeCount`: Definition 4 (`def:edgereduceddbg`).
* `IsOptimalOrder`: the de Bruijn graph edge minimization problem (Problem 1).
* `nodeWeight`: node weights `w_k(φ)` of Definition 5 (`def:weights`).

All indexing in Lean is 0-based (corresponding to 1-based indexing in `main.tex` via `i ↦ i + 1`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

section GeneralDefs

variable {α : Type*}

/-! ## Standing assumption: null-terminated strings -/

/-- A string `S` over a linearly ordered alphabet `α` is *null-terminated* if it is nonempty and
its last character (the EOF symbol `$`) is strictly smaller than every preceding character in `S`.
This formalizes the standing convention of Section 2 (`main.tex:193-195`). -/
def IsNullTerminated [LinearOrder α] (S : List α) : Prop :=
  ∃ hne : S ≠ [], ∀ i (hi : i < S.length - 1), S.getLast hne < S[i]'(by omega)

theorem isNullTerminated_iff [LinearOrder α] {S : List α} :
    IsNullTerminated S ↔
      ∃ hne : S ≠ [], ∀ i (hi : i < S.length - 1), S.getLast hne < S[i]'(by omega) :=
  Iff.rfl

theorem IsNullTerminated.ne_nil [LinearOrder α] {S : List α} (hS : IsNullTerminated S) :
    S ≠ [] :=
  hS.1

theorem IsNullTerminated.length_pos [LinearOrder α] {S : List α} (hS : IsNullTerminated S) :
    0 < S.length :=
  List.length_pos_of_ne_nil hS.ne_nil

theorem IsNullTerminated.getLast_lt [LinearOrder α] {S : List α} (hS : IsNullTerminated S)
    {i : ℕ} (hi : i < S.length - 1) :
    S.getLast hS.ne_nil < S[i]'(by omega) :=
  hS.2 i hi

theorem IsNullTerminated.getElem_ne_getLast [LinearOrder α] {S : List α}
    (hS : IsNullTerminated S) {i : ℕ} (hi : i < S.length - 1) :
    S[i]'(by omega) ≠ S.getLast hS.ne_nil :=
  (hS.getLast_lt hi).ne'

/-- For a null-terminated string, the EOF symbol occurs uniquely at the final position `n - 1`. -/
theorem IsNullTerminated.eq_sub_one_of_getElem_eq_getLast [LinearOrder α] {S : List α}
    (hS : IsNullTerminated S) {i : ℕ} (hi : i < S.length)
    (heq : S[i] = S.getLast hS.ne_nil) :
    i = S.length - 1 := by
  by_contra hne
  have hlt : i < S.length - 1 := by omega
  exact hS.getElem_ne_getLast hlt heq

/-- All `|S|` rotations of a null-terminated string are pairwise distinct. -/
theorem IsNullTerminated.rotate_injective [LinearOrder α] {S : List α}
    (hS : IsNullTerminated S) {i j : ℕ} (hi : i < S.length) (hj : j < S.length)
    (heq : S.rotate i = S.rotate j) :
    i = j := by
  have hpi : (S.rotate i)[S.length - 1 - i]'(by rw [List.length_rotate]; omega) =
      S.getLast hS.ne_nil := by
    rw [List.getElem_rotate, List.getLast_eq_getElem]
    congr 1
    have hsum : S.length - 1 - i + i = S.length - 1 := by omega
    rw [hsum, Nat.mod_eq_of_lt (by omega)]
  have hpj : (S.rotate j)[S.length - 1 - i]'(by rw [List.length_rotate]; omega) =
      S[(S.length - 1 - i + j) % S.length]'(Nat.mod_lt _ hS.length_pos) := by
    rw [List.getElem_rotate]
  have hval : S[(S.length - 1 - i + j) % S.length]'(Nat.mod_lt _ hS.length_pos) =
      S.getLast hS.ne_nil := by
    rw [← hpj, ← hpi]
    congr 1
    exact heq.symm
  have hmod := hS.eq_sub_one_of_getElem_eq_getLast (Nat.mod_lt _ hS.length_pos) hval
  by_cases hle : i ≤ j
  · have : (S.length - 1 - i + j) % S.length = S.length - 1 - i + j - S.length ∨
        (S.length - 1 - i + j) % S.length = S.length - 1 - i + j := by
      by_cases hlt : S.length - 1 - i + j < S.length
      · right; exact Nat.mod_eq_of_lt hlt
      · left
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : S.length - 1 - i + j < S.length := by omega
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega

/-! ## Directed multigraphs and de Bruijn graphs (Definition 1, `def:debruijngraph`) -/

/-- A finite directed multigraph on vertex type `V`, consisting of a finite vertex set and a finite
multiset of directed edges `(u, v)`. -/
@[ext]
structure DirectedMultigraph (V : Type*) where
  /-- The finite set of vertices. -/
  vertices : Finset V
  /-- The multiset of directed edges `(source, target)`. -/
  edges : Multiset (V × V)

/-- The string `Z_k(S) := S[1..n] S[1..k]` obtained by concatenating the `k`-mer prefix of `S` to
`S` itself (Definition 1, `main.tex:214`). -/
def cyclicString (S : List α) (k : ℕ) : List α :=
  S ++ S.take k

/-- The substring of `Z_k(S)` of length `len` starting at 0-based position `i`. -/
def cyclicSlice (S : List α) (k i len : ℕ) : List α :=
  ((cyclicString S k).drop i).take len

@[simp]
theorem length_cyclicString {S : List α} {k : ℕ} (hk : k ≤ S.length) :
    (cyclicString S k).length = S.length + k := by
  simp [cyclicString, List.length_take, Nat.min_eq_left hk]

/-- For `i + len ≤ |S| + k` with `k ≤ |S|`, `cyclicSlice S k i len` has length `len`. -/
theorem length_cyclicSlice {S : List α} {k i len : ℕ} (hk : k ≤ S.length)
    (hi : i + len ≤ S.length + k) :
    (cyclicSlice S k i len).length = len := by
  simp only [cyclicSlice, List.length_take, List.length_drop, length_cyclicString hk]
  omega

/-- Taking a `len`-mer at position `i < |S|` from `Z_k(S)` coincides with taking the `len`-prefix
of `S.rotate i`, whenever `len ≤ |S|` and `i + len ≤ |S| + k`. -/
theorem cyclicSlice_eq_take_rotate {S : List α} {k i len : ℕ}
    (hi : i < S.length) (hlen : len ≤ S.length) (hbound : i + len ≤ S.length + k)
    (hk : k ≤ S.length) :
    cyclicSlice S k i len = (S.rotate i).take len := by
  apply List.ext_getElem
  · rw [length_cyclicSlice hk hbound, List.length_take, List.length_rotate, Nat.min_eq_left hlen]
  · intro j hj1 _
    have hj : j < len := by
      rw [length_cyclicSlice hk hbound] at hj1
      exact hj1
    simp only [cyclicSlice, List.getElem_take, List.getElem_drop, List.getElem_rotate]
    simp only [cyclicString]
    by_cases hlt : i + j < S.length
    · rw [List.getElem_append_left hlt]
      congr 1
      rw [Nat.add_comm j i]
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by omega), List.getElem_take]
      congr 1
      have hmod : (j + i) % S.length = i + j - S.length := by
        rw [show j + i = (i + j - S.length) + S.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact hmod.symm

/-- The `k`-prefix of `cyclicSlice S k i (k + 1)` equals `(S.rotate i).take k` for all
`i < |S|` and `k ≤ |S|`. -/
theorem cyclicSlice_take_k {S : List α} {k i : ℕ} (hi : i < S.length) (hkn : k ≤ S.length) :
    (cyclicSlice S k i (k + 1)).take k = (S.rotate i).take k := by
  have h1 : (cyclicSlice S k i (k + 1)).take k = cyclicSlice S k i k := by
    simp only [cyclicSlice, List.take_take, Nat.min_eq_left (Nat.le_succ k)]
  rw [h1]
  exact cyclicSlice_eq_take_rotate hi hkn (by omega) hkn

/-- Dropping the first symbol of `cyclicSlice S k i (k + 1)` yields
`(S.rotate ((i + 1) % |S|)).take k` for all `i < |S|` and `k ≤ |S|`. -/
theorem cyclicSlice_drop_one {S : List α} {k i : ℕ} (hi : i < S.length) (hkn : k ≤ S.length) :
    (cyclicSlice S k i (k + 1)).drop 1 = (S.rotate ((i + 1) % S.length)).take k := by
  have hdrop : (cyclicSlice S k i (k + 1)).drop 1 = cyclicSlice S k (i + 1) k := by
    simp only [cyclicSlice, List.drop_take, List.drop_drop, Nat.add_sub_cancel]
  rw [hdrop]
  by_cases hlt : i + 1 < S.length
  · rw [Nat.mod_eq_of_lt hlt]
    exact cyclicSlice_eq_take_rotate hlt hkn (by omega) hkn
  · have heq : i + 1 = S.length := by omega
    rw [heq, Nat.mod_self, List.rotate_zero]
    simp [cyclicSlice, cyclicString]

/-- The list of `|S|` cyclic `(k + 1)`-mers of `Z_k(S)` at starting positions `0, …, |S| - 1`. -/
def cyclicKPlusOneMers (S : List α) (k : ℕ) : List (List α) :=
  (List.range S.length).map fun i => cyclicSlice S k i (k + 1)

/-- Equation lemma for `cyclicKPlusOneMers`. -/
theorem cyclicKPlusOneMers_eq (S : List α) (k : ℕ) :
    cyclicKPlusOneMers S k = (List.range S.length).map fun i => cyclicSlice S k i (k + 1) := by
  rfl

/-- The set `𝒦` of all `k`-mers of `Z_k(S)` (Definition 1, `main.tex:216-219`). -/
def kmerSet [DecidableEq α] (S : List α) (k : ℕ) : Finset (List α) :=
  ((List.range S.length).map fun i => cyclicSlice S k i k).toFinset

/-- The multiset `E` of directed edges `(x[1..k], x[2..k+1])` of the order-`k` de Bruijn graph
`G_k(S)` (Definition 1, `main.tex:220-224`). -/
def dbgEdges (S : List α) (k : ℕ) : Multiset (List α × List α) :=
  ((cyclicKPlusOneMers S k).map fun x => (x.take k, x.drop 1) : Multiset (List α × List α))

/-- The de Bruijn graph `G_k(S) = (𝒦, E)` of order `k` for a string `S`
(Definition 1, `def:debruijngraph`, `main.tex:211-225`). -/
def deBruijnGraph [DecidableEq α] (S : List α) (k : ℕ) : DirectedMultigraph (List α) where
  vertices := kmerSet S k
  edges := dbgEdges S k

@[simp]
theorem deBruijnGraph_vertices [DecidableEq α] (S : List α) (k : ℕ) :
    (deBruijnGraph S k).vertices = kmerSet S k := by rfl

@[simp]
theorem deBruijnGraph_edges [DecidableEq α] (S : List α) (k : ℕ) :
    (deBruijnGraph S k).edges = dbgEdges S k := by rfl

/-- Independent of the order `k`, each de Bruijn graph `G_k(S)` contains exactly `|S|` edges
counting multiplicity (`main.tex:227-229`). -/
theorem card_dbgEdges (S : List α) (k : ℕ) :
    (dbgEdges S k).card = S.length := by
  simp [dbgEdges, cyclicKPlusOneMers]

/-- For `1 ≤ k ≤ |S|`, the multiplicity of `(u, v)` in `G_k(S)` equals the number of occurrences
of a `(k + 1)`-mer `x` in `Z_k(S)` (at positions `0, …, |S| - 1`) with `x[0..k) = u` and
`x[1..k+1) = v`. -/
theorem count_dbgEdges_eq_count_kPlusOneMers [DecidableEq α] {S : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (x : List α) (hx : x.length = k + 1) :
    (dbgEdges S k).count (x.take k, x.drop 1) = (cyclicKPlusOneMers S k).count x := by
  rw [dbgEdges, Multiset.coe_count,
    @List.count_eq_countP _ instBEqOfDecidableEq,
    List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun y hy => ?_
  rw [cyclicKPlusOneMers, List.mem_map] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  rw [List.mem_range] at hi
  have hy_len : (cyclicSlice S k i (k + 1)).length = k + 1 :=
    length_cyclicSlice hkn (by omega)
  simp only [Function.comp_def, @beq_iff_eq _ instBEqOfDecidableEq, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨htake, hdrop⟩
    apply List.ext_getElem (hy_len.trans hx.symm)
    intro j hj1 hj2
    by_cases hj : j < k
    · have h1 := congrArg (fun l => l[j]?) htake
      simp only [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2] at h1
      exact Option.some.inj h1
    · have h1 := congrArg (fun l => l[j - 1]?) hdrop
      rw [List.getElem?_drop, List.getElem?_drop, show 1 + (j - 1) = j by omega,
        List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h1
      exact Option.some.inj h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-! ## Edge-reduced de Bruijn graphs and the edge minimization problem
    (Definition 4, `def:edgereduceddbg`, and Problem 1) -/

/-- The finite set of distinct successors of vertex `x` in a directed multigraph `G`. -/
def DirectedMultigraph.successors {V : Type*} [DecidableEq V]
    (G : DirectedMultigraph V) (x : V) : Finset V :=
  (G.edges.toFinset.filter fun e => e.1 = x).image Prod.snd

/-- The finite set of distinct predecessors of vertex `y` in a directed multigraph `G`. -/
def DirectedMultigraph.predecessors {V : Type*} [DecidableEq V]
    (G : DirectedMultigraph V) (y : V) : Finset V :=
  (G.edges.toFinset.filter fun e => e.2 = y).image Prod.fst

theorem DirectedMultigraph.mem_successors {V : Type*} [DecidableEq V]
    {G : DirectedMultigraph V} {x y : V} :
    y ∈ G.successors x ↔ (x, y) ∈ G.edges := by
  simp only [successors, Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, ha⟩, hb⟩ => by subst ha; subst hb; exact hab,
    fun h => ⟨x, y, ⟨h, rfl⟩, rfl⟩⟩

theorem DirectedMultigraph.mem_predecessors {V : Type*} [DecidableEq V]
    {G : DirectedMultigraph V} {x y : V} :
    x ∈ G.predecessors y ↔ (x, y) ∈ G.edges := by
  simp only [predecessors, Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, hb⟩, ha⟩ => by subst ha; subst hb; exact hab,
    fun h => ⟨x, y, ⟨h, rfl⟩, rfl⟩⟩

/-- An edge `(x, y)` in a directed multigraph `G` is *fusible* if `(x, y) ∈ G.edges`, `y` is the
only successor of `x`, and `x` is the only predecessor of `y`
(Definition 4, `def:edgereduceddbg`, `main.tex:319`). -/
def DirectedMultigraph.IsFusibleEdge {V : Type*} [DecidableEq V]
    (G : DirectedMultigraph V) (x y : V) : Prop :=
  (x, y) ∈ G.edges ∧ G.successors x = {y} ∧ G.predecessors y = {x}

theorem DirectedMultigraph.isFusibleEdge_iff_eq {V : Type*} [DecidableEq V]
    {G : DirectedMultigraph V} {x y : V} :
    G.IsFusibleEdge x y ↔ (x, y) ∈ G.edges ∧ G.successors x = {y} ∧ G.predecessors y = {x} :=
  Iff.rfl

instance DirectedMultigraph.instDecidableIsFusibleEdge {V : Type*} [DecidableEq V]
    (G : DirectedMultigraph V) (x y : V) : Decidable (G.IsFusibleEdge x y) :=
  decidable_of_iff' _ G.isFusibleEdge_iff_eq

theorem DirectedMultigraph.isFusibleEdge_iff {V : Type*} [DecidableEq V]
    {G : DirectedMultigraph V} {x y : V} :
    G.IsFusibleEdge x y ↔
      (x, y) ∈ G.edges ∧
      (∀ z, (x, z) ∈ G.edges → z = y) ∧
      (∀ z, (z, y) ∈ G.edges → z = x) := by
  simp only [IsFusibleEdge, Finset.ext_iff, Finset.mem_singleton, mem_successors, mem_predecessors]
  constructor
  · rintro ⟨hxy, hs, hp⟩
    exact ⟨hxy, fun z hz => (hs z).mp hz, fun z hz => (hp z).mp hz⟩
  · rintro ⟨hxy, hs, hp⟩
    exact ⟨hxy, fun z => ⟨hs z, fun h => h ▸ hxy⟩, fun z => ⟨hp z, fun h => h ▸ hxy⟩⟩

/-- The edge-reduced multiset `Ẽ` obtained by decreasing the multiplicity of every fusible edge
to `1` while keeping non-fusible edges at their original multiplicity
(Definition 4, `main.tex:321-325`). -/
def DirectedMultigraph.edgeReducedEdges {V : Type*} [DecidableEq V]
    (G : DirectedMultigraph V) : Multiset (V × V) :=
  G.edges.toFinset.val.bind fun e =>
    Multiset.replicate (if G.IsFusibleEdge e.1 e.2 then 1 else G.edges.count e) e

/-- The edge-reduced de Bruijn graph `G̃_k(S) = (𝒦, Ẽ)` (Definition 4, `def:edgereduceddbg`). -/
def edgeReducedDBG [DecidableEq α] (S : List α) (k : ℕ) : DirectedMultigraph (List α) where
  vertices := kmerSet S k
  edges := (deBruijnGraph S k).edgeReducedEdges

/-- The number of edges `m_k = ∑_{(x,y)^m ∈ Ẽ} m` in the edge-reduced de Bruijn graph
`G̃_k(S)` (Problem 1 and Lemma 3). -/
def reducedEdgeCount [DecidableEq α] (S : List α) (k : ℕ) : ℕ :=
  (edgeReducedDBG S k).edges.card

theorem card_edgeReducedEdges {V : Type*} [DecidableEq V] (G : DirectedMultigraph V) :
    G.edgeReducedEdges.card =
      ∑ e ∈ G.edges.toFinset, if G.IsFusibleEdge e.1 e.2 then 1 else G.edges.count e := by
  rw [DirectedMultigraph.edgeReducedEdges, Multiset.card_bind]
  simp only [Finset.sum_eq_multiset_sum, Function.comp_def, Multiset.card_replicate]

/-- Alternative sum formula: `m_k` is the sum over distinct edges `e ∈ E` of `1` (if fusible) or
`E.count e` (otherwise). -/
theorem reducedEdgeCount_eq_sum [DecidableEq α] (S : List α) (k : ℕ) :
    reducedEdgeCount S k =
      ∑ e ∈ (deBruijnGraph S k).edges.toFinset,
        if (deBruijnGraph S k).IsFusibleEdge e.1 e.2 then 1
        else (deBruijnGraph S k).edges.count e :=
  card_edgeReducedEdges (deBruijnGraph S k)

/-- **Problem 1 (de Bruijn graph edge minimization problem, `main.tex:333-341`)**:
`k` is an optimal order for `S` if `1 ≤ k ≤ |S|` and `m_k ≤ m_{k'}` for every `1 ≤ k' ≤ |S|`. -/
def IsOptimalOrder [DecidableEq α] (S : List α) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ S.length ∧ ∀ k', 1 ≤ k' → k' ≤ S.length →
    reducedEdgeCount S k ≤ reducedEdgeCount S k'

theorem isOptimalOrder_iff [DecidableEq α] {S : List α} {k : ℕ} :
    IsOptimalOrder S k ↔
      1 ≤ k ∧ k ≤ S.length ∧ ∀ k', 1 ≤ k' → k' ≤ S.length →
        reducedEdgeCount S k ≤ reducedEdgeCount S k' :=
  Iff.rfl

/-! ## Rotation-trie `RT(S)` (Definition 2, `def:sufftrie`) -/

variable [LinearOrder α]

/-- The set `RT_k(S)` of nodes at level `k` in the rotation-trie `RT(S)`, identified with their
length-`k` path labels (prefixes of rotations of `S`) (Definition 2, `main.tex:243-244`). -/
def rtLevel (S : List α) (k : ℕ) : Finset (List α) :=
  ((bwtMatrix S).map (·.take k)).toFinset

/-- The set `RT_{≤ k}(S)` of nodes at levels `1` to `k` in `RT(S)`
(Definition 2, `main.tex:244`). -/
def rtLevelsUpTo (S : List α) (k : ℕ) : Finset (List α) :=
  (Finset.Icc 1 k).biUnion (rtLevel S)

/-- The set of all nodes (levels `0` to `|S|`) of the rotation-trie `RT(S)`
(Definition 2, `def:sufftrie`). -/
def rtNodes (S : List α) : Finset (List α) :=
  (Finset.range (S.length + 1)).biUnion (rtLevel S)

/-- The parent label of a non-root node in `RT(S)` (dropping the final character). -/
def rtParent (u : List α) : List α :=
  u.dropLast

/-- The children of a node `u` in `RT(S)`: nodes at level `|u| + 1` having `u` as a prefix. -/
def rtChildren (S : List α) (u : List α) : Finset (List α) :=
  (rtLevel S (u.length + 1)).filter fun v => u <+: v

/-- The 0-based lexicographic rank `lb(φ)` of the leftmost leaf in the subtree of node `u`
(Definition 2, `main.tex:241-243`). -/
def rtLb (S : List α) (u : List α) : ℕ :=
  (bwtMatrix S).countP fun r => decide (r.take u.length < u)

/-- The number of leaves `|φ|` in the subtree rooted at node `u`
(Definition 2, `main.tex:242-243`). -/
def rtSize (S : List α) (u : List α) : ℕ :=
  (bwtMatrix S).countP fun r => decide (r.take u.length = u)

/-- The 0-based lexicographic rank `rb(φ)` of the rightmost leaf in the subtree of node `u`,
satisfying `rb(φ) - lb(φ) + 1 = |φ|` for every node `u ∈ rtNodes S`
(Definition 2, `main.tex:241-243`). -/
def rtRb (S : List α) (u : List α) : ℕ :=
  rtLb S u + rtSize S u - 1

/-- Node `u` has at least one sibling in `RT(S)` (its parent has at least 2 children). -/
def rtHasSiblings (S : List α) (u : List α) : Prop :=
  1 < (rtChildren S (rtParent u)).card

theorem rtHasSiblings_iff (S : List α) (u : List α) :
    rtHasSiblings S u ↔ 1 < (rtChildren S (rtParent u)).card :=
  Iff.rfl

instance instDecidableRtHasSiblings (S : List α) (u : List α) :
    Decidable (rtHasSiblings S u) :=
  decidable_of_iff' _ (rtHasSiblings_iff S u)

/-- Node `u` has a lexicographically strictly larger sibling in `RT(S)`. -/
def rtHasRightSibling (S : List α) (u : List α) : Prop :=
  ∃ v ∈ rtChildren S (rtParent u), u < v

theorem rtHasRightSibling_iff (S : List α) (u : List α) :
    rtHasRightSibling S u ↔ ∃ v ∈ rtChildren S (rtParent u), u < v :=
  Iff.rfl

instance instDecidableRtHasRightSibling (S : List α) (u : List α) :
    Decidable (rtHasRightSibling S u) :=
  decidable_of_iff' _ (rtHasRightSibling_iff S u)

/-- Node `u` is the rightmost child of its parent in `RT(S)` (no strictly larger sibling). -/
def rtIsRightmostSibling (S : List α) (u : List α) : Prop :=
  ∀ v ∈ rtChildren S (rtParent u), v ≤ u

theorem rtIsRightmostSibling_iff (S : List α) (u : List α) :
    rtIsRightmostSibling S u ↔ ∀ v ∈ rtChildren S (rtParent u), v ≤ u :=
  Iff.rfl

instance instDecidableRtIsRightmostSibling (S : List α) (u : List α) :
    Decidable (rtIsRightmostSibling S u) :=
  decidable_of_iff' _ (rtIsRightmostSibling_iff S u)

/-! ## Weiner links (Definition 3, `def:wlinks`) and node weights (Definition 5, `def:weights`) -/

/-- The target label of a Weiner link from node `u` labeled with character `c`:
`c :: u` if `|u| < |S|`, and `c :: u[0..|S|-2]` if `|u| = |S|`
(Definition 3, `main.tex:262-263`). -/
def weinerTarget (S : List α) (u : List α) (c : α) : List α :=
  if u.length < S.length then c :: u else c :: u.dropLast

/-- `(u, v, c)` is a Weiner link in `RT(S)` (Definition 3, `def:wlinks`, `main.tex:256-267`). -/
def IsWeinerLink (S : List α) (u v : List α) (c : α) : Prop :=
  u ∈ rtNodes S ∧ v ∈ rtNodes S ∧ v = weinerTarget S u c

/-- The finite set of characters `c` labeling an outgoing Weiner link from node `u` in `RT(S)`. -/
def weinerChars (S : List α) (u : List α) : Finset α :=
  ((bwtLast S).toFinset).filter fun c => weinerTarget S u c ∈ rtNodes S

/-- Node `u` has a unique Weiner link in `RT(S)` (Definition 3, `main.tex:265-266`). -/
def HasUniqueWeinerLink (S : List α) (u : List α) : Prop :=
  (weinerChars S u).card = 1

theorem hasUniqueWeinerLink_iff (S : List α) (u : List α) :
    HasUniqueWeinerLink S u ↔ (weinerChars S u).card = 1 :=
  Iff.rfl

instance instDecidableHasUniqueWeinerLink (S : List α) (u : List α) :
    Decidable (HasUniqueWeinerLink S u) :=
  decidable_of_iff' _ (hasUniqueWeinerLink_iff S u)

/-- The weight `w_k(φ)` of a node `φ` in `RT(S)` (Definition 5, `def:weights`, `main.tex:505-514`):
`1` if `φ` has a unique Weiner link `(φ, ψ, c)` and `ψ` has no siblings; `|φ|` otherwise. -/
def nodeWeight (S : List α) (u : List α) : ℕ :=
  if ∃ c ∈ weinerChars S u,
      (weinerChars S u).card = 1 ∧ ¬ rtHasSiblings S (weinerTarget S u c) then
    1
  else
    rtSize S u

/-! ## Semantic API lemmas for `Defs` -/

end GeneralDefs

section OrderFreeAPI

variable {α : Type*}

theorem mem_kmerSet_iff [DecidableEq α] {S : List α} {k : ℕ} {u : List α} :
    u ∈ kmerSet S k ↔ ∃ i < S.length, cyclicSlice S k i k = u := by
  simp [kmerSet]

theorem mem_cyclicKPlusOneMers_iff {S : List α} {k : ℕ} {x : List α} :
    x ∈ cyclicKPlusOneMers S k ↔ ∃ i < S.length, cyclicSlice S k i (k + 1) = x := by
  simp [cyclicKPlusOneMers]

theorem mem_dbgEdges_iff {S : List α} {k : ℕ} {e : List α × List α} :
    e ∈ dbgEdges S k ↔
      ∃ i < S.length,
        ((cyclicSlice S k i (k + 1)).take k, (cyclicSlice S k i (k + 1)).drop 1) = e := by
  simp [dbgEdges, cyclicKPlusOneMers]

@[simp]
theorem edgeReducedDBG_vertices [DecidableEq α] (S : List α) (k : ℕ) :
    (edgeReducedDBG S k).vertices = kmerSet S k := by rfl

@[simp]
theorem edgeReducedDBG_edges [DecidableEq α] (S : List α) (k : ℕ) :
    (edgeReducedDBG S k).edges = (deBruijnGraph S k).edgeReducedEdges := by rfl

theorem cyclicSlice_drop_one_eq_take_rotate {S : List α} {k i : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (hi : i < S.length) :
    (cyclicSlice S k i (k + 1)).drop 1 = (S.rotate ((i + 1) % S.length)).take k := by
  have hlen_l : ((cyclicSlice S k i (k + 1)).drop 1).length = k := by
    rw [List.length_drop, length_cyclicSlice hkn (by omega)]; omega
  have hlen_r : ((S.rotate ((i + 1) % S.length)).take k).length = k := by
    rw [List.length_take, List.length_rotate, Nat.min_eq_left hkn]
  apply List.ext_getElem (hlen_l.trans hlen_r.symm)
  intro j hj1 _
  have hj : j < k := by omega
  simp only [cyclicSlice, List.getElem_drop, List.getElem_take, List.getElem_rotate, cyclicString]
  by_cases hlt : i + (1 + j) < S.length
  · rw [List.getElem_append_left hlt]
    congr 1
    have hmod : (j + (i + 1) % S.length) % S.length = i + (1 + j) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (i + 1) = i + (1 + j) by omega,
        Nat.mod_eq_of_lt hlt]
    exact hmod.symm
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    congr 1
    have hmod : (j + (i + 1) % S.length) % S.length = i + (1 + j) - S.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j + (i + 1) = (i + (1 + j) - S.length) + S.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hmod.symm

theorem cyclicPermutations_eq_map_rotate {S : List α} (hS : S ≠ []) :
    S.cyclicPermutations = (List.range S.length).map (S.rotate ·) := by
  apply List.ext_getElem
  · rw [List.length_cyclicPermutations_of_ne_nil S hS, List.length_map, List.length_range]
  · intro i hi1 _
    rw [List.getElem_cyclicPermutations, List.getElem_map, List.getElem_range]

theorem rtParent_take_succ {r : List α} {k : ℕ} (hk : k + 1 ≤ r.length) :
    rtParent (r.take (k + 1)) = r.take k := by
  rw [rtParent, List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

theorem take_eq_rtParent_of_length_succ {u : List α} {k : ℕ} (hu : u.length = k + 1) :
    u.take k = rtParent u := by
  rw [rtParent, List.dropLast_eq_take, hu, Nat.add_sub_cancel]

theorem rtParent_prefix (u : List α) : rtParent u <+: u :=
  List.dropLast_prefix u

theorem length_rtParent (u : List α) : (rtParent u).length = u.length - 1 :=
  List.length_dropLast

theorem rtParent_append_singleton (u : List α) (a : α) : rtParent (u ++ [a]) = u := by
  simp [rtParent]

theorem rtParent_cons_of_ne_nil (c : α) {u : List α} (hu : u ≠ []) :
    rtParent (c :: u) = c :: rtParent u := by
  cases u with
  | nil => contradiction
  | cons a t => simp [rtParent]

theorem head?_rtParent_cons (c : α) {u : List α} (hu : u ≠ []) :
    (rtParent (c :: u)).head? = some c := by
  rw [rtParent_cons_of_ne_nil c hu, List.head?_cons]

theorem weinerTarget_of_lt {S : List α} {u : List α} (hu : u.length < S.length) (c : α) :
    weinerTarget S u c = c :: u := by
  simp [weinerTarget, hu]

theorem weinerTarget_of_eq {S : List α} {u : List α} (hu : u.length = S.length) (c : α) :
    weinerTarget S u c = c :: u.dropLast := by
  simp [weinerTarget, hu]

end OrderFreeAPI

section OrderedAPI

variable {α : Type*} [LinearOrder α]

theorem mem_rtLevel_iff {S : List α} {k : ℕ} {u : List α} :
    u ∈ rtLevel S k ↔ ∃ r ∈ bwtMatrix S, r.take k = u := by
  simp [rtLevel]

theorem length_of_mem_rtLevel {S : List α} {k : ℕ} {u : List α}
    (hk : k ≤ S.length) (hu : u ∈ rtLevel S k) :
    u.length = k := by
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
  rw [List.length_take, length_of_mem_bwtMatrix hr, Nat.min_eq_left hk]

theorem mem_rtLevelsUpTo_iff {S : List α} {k : ℕ} {u : List α} :
    u ∈ rtLevelsUpTo S k ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ u ∈ rtLevel S j := by
  simp [rtLevelsUpTo, and_assoc]

theorem mem_rtNodes_iff {S : List α} {u : List α} :
    u ∈ rtNodes S ↔ ∃ k ≤ S.length, u ∈ rtLevel S k := by
  simp [rtNodes, Nat.lt_succ_iff]

theorem mem_rtNodes_iff_isPrefix {S : List α} {u : List α} :
    u ∈ rtNodes S ↔ ∃ r ∈ bwtMatrix S, u <+: r := by
  rw [mem_rtNodes_iff]
  constructor
  · rintro ⟨k, _, hu⟩
    obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
    exact ⟨r, hr, List.take_prefix k r⟩
  · rintro ⟨r, hr, hpre⟩
    refine ⟨u.length, ?_, mem_rtLevel_iff.mpr ⟨r, hr, ?_⟩⟩
    · rw [← length_of_mem_bwtMatrix hr]
      exact hpre.length_le
    · obtain ⟨t, rfl⟩ := hpre
      simp

theorem mem_rtLevel_of_mem_rtNodes {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    u ∈ rtLevel S u.length := by
  obtain ⟨r, hr, hpre⟩ := mem_rtNodes_iff_isPrefix.mp hu
  obtain ⟨t, rfl⟩ := hpre
  exact mem_rtLevel_iff.mpr ⟨u ++ t, hr, by simp⟩

theorem length_le_of_mem_rtNodes {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    u.length ≤ S.length := by
  obtain ⟨r, hr, hpre⟩ := mem_rtNodes_iff_isPrefix.mp hu
  rw [← length_of_mem_bwtMatrix hr]
  exact hpre.length_le

theorem rtParent_mem_rtLevel {S : List α} {k : ℕ} {u : List α}
    (hk : k + 1 ≤ S.length) (hu : u ∈ rtLevel S (k + 1)) :
    rtParent u ∈ rtLevel S k := by
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
  have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
  refine mem_rtLevel_iff.mpr ⟨r, hr, ?_⟩
  rw [rtParent, List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

theorem mem_rtChildren_iff {S : List α} {u v : List α} :
    v ∈ rtChildren S u ↔ v ∈ rtLevel S (u.length + 1) ∧ u <+: v := by
  simp [rtChildren]

/-- Every node in `RT(S)` has at least one leaf in its subtree (`|φ| ≥ 1`). -/
theorem rtSize_pos {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    0 < rtSize S u := by
  obtain ⟨r, hr, hpre⟩ := mem_rtNodes_iff_isPrefix.mp hu
  rw [rtSize, List.countP_pos_iff]
  refine ⟨r, hr, ?_⟩
  obtain ⟨t, rfl⟩ := hpre
  simp

theorem rtRb_add_one {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    rtRb S u + 1 = rtLb S u + rtSize S u := by
  have hpos := rtSize_pos hu
  rw [rtRb]
  omega

theorem rtLb_le_rtRb {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    rtLb S u ≤ rtRb S u := by
  have hpos := rtSize_pos hu
  rw [rtRb]
  omega

theorem rtSize_eq_rtRb_sub_rtLb_add_one {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    rtSize S u = rtRb S u - rtLb S u + 1 := by
  have h1 := rtRb_add_one hu
  have h2 := rtLb_le_rtRb hu
  omega

/-- The rows of `bwtMatrix S` having `u` as a prefix form the exact contiguous slice
`[rtLb S u, rtLb S u + rtSize S u)` of `bwtMatrix S`. -/
theorem filter_take_eq_bwtMatrix (S : List α) (u : List α) :
    (bwtMatrix S).filter (fun r => decide (r.take u.length = u)) =
      ((bwtMatrix S).drop (rtLb S u)).take (rtSize S u) := by
  have hpw : (bwtMatrix S).Pairwise (fun r₁ r₂ => r₁.take u.length ≤ r₂.take u.length) :=
    (pairwise_bwtMatrix S).imp fun h => List.take_le_take_of_le h u.length
  have h := List.Pairwise.filter_key_eq (fun r : List α => r.take u.length) u hpw
  rw [rtLb, rtSize]
  convert h using 2
  · funext r; exact decide_eq_decide.mpr Iff.rfl
  · congr 1; funext r; exact decide_eq_decide.mpr Iff.rfl
  · congr 2; funext r; exact decide_eq_decide.mpr Iff.rfl

/-- The interval `[rtLb S u, rtRb S u]` lies inside `[0, (bwtMatrix S).length)`. -/
theorem rtLb_add_rtSize_le_length_bwtMatrix (S : List α) (u : List α) :
    rtLb S u + rtSize S u ≤ (bwtMatrix S).length := by
  have hle : ∀ L : List (List α),
      L.countP (fun r => decide (r.take u.length < u)) +
      L.countP (fun r => decide (r.take u.length = u)) ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons, List.length_cons]
      rcases lt_trichotomy (a.take u.length) u with h | h | h
      · simp [h, h.ne]; omega
      · simp [h]; omega
      · simp [not_lt_of_gt h, h.ne']; omega
  exact hle (bwtMatrix S)

theorem rtRb_lt_length_bwtMatrix {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    rtRb S u < (bwtMatrix S).length := by
  have h1 := rtRb_add_one hu
  have h2 := rtLb_add_rtSize_le_length_bwtMatrix S u
  omega

/-- Row `r` of `bwtMatrix S` starts with `u` iff `rtLb S u ≤ r ≤ rtRb S u`. -/
theorem take_getElem_bwtMatrix_eq_iff {S : List α} {u : List α} (hu : u ∈ rtNodes S)
    {r : ℕ} (hr : r < (bwtMatrix S).length) :
    (bwtMatrix S)[r].take u.length = u ↔ rtLb S u ≤ r ∧ r ≤ rtRb S u := by
  have hpw : (bwtMatrix S).Pairwise (fun r₁ r₂ => r₁.take u.length ≤ r₂.take u.length) :=
    (pairwise_bwtMatrix S).imp fun h => List.take_le_take_of_le h u.length
  have hfilt := filter_take_eq_bwtMatrix S u
  have hbound := rtLb_add_rtSize_le_length_bwtMatrix S u
  have hrb := rtRb_add_one hu
  constructor
  · intro heq
    have hge_lb : rtLb S u ≤ r := by
      have htake_eq : (bwtMatrix S).countP (fun x => decide (x.take u.length < u)) =
          ((bwtMatrix S).take r).countP (fun x => decide (x.take u.length < u)) := by
        conv_lhs => rw [← List.take_append_drop r (bwtMatrix S), List.countP_append]
        have hzero : ((bwtMatrix S).drop r).countP (fun x => decide (x.take u.length < u)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          rw [List.mem_iff_getElem] at hx
          obtain ⟨t, ht, rfl⟩ := hx
          rw [List.getElem_drop]
          simp only [decide_eq_true_eq]
          have hrt : r + t < (bwtMatrix S).length := by
            rw [List.length_drop] at ht; omega
          rcases eq_or_lt_of_le (Nat.le_add_right r t) with h0 | hlt'
          · have : t = 0 := by omega
            subst this; simp [heq]
          · have := List.pairwise_iff_getElem.mp hpw r (r + t) hr hrt hlt'
            rw [heq] at this
            exact not_lt_of_ge this
        omega
      calc rtLb S u = ((bwtMatrix S).take r).countP (fun x => decide (x.take u.length < u)) :=
              htake_eq
        _ ≤ ((bwtMatrix S).take r).length := List.countP_le_length
        _ = r := List.length_take_of_le hr.le
    have hle_rb : r ≤ rtRb S u := by
      have hdrop_eq : (bwtMatrix S).countP (fun x => decide (x.take u.length ≤ u)) ≥ r + 1 := by
        have htake_le : ((bwtMatrix S).take (r + 1)).countP
            (fun x => decide (x.take u.length ≤ u)) = r + 1 := by
          rw [List.countP_eq_length.mpr, List.length_take_of_le (by omega)]
          intro x hx
          rw [List.mem_iff_getElem] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          rw [List.length_take_of_le (by omega)] at hj
          rw [List.getElem_take]
          simp only [decide_eq_true_eq]
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjr
          · exact heq.le
          · have := List.pairwise_iff_getElem.mp hpw j r (by omega) hr hjr
            rwa [heq] at this
        calc r + 1 = ((bwtMatrix S).take (r + 1)).countP
              (fun x => decide (x.take u.length ≤ u)) := htake_le.symm
          _ ≤ (bwtMatrix S).countP (fun x => decide (x.take u.length ≤ u)) := by
              conv_rhs => rw [← List.take_append_drop (r + 1) (bwtMatrix S), List.countP_append]
              omega
      have hsplit : (bwtMatrix S).countP (fun x => decide (x.take u.length ≤ u)) =
          rtLb S u + rtSize S u := by
        rw [rtLb, rtSize]
        clear * -
        induction (bwtMatrix S) with
        | nil => simp
        | cons a l ih =>
          simp only [List.countP_cons]
          rcases lt_trichotomy (a.take u.length) u with h | h | h
          · simp [h, h.le, h.ne]; omega
          · simp [h]; omega
          · simp [not_le_of_gt h, not_lt_of_gt h, h.ne']; omega
      omega
    exact ⟨hge_lb, hle_rb⟩
  · rintro ⟨hlb, hrb_le⟩
    have hmem : (bwtMatrix S)[r] ∈ ((bwtMatrix S).drop (rtLb S u)).take (rtSize S u) := by
      rw [List.mem_iff_getElem]
      refine ⟨r - rtLb S u, ?_, ?_⟩
      · rw [List.length_take, List.length_drop]
        omega
      · rw [List.getElem_take, List.getElem_drop]
        congr 1
        omega
    rw [← hfilt, List.mem_filter] at hmem
    simpa using hmem.2

theorem isWeinerLink_iff {S : List α} {u v : List α} {c : α} :
    IsWeinerLink S u v c ↔ u ∈ rtNodes S ∧ v ∈ rtNodes S ∧ v = weinerTarget S u c :=
  Iff.rfl

theorem mem_weinerChars_iff {S : List α} {u : List α} {c : α} :
    c ∈ weinerChars S u ↔ c ∈ bwtLast S ∧ weinerTarget S u c ∈ rtNodes S := by
  simp [weinerChars]

theorem nodeWeight_eq_one_of_unique {S : List α} {u : List α} {c : α}
    (hc : c ∈ weinerChars S u) (huniq : HasUniqueWeinerLink S u)
    (hnosib : ¬ rtHasSiblings S (weinerTarget S u c)) :
    nodeWeight S u = 1 := by
  rw [nodeWeight]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨c, hc, huniq, hnosib⟩ h

theorem nodeWeight_eq_rtSize_of_not {S : List α} {u : List α}
    (h : ¬ ∃ c ∈ weinerChars S u,
      HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)) :
    nodeWeight S u = rtSize S u := by
  rw [nodeWeight]
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

theorem rtSize_eq_countP_bwtMatrix (S : List α) (u : List α) :
    rtSize S u = (bwtMatrix S).countP (fun r => decide (r.take u.length = u)) := by
  rfl

theorem card_dbgEdges_filter_snd {S : List α} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ S.length)
    (y : List α) :
    ((dbgEdges S k).filter fun e => e.2 = y).card =
      ((List.range S.length).map fun i => (S.rotate ((i + 1) % S.length)).take k).countP
        (fun u => decide (u = y)) := by
  rw [dbgEdges, Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter,
    cyclicKPlusOneMers, List.map_map, List.countP_map, List.countP_map]
  refine List.countP_congr fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp_def]
  rw [cyclicSlice_drop_one_eq_take_rotate hk1 hkn hi]

theorem count_cyclicKPlusOneMers_eq_rtSize {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {z : List α} (hz : z.length = k + 1) :
    (cyclicKPlusOneMers S k).count z = rtSize S z := by
  rw [cyclicKPlusOneMers, rtSize, hz]
  have hperm := bwtMatrix_perm S
  rw [hperm.countP_eq, cyclicPermutations_eq_map_rotate hS.ne_nil,
    List.count_eq_countP, List.countP_map, List.countP_map]
  refine List.countP_congr fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp_def, beq_iff_eq, decide_eq_true_eq]
  rw [cyclicSlice_eq_take_rotate hi (by omega) (by omega) (by omega)]

end OrderedAPI

end Papers.arxiv_1911_00044
