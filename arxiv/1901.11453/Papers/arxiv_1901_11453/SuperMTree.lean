module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg P. Bachmann, "The SuperM-Tree:
   Indexing metric spaces with sized objects", arXiv:1901.11453,
   https://arxiv.org/abs/1901.11453. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_11453.MetricSubsetSpace
import Mathlib.Tactic.Linarith

/-!
# The SuperM-Tree Data Structure and Range Query Pruning (Sections 3.1–3.2)

This module formalizes Sections 3.1 and 3.2 (`main.tex:438-525`) of Jörg P. Bachmann,
*"The SuperM-Tree: Indexing metric spaces with sized objects"* (`arXiv:1901.11453`), including
node structure, tree invariants, Lemma 7 (`lem:prunetriangle`), Lemma 8 (`lem:prunetriangle2`),
and Algorithm 1 (`alg:ennquery`) range-query soundness and completeness.

## Main definitions

* `Papers.arxiv_1901_11453.LeafEntry` and `Papers.arxiv_1901_11453.RoutingEntry`:
  Leaf entries `(O_j, d(P(O_j), O_j))` and internal routing entries
  `(O_r, r(O_r), d(P(O_r), O_r), T(O_r))` (`main.tex:457-464`).
* `Papers.arxiv_1901_11453.SuperMTree`: Inductive representation of SuperM-Tree nodes.
* `Papers.arxiv_1901_11453.SuperMTree.objects`: List of all indexed leaf objects in a tree.
* `Papers.arxiv_1901_11453.SuperMTree.IsValid` and
  `Papers.arxiv_1901_11453.SuperMTree.IsBalanced`: Structural invariants (covering radii,
  pathwise preorder monotonicity, stored parent distances, and uniform leaf depth).
* `Papers.arxiv_1901_11453.SuperMTree.rangeQuery`: Algorithm 1 (`alg:ennquery`,
  `main.tex:475-497`) implementing size pruning, Lemma 8 parent-distance pruning, and Lemma 7
  routing-distance pruning.

## Main results

* `Papers.arxiv_1901_11453.prune_triangle` and
  `Papers.arxiv_1901_11453.SuperMTree.prune_of_routing_dist_gt`: Lemma 7 (`lem:prunetriangle`,
  `main.tex:500-512`), plus literal `MetricSubsetSpace` specialization.
* `Papers.arxiv_1901_11453.prune_triangle_parent` and
  `Papers.arxiv_1901_11453.SuperMTree.prune_of_parent_dist_gt`: Lemma 8 (`lem:prunetriangle2`,
  `main.tex:514-524`), plus literal `MetricSubsetSpace` specialization.
* `Papers.arxiv_1901_11453.SuperMTree.mem_rangeQuery_iff`: Exact soundness and completeness
  of Algorithm 1 (`alg:ennquery`): on any valid SuperM-Tree, `rangeQuery` returns precisely the
  indexed objects `O_j` satisfying `O_j ⊑ Q` and `d(O_j, Q) ≤ r(Q)`.
* `Papers.arxiv_1901_11453.alg_ennquery_reversed_parentDist_unsound`: Counterexample showing
  that using the reversed parent distance `d(O_r, O_p)` printed on `main.tex:489` (instead of
  `d(O_p, O_r)` from Lemma 8 and `main.tex:459`) can falsely prune an exact query match, even in a
  literal `MetricSubsetSpace`.
-/

public section

namespace Papers.arxiv_1901_11453

/-- A leaf entry storing an indexed key object `obj` (`O_j`) and its stored distance
`parentDist` (`d(P(O_j), O_j)`) to its parent routing object (`main.tex:463`). -/
@[ext]
structure LeafEntry (α : Type*) where
  /-- The indexed key object `O_j`. -/
  obj : α
  /-- Stored distance `d(P(O_j), O_j)` from parent routing object (`0` at root). -/
  parentDist : ℝ

/-- An internal routing entry storing a routing object `obj` (`O_r`), covering radius
`radius` (`r(O_r) ≥ 0`), stored distance `parentDist` (`d(P(O_r), O_r)`) to its parent, and
covered subtree `child` (`T(O_r)`) (`main.tex:457-460`). -/
@[ext]
structure RoutingEntry (α T : Type*) where
  /-- The routing object `O_r`. -/
  obj : α
  /-- Covering radius `r(O_r) ≥ 0`. -/
  radius : ℝ
  /-- Stored distance `d(P(O_r), O_r)` from parent routing object (`0` at root). -/
  parentDist : ℝ
  /-- Pointer to the root node `T(O_r)` of the covered subtree. -/
  child : T

/-- A SuperM-Tree node (`main.tex:452-465`): either a leaf node holding key entries, or an
internal node holding routing entries with covered subtrees. -/
inductive SuperMTree (α : Type*) where
  /-- Leaf node storing indexed objects and their parent distances. -/
  | leaf (entries : List (LeafEntry α)) : SuperMTree α
  /-- Internal node storing routing objects, covering radii, parent distances, and subtrees. -/
  | internal (entries : List (RoutingEntry α (SuperMTree α))) : SuperMTree α

namespace SuperMTree

variable {α : Type*}

/-- Structural termination helper: the child subtree of any routing entry in an internal node has
strictly smaller `sizeOf` than the enclosing node. -/
theorem sizeOf_child_lt_internal {e : RoutingEntry α (SuperMTree α)}
    {entries : List (RoutingEntry α (SuperMTree α))} (he : e ∈ entries) :
    sizeOf e.child < sizeOf (SuperMTree.internal entries) := by
  have h1 : sizeOf e < sizeOf entries := List.sizeOf_lt_of_mem he
  cases e
  simp only [SuperMTree.internal.sizeOf_spec, RoutingEntry.mk.sizeOf_spec] at h1 ⊢
  omega

/-- All indexed leaf objects stored in a SuperM-Tree. -/
def objects : SuperMTree α → List α
  | .leaf entries => entries.map LeafEntry.obj
  | .internal entries => entries.attach.flatMap fun ⟨e, _⟩ ↦ objects e.child
termination_by t => sizeOf t
decreasing_by exact sizeOf_child_lt_internal (by assumption)

/-- Objects of a leaf node are the objects of its entries. -/
@[simp]
theorem objects_leaf (entries : List (LeafEntry α)) :
    (SuperMTree.leaf entries).objects = entries.map LeafEntry.obj := by
  rw [objects]

/-- Objects of an internal node are the flattened objects of its child subtrees. -/
@[simp]
theorem objects_internal (entries : List (RoutingEntry α (SuperMTree α))) :
    (SuperMTree.internal entries).objects = entries.flatMap fun e ↦ e.child.objects := by
  rw [objects]
  have hfn : (fun x : {e // e ∈ entries} ↦ match x with | ⟨e, _⟩ => e.child.objects) =
      fun x ↦ x.1.child.objects := by
    funext ⟨e, _⟩; rfl
  rw [hfn]
  have hmap : entries.attach.map Subtype.val = entries := by
    simpa only [List.map_id, id_eq] using List.attach_map_val (l := entries) (f := id)
  conv_rhs => rw [← hmap]
  rw [List.flatMap_map]

/-- Membership in the objects of an internal node. -/
theorem mem_objects_internal {entries : List (RoutingEntry α (SuperMTree α))} {x : α} :
    x ∈ (SuperMTree.internal entries).objects ↔ ∃ e ∈ entries, x ∈ e.child.objects := by
  rw [objects]
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, exists_prop]

/-- Membership in the objects of a leaf node. -/
theorem mem_objects_leaf {entries : List (LeafEntry α)} {x : α} :
    x ∈ (SuperMTree.leaf entries).objects ↔ ∃ e ∈ entries, e.obj = x := by
  simp only [objects_leaf, List.mem_map]

/-- Uniform-depth (balancedness) predicate (`main.tex:442`): leaves have height `0`, and internal
nodes of height `h + 1` have all children balanced of height `h`. -/
def IsBalanced : SuperMTree α → ℕ → Prop
  | .leaf _, h => h = 0
  | .internal entries, h =>
      ∃ h', h = h' + 1 ∧ ∀ e ∈ entries, IsBalanced e.child h'
termination_by t _ => sizeOf t
decreasing_by exact sizeOf_child_lt_internal (by assumption)

/-- Characterization of `IsBalanced` on a leaf node. -/
theorem isBalanced_leaf_iff {entries : List (LeafEntry α)} {h : ℕ} :
    IsBalanced (.leaf entries) h ↔ h = 0 := by
  rw [IsBalanced]

/-- Characterization of `IsBalanced` on an internal node. -/
theorem isBalanced_internal_iff {entries : List (RoutingEntry α (SuperMTree α))} {h : ℕ} :
    IsBalanced (.internal entries) h ↔
      ∃ h', h = h' + 1 ∧ ∀ e ∈ entries, IsBalanced e.child h' := by
  rw [IsBalanced]

/-- A SuperM-Tree has no empty internal nodes (ensuring descent during insertion reaches a leaf). -/
def HasNonemptyInternals : SuperMTree α → Prop
  | .leaf _ => True
  | .internal entries =>
      entries ≠ [] ∧ ∀ e ∈ entries, HasNonemptyInternals e.child
termination_by t => sizeOf t
decreasing_by exact sizeOf_child_lt_internal (by assumption)

/-- Characterization of `HasNonemptyInternals` on a leaf node. -/
theorem hasNonemptyInternals_leaf (entries : List (LeafEntry α)) :
    HasNonemptyInternals (.leaf entries) := by
  rw [HasNonemptyInternals]
  trivial

/-- Characterization of `HasNonemptyInternals` on an internal node. -/
theorem hasNonemptyInternals_internal_iff {entries : List (RoutingEntry α (SuperMTree α))} :
    HasNonemptyInternals (.internal entries) ↔
      entries ≠ [] ∧ ∀ e ∈ entries, HasNonemptyInternals e.child := by
  rw [HasNonemptyInternals]

/-- Structural validity of a SuperM-Tree node with optional parent routing object `parent`
(`main.tex:447, 457-464`):
* Every entry respects `p ⊑ obj` and stores exact `parentDist = d(p, obj)` when `parent = some p`;
* Every internal routing entry has `0 ≤ radius`, covers all indexed objects `x` in its subtree
  (`e.obj ⊑ x` and `d(e.obj, x) ≤ e.radius`), and has a valid child subtree under `some e.obj`. -/
def IsValid (M : PseudoMetricSubsetSpace α) : Option α → SuperMTree α → Prop
  | parent, .leaf entries =>
      ∀ e ∈ entries, ∀ p, parent = some p → M.le p e.obj ∧ e.parentDist = M.dist p e.obj
  | parent, .internal entries =>
      ∀ e ∈ entries,
        0 ≤ e.radius ∧
        (∀ p, parent = some p → M.le p e.obj ∧ e.parentDist = M.dist p e.obj) ∧
        (∀ x ∈ e.child.objects, M.le e.obj x ∧ M.dist e.obj x ≤ e.radius) ∧
        IsValid M (some e.obj) e.child
termination_by _ t => sizeOf t
decreasing_by exact sizeOf_child_lt_internal (by assumption)

/-- Characterization of `IsValid` on a leaf node. -/
theorem isValid_leaf_iff {M : PseudoMetricSubsetSpace α} {parent : Option α}
    {entries : List (LeafEntry α)} :
    IsValid M parent (.leaf entries) ↔
      ∀ e ∈ entries, ∀ p, parent = some p → M.le p e.obj ∧ e.parentDist = M.dist p e.obj := by
  rw [IsValid]

/-- Characterization of `IsValid` on an internal node. -/
theorem isValid_internal_iff {M : PseudoMetricSubsetSpace α} {parent : Option α}
    {entries : List (RoutingEntry α (SuperMTree α))} :
    IsValid M parent (.internal entries) ↔
      ∀ e ∈ entries,
        0 ≤ e.radius ∧
        (∀ p, parent = some p → M.le p e.obj ∧ e.parentDist = M.dist p e.obj) ∧
        (∀ x ∈ e.child.objects, M.le e.obj x ∧ M.dist e.obj x ≤ e.radius) ∧
        IsValid M (some e.obj) e.child := by
  rw [IsValid]

/-- Weakening `IsValid` by forgetting the parent routing object (`some p` to `none`). -/
theorem isValid_none_of_isValid {M : PseudoMetricSubsetSpace α} {parent : Option α}
    {t : SuperMTree α} (h : IsValid M parent t) :
    IsValid M none t := by
  cases t with
  | leaf entries =>
    rw [isValid_leaf_iff]
    intro e _ p hp
    cases hp
  | internal entries =>
    rw [isValid_internal_iff] at h ⊢
    intro e he
    obtain ⟨hr, _, hcov, hch⟩ := h e he
    exact ⟨hr, (fun _ hp ↦ nomatch hp), hcov, hch⟩

end SuperMTree

/-! ### Pruning Lemmas (Lemmas 7 and 8, Section 3.2) -/

/-- Lemma 7 (`lem:prunetriangle`, `main.tex:500-512`):
If `d(O_r, Q) > r(Q) + r(O_r)`, then `d(O_j, Q) > r(Q)` holds for every object `O_j` with
`O_j ⊑ Q` in the covered subtree of `O_r` (where `O_r ⊑ O_j` and `d(O_r, O_j) ≤ r(O_r)`). -/
theorem prune_triangle {α : Type*} (M : PseudoMetricSubsetSpace α)
    {O_r O_j Q : α} {r_r r_Q : ℝ}
    (h_ord_rj : M.le O_r O_j) (h_cov : M.dist O_r O_j ≤ r_r)
    (h_ord_jQ : M.le O_j Q) (h_prune : M.dist O_r Q > r_Q + r_r) :
    M.dist O_j Q > r_Q := by
  have htri : M.dist O_r Q ≤ M.dist O_r O_j + M.dist O_j Q :=
    M.dist_triangle h_ord_rj h_ord_jQ
  linarith

/-- Specialization of Lemma 7 (`lem:prunetriangle`) to a literal `MetricSubsetSpace`. -/
theorem prune_triangle_metricSubsetSpace {α : Type*} (M : MetricSubsetSpace α)
    {O_r O_j Q : α} {r_r r_Q : ℝ}
    (h_ord_rj : M.le O_r O_j) (h_cov : M.dist O_r O_j ≤ r_r)
    (h_ord_jQ : M.le O_j Q) (h_prune : M.dist O_r Q > r_Q + r_r) :
    M.dist O_j Q > r_Q :=
  prune_triangle M.toPseudoMetricSubsetSpace h_ord_rj h_cov h_ord_jQ h_prune

/-- Tree-level Lemma 7 (`lem:prunetriangle`, `main.tex:500-512`): for any routing entry `e` in a
valid internal SuperM-Tree node, if `d(e.obj, Q) > r_Q + e.radius`, then every indexed object
`O_j` in `e.child` with `O_j ⊑ Q` satisfies `d(O_j, Q) > r_Q`. -/
theorem SuperMTree.prune_of_routing_dist_gt {α : Type*} {M : PseudoMetricSubsetSpace α}
    {parent : Option α} {entries : List (RoutingEntry α (SuperMTree α))}
    (hval : SuperMTree.IsValid M parent (.internal entries))
    {e : RoutingEntry α (SuperMTree α)} (he : e ∈ entries)
    {Q : α} {r_Q : ℝ} (h_prune : M.dist e.obj Q > r_Q + e.radius) :
    ∀ O_j ∈ e.child.objects, M.le O_j Q → M.dist O_j Q > r_Q := by
  obtain ⟨_, _, hcov, _⟩ := (SuperMTree.isValid_internal_iff.mp hval) e he
  intro O_j hmem hle
  obtain ⟨hord, hdist⟩ := hcov O_j hmem
  exact prune_triangle M hord hdist hle h_prune

/-- Lemma 8 (`lem:prunetriangle2`, `main.tex:514-524`):
If `d(O_p, Q) > r(Q) + r(O_r) + d(O_p, O_r)`, then `d(O_j, Q) > r(Q)` holds for every object `O_j`
with `O_j ⊑ Q` in the covered subtree of `O_r` (where `O_p ⊑ O_r ⊑ O_j` and
`d(O_r, O_j) ≤ r(O_r)`). -/
theorem prune_triangle_parent {α : Type*} (M : PseudoMetricSubsetSpace α)
    {O_p O_r O_j Q : α} {r_r r_Q : ℝ}
    (h_ord_pr : M.le O_p O_r) (h_ord_rj : M.le O_r O_j)
    (h_cov : M.dist O_r O_j ≤ r_r) (h_ord_jQ : M.le O_j Q)
    (h_prune : M.dist O_p Q > r_Q + r_r + M.dist O_p O_r) :
    M.dist O_j Q > r_Q := by
  have htri : M.dist O_p Q ≤ M.dist O_p O_r + M.dist O_r O_j + M.dist O_j Q :=
    M.dist_triangle_four h_ord_pr h_ord_rj h_ord_jQ
  linarith

/-- Specialization of Lemma 8 (`lem:prunetriangle2`) to a literal `MetricSubsetSpace`. -/
theorem prune_triangle_parent_metricSubsetSpace {α : Type*} (M : MetricSubsetSpace α)
    {O_p O_r O_j Q : α} {r_r r_Q : ℝ}
    (h_ord_pr : M.le O_p O_r) (h_ord_rj : M.le O_r O_j)
    (h_cov : M.dist O_r O_j ≤ r_r) (h_ord_jQ : M.le O_j Q)
    (h_prune : M.dist O_p Q > r_Q + r_r + M.dist O_p O_r) :
    M.dist O_j Q > r_Q :=
  prune_triangle_parent M.toPseudoMetricSubsetSpace h_ord_pr h_ord_rj h_cov h_ord_jQ h_prune

/-- Tree-level Lemma 8 (`lem:prunetriangle2`, `main.tex:514-524`): for a routing entry `e` in a
valid internal SuperM-Tree node with parent `O_p`, if `d(O_p, Q) > r_Q + e.radius + e.parentDist`,
then every indexed object `O_j` in `e.child` with `O_j ⊑ Q` satisfies `d(O_j, Q) > r_Q`. -/
theorem SuperMTree.prune_of_parent_dist_gt {α : Type*} {M : PseudoMetricSubsetSpace α}
    {O_p : α} {entries : List (RoutingEntry α (SuperMTree α))}
    (hval : SuperMTree.IsValid M (some O_p) (.internal entries))
    {e : RoutingEntry α (SuperMTree α)} (he : e ∈ entries)
    {Q : α} {r_Q : ℝ} (h_prune : M.dist O_p Q > r_Q + e.radius + e.parentDist) :
    ∀ O_j ∈ e.child.objects, M.le O_j Q → M.dist O_j Q > r_Q := by
  obtain ⟨_, hpar, hcov, _⟩ := (SuperMTree.isValid_internal_iff.mp hval) e he
  obtain ⟨hord_p, hpdist⟩ := hpar O_p rfl
  rw [hpdist] at h_prune
  intro O_j hmem hle
  obtain ⟨hord_r, hdist⟩ := hcov O_j hmem
  exact prune_triangle_parent M hord_p hord_r hdist hle h_prune

/-- Size pruning (`main.tex:487-488`): if `¬ (O_r ⊑ Q)`, then no object `O_j` in the covered
subtree of `O_r` satisfies `O_j ⊑ Q`. -/
theorem prune_by_size {α : Type*} (M : PseudoMetricSubsetSpace α)
    {O_r O_j Q : α} (h_ord_rj : M.le O_r O_j) (h_not_rQ : ¬ M.le O_r Q) :
    ¬ M.le O_j Q :=
  fun h_jQ ↦ h_not_rQ (M.preorder.le_trans h_ord_rj h_jQ)

/-! ### Algorithm 1: Range Query (`alg:ennquery`, `main.tex:475-497`) -/

namespace SuperMTree

variable {α : Type*}

/-- Algorithm 1 (`alg:ennquery`, `main.tex:475-497`): Range query `NN(Q, r_Q)` on a SuperM-Tree
node with optional parent routing object `parent`, applying:
1. size pruning (`¬ O_r ⊑ Q`, lines 487–488),
2. parent-distance pruning via Lemma 8 (`r_Q < d(O_p, Q) - e.parentDist - e.radius`, using
   stored `e.parentDist = d(O_p, O_r)` as in Lemma 8 and line 459), and
3. routing-distance pruning via Lemma 7 (`r_Q < d(O_r, Q) - e.radius`, lines 491–492). -/
noncomputable def rangeQuery (M : PseudoMetricSubsetSpace α) :
    Option α → SuperMTree α → α → ℝ → List α
  | _, .leaf entries, Q, rQ => by
      classical
      exact (entries.filter fun e ↦ M.le e.obj Q ∧ M.dist e.obj Q ≤ rQ).map LeafEntry.obj
  | parent, .internal entries, Q, rQ => by
      classical
      exact entries.attach.flatMap fun ⟨e, _⟩ ↦
        if ¬ M.le e.obj Q then []
        else if parent.elim False (fun O_p ↦ rQ < M.dist O_p Q - e.parentDist - e.radius) then []
        else if rQ < M.dist e.obj Q - e.radius then []
        else rangeQuery M (some e.obj) e.child Q rQ
termination_by _ t _ _ => sizeOf t
decreasing_by exact sizeOf_child_lt_internal (by assumption)

/-- Exact soundness and completeness of Algorithm 1 (`alg:ennquery`, `main.tex:475-497`):
on every valid SuperM-Tree `t`, `rangeQuery M parent t Q rQ` returns exactly the indexed objects
`x ∈ t.objects` satisfying `x ⊑ Q` and `d(x, Q) ≤ rQ`. -/
theorem mem_rangeQuery_iff {M : PseudoMetricSubsetSpace α} {parent : Option α}
    {t : SuperMTree α} (hval : IsValid M parent t) {Q x : α} {rQ : ℝ} :
    x ∈ rangeQuery M parent t Q rQ ↔ x ∈ t.objects ∧ M.le x Q ∧ M.dist x Q ≤ rQ := by
  classical
  cases ht : t with
  | leaf entries =>
    rw [rangeQuery, objects_leaf]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, hle, hdist⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hle, hdist⟩
    · rintro ⟨⟨e, he, rfl⟩, hle, hdist⟩
      exact ⟨e, ⟨he, hle, hdist⟩, rfl⟩
  | internal entries =>
    rw [ht] at hval
    have hval' := isValid_internal_iff.mp hval
    rw [rangeQuery, List.mem_flatMap, mem_objects_internal]
    constructor
    · rintro ⟨⟨e, he⟩, _, hx⟩
      dsimp only at hx
      by_cases h1 : ¬ M.le e.obj Q
      · simp only [h1] at hx; exact (List.not_mem_nil hx).elim
      by_cases h2 : parent.elim False (fun O_p ↦ rQ < M.dist O_p Q - e.parentDist - e.radius)
      · simp only [h1, h2, ↓reduceIte] at hx; exact (List.not_mem_nil hx).elim
      by_cases h3 : rQ < M.dist e.obj Q - e.radius
      · simp only [h1, h2, h3, ↓reduceIte] at hx; exact (List.not_mem_nil hx).elim
      simp only [h1, h2, h3, ↓reduceIte] at hx
      obtain ⟨_, _, _, hch⟩ := hval' e he
      have ih := mem_rangeQuery_iff (t := e.child) hch (Q := Q) (x := x) (rQ := rQ)
      obtain ⟨hx_obj, hle, hdist⟩ := ih.mp hx
      exact ⟨⟨e, he, hx_obj⟩, hle, hdist⟩
    · rintro ⟨⟨e, he, hx_obj⟩, hle, hdist⟩
      obtain ⟨_, _, hcov, hch⟩ := hval' e he
      obtain ⟨hord_ex, _⟩ := hcov x hx_obj
      refine ⟨⟨e, he⟩, List.mem_attach _ _, ?_⟩
      dsimp only
      have hnot1 : ¬ ¬ M.le e.obj Q := not_not.mpr (M.preorder.le_trans hord_ex hle)
      have hnot2 : ¬ parent.elim False
          (fun O_p ↦ rQ < M.dist O_p Q - e.parentDist - e.radius) := by
        cases parent with
        | none => exact id
        | some O_p =>
          intro hlt
          dsimp only [Option.elim] at hlt
          have hgt : M.dist O_p Q > rQ + e.radius + e.parentDist := by linarith
          have hbad := prune_of_parent_dist_gt hval he hgt x hx_obj hle
          linarith
      have hnot3 : ¬ (rQ < M.dist e.obj Q - e.radius) := by
        intro hlt
        have hgt : M.dist e.obj Q > rQ + e.radius := by linarith
        have hbad := prune_of_routing_dist_gt hval he hgt x hx_obj hle
        linarith
      simp only [hnot1, hnot2, hnot3, ↓reduceIte]
      have ih := mem_rangeQuery_iff (t := e.child) hch (Q := Q) (x := x) (rQ := rQ)
      exact ih.mpr ⟨hx_obj, hle, hdist⟩
termination_by sizeOf t
decreasing_by all_goals (rw [ht]; exact sizeOf_child_lt_internal he)

end SuperMTree

/-- Counterexample showing that replacing `d(O_p, O_r)` with the reversed `d(O_r, O_p)` printed
on line 489 of `main.tex` (`alg:ennquery`) is unsound even in a literal `MetricSubsetSpace`:
there exist a literal `MetricSubsetSpace ℝ`, objects `O_p ⊑ O_r ⊑ O_j ⊑ Q`, and radii
`r_r, r_Q ≥ 0` such that `d(O_r, O_j) ≤ r_r` and `d(O_j, Q) ≤ r_Q` (so `O_j` must be returned),
yet the literal line-489 test `r_Q < d(O_p, Q) - d(O_r, O_p) - r_r` holds and falsely prunes
`O_r`'s subtree. -/
theorem alg_ennquery_reversed_parentDist_unsound :
    ∃ (M : MetricSubsetSpace ℝ) (O_p O_r O_j Q : ℝ) (r_r r_Q : ℝ),
      0 ≤ r_r ∧ 0 ≤ r_Q ∧
      M.le O_p O_r ∧ M.le O_r O_j ∧ M.le O_j Q ∧
      M.dist O_r O_j ≤ r_r ∧ M.dist O_j Q ≤ r_Q ∧
      r_Q < M.dist O_p Q - M.dist O_r O_p - r_r := by
  let M : MetricSubsetSpace ℝ :=
    { preorder := TotalPreorder.ofMap (fun x : ℝ ↦ x)
      dist := fun x y ↦ if x ≤ y then 2 * (y - x) else (x - y) / 2
      dist_nonneg := fun x y ↦ by split_ifs with h <;> linarith
      dist_self := fun x ↦ by simp
      dist_triangle := fun {x y z} hxy hyz ↦ by
        simp only [TotalPreorder.ofMap_le] at hxy hyz
        have hxz : x ≤ z := le_trans hxy hyz
        simp only [hxy, hyz, hxz, ↓reduceIte]
        linarith
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        split_ifs at h with hxy <;> linarith }
  refine ⟨M, 0, 1, 1, 1, 0, 0, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (TotalPreorder.ofMap (fun x : ℝ ↦ x)).le 0 1
    rw [TotalPreorder.ofMap_le]; norm_num
  · change (TotalPreorder.ofMap (fun x : ℝ ↦ x)).le 1 1
    rw [TotalPreorder.ofMap_le]
  · change (TotalPreorder.ofMap (fun x : ℝ ↦ x)).le 1 1
    rw [TotalPreorder.ofMap_le]
  · change (if (1 : ℝ) ≤ 1 then 2 * (1 - 1) else (1 - 1) / 2) ≤ 0; norm_num
  · change (if (1 : ℝ) ≤ 1 then 2 * (1 - 1) else (1 - 1) / 2) ≤ 0; norm_num
  · change (0 : ℝ) <
      (if (0 : ℝ) ≤ 1 then 2 * (1 - 0) else (0 - 1) / 2) -
      (if (1 : ℝ) ≤ 0 then 2 * (0 - 1) else (1 - 0) / 2) - 0
    norm_num

end Papers.arxiv_1901_11453
