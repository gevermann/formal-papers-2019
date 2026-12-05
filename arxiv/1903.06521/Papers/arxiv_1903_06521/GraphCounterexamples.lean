module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_06521.Defs
import Papers.arxiv_1903_06521.ChainProperties

/-!
# Counterexamples for Graph Morphisms, Semilines, and Connectivity

This module formalizes the counterexamples and boundary remarks on graph morphisms, transitivity,
and connectivity from Sections 2–3 of Didier Caucal, *On Cayley graphs of basic algebraic
structures* (`arXiv:1903.06521v1`), under standard Lean axioms:

1. **Rooted non-isomorphic graphs with mutual surjective morphisms (`example15`)**:
   `example15Left` and `example15Right` are rooted, deterministic, co-deterministic Caucal graphs
   with surjective morphisms in both directions (`example15ForwardHom`, `example15BackwardHom`),
   yet they are not isomorphic (`example15_not_nonempty_iso`), showing that root preservation in
   `isomorphism_of_rooted_hom` is necessary.
2. **Semiline, bi-infinite line, and inverse semiline**:
   - `natSemilineGraph` (`{ n →^a n + 1 | n ∈ ℕ }`) is deterministic, co-deterministic,
     source-complete, forward vertex-transitive, not target-complete, not vertex-transitive, and
     not chain-propagating.
   - `intLineGraph` (`{ n →^a n + 1 | n ∈ ℤ }`) is deterministic, co-deterministic,
     vertex-transitive, and chain-propagating.
   - `natInvSemilineGraph` (`{ n + 1 →^a n | n ∈ ℕ }`) is deterministic, co-deterministic,
     target-complete, has `0` as a propagating co-root, and is not propagating (necessity of the
     rooted assumption in `isPropagating_iff_root_propagating`).
3. **Disconnected line plus loop (`linePlusLoopGraph`)**:
   `{ n →^a n + 1 | n ∈ ℤ } ∪ { ω →^a ω }` is deterministic, co-deterministic, source- and
   target-complete, has chain-propagating vertices `some n`, yet is disconnected and not
   vertex-transitive (necessity of connectedness in `VertexTransitive` part (e)).

## Main declarations

- `Example15Label`, `Example15LeftVertex`, `Example15RightVertex`, `example15Left`,
  `example15Right`, `example15ForwardHom`, `example15BackwardHom`, `example15_not_nonempty_iso`
- `natSemilineGraph`, `natSemilineGraph_isForwardVertexTransitive`,
  `natSemilineGraph_not_isVertexTransitive`, `natSemilineGraph_not_isChainPropagating`
- `intLineGraph`, `intLineGraph_isVertexTransitive`, `intLineGraph_isChainPropagating`
- `natInvSemilineGraph`, `natInvSemilineGraph_isCoRoot_zero`,
  `natInvSemilineGraph_isPropagatingVertex_zero`, `natInvSemilineGraph_not_isPropagating`
- `linePlusLoopGraph`, `linePlusLoopGraph_isChainPropagatingVertex_some`,
  `linePlusLoopGraph_not_isConnected`, `linePlusLoopGraph_not_isVertexTransitive`

## Source correspondence

- Section 2 (`cayleyter.tex`, lines 269–275, Figure `example15.eps`): `example15Left`,
  `example15Right`, `example15ForwardHom`, `example15BackwardHom`, `example15_not_nonempty_iso`.
- Section 2 (`cayleyter.tex`, lines 287–288) and Section 3 (`cayleyter.tex`, lines 796–799):
  `natSemilineGraph`, `intLineGraph`.
- Section 3 (`cayleyter.tex`, lines 705–710): `natInvSemilineGraph`.
- Section 3 (`cayleyter.tex`, lines 827–832): `linePlusLoopGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

private theorem reach_step {V A : Type*} {G : LabeledGraph V A} {x y : V}
    (hxy : G.Reachable x y) (a : A) (z : V) (hyz : G.Edge y a z) : G.Reachable x z :=
  Reachable.trans _ hxy (Reachable.single _ ((G.unlabeledAdj_iff y z).mpr ⟨a, hyz⟩))

private theorem isCaucal_of_out {V A : Type*} {G : LabeledGraph V A}
    (hout : ∀ s : V, ∃ a t, G.Edge s a t) (r : V) : G.IsCaucalGraph := by
  obtain ⟨a, t, h⟩ := hout r
  exact (G.isCaucalGraph_iff).mpr ⟨(G.noIsolated_iff).mpr fun s ↦ (G.mem_vertices_iff s).mpr
    (by obtain ⟨b, u, hb⟩ := hout s; exact ⟨b, u, Or.inl hb⟩), (G.nonempty_iff).mpr ⟨r, a, t, h⟩⟩

/-! ### 1. Example 15: Rooted non-isomorphic graphs with surjective mutual morphisms -/
section Example15

/-- Edge labels `{a, b, c}` for `example15`. -/
inductive Example15Label | a | b | c
/-- Vertices of `example15Left` (`G₁`). -/
inductive Example15LeftVertex | node (k : ℤ) | top1 (n : ℕ) | top2 (n : ℕ)
  | bot1 (n : ℕ) | bot2 (n : ℕ) | mid1 (n : ℕ) | mid2 (n : ℕ)
/-- Vertices of `example15Right` (`G₂`). -/
inductive Example15RightVertex | node (k : ℤ) | top1 (n : ℕ) | top2 (n : ℕ)
  | bot1 (n : ℕ) | bot2 (n : ℕ) | p1 | q1 | v0' | mid1 (n : ℕ) | mid2 (n : ℕ)

/-- Forward transition function of `example15Left`. -/
def example15NextLeft : Example15LeftVertex → Example15Label → Option Example15LeftVertex
  | .node k, .a => if k < 0 then some (.top1 (-k - 1).toNat) else some (.mid1 k.toNat)
  | .node k, .b => if k < 0 then some (.bot1 (-k - 1).toNat) else some (.mid1 k.toNat)
  | .node k, .c => some (.node (k - 1))
  | .top1 n, .a => some (.top2 n) | .top2 n, .a => some (.node (-(n : ℤ)))
  | .bot1 n, .b => some (.bot2 n) | .bot2 n, .b => some (.node (-(n : ℤ)))
  | .mid1 n, .a | .mid1 n, .b => some (.mid2 n)
  | .mid2 n, .a | .mid2 n, .b => some (.node ((n : ℤ) + 1)) | _, _ => none

/-- Backward transition function of `example15Left`. -/
def example15PrevLeft : Example15Label → Example15LeftVertex → Option Example15LeftVertex
  | .a, .node k => if k ≤ 0 then some (.top2 (-k).toNat) else some (.mid2 (k - 1).toNat)
  | .b, .node k => if k ≤ 0 then some (.bot2 (-k).toNat) else some (.mid2 (k - 1).toNat)
  | .c, .node k => some (.node (k + 1))
  | .a, .top1 n => some (.node (-(n : ℤ) - 1)) | .a, .top2 n => some (.top1 n)
  | .b, .bot1 n => some (.node (-(n : ℤ) - 1)) | .b, .bot2 n => some (.bot1 n)
  | .a, .mid1 n | .b, .mid1 n => some (.node (n : ℤ))
  | .a, .mid2 n | .b, .mid2 n => some (.mid1 n) | _, _ => none

/-- Upper graph `G₁` of `example15` (`example15.eps`). -/
def example15Left : LabeledGraph Example15LeftVertex Example15Label where
  layer l := { Adj s t := example15NextLeft s l = some t }

@[simp] theorem example15Left_edge (s : Example15LeftVertex) (l : Example15Label)
    (t : Example15LeftVertex) : example15Left.Edge s l t ↔ example15NextLeft s l = some t := Iff.rfl

private theorem example15Left_edge_iff_prev (s : Example15LeftVertex) (l : Example15Label)
    (t : Example15LeftVertex) : example15Left.Edge s l t ↔ example15PrevLeft l t = some s := by
  rw [example15Left_edge]; constructor <;> intro h
  · cases s <;> cases l <;> dsimp only [example15NextLeft] at h <;> (repeat' split_ifs at h) <;>
      cases h <;> dsimp only [example15PrevLeft] <;> (repeat' split_ifs) <;> congr 2 <;> omega
  · cases t <;> cases l <;> dsimp only [example15PrevLeft] at h <;> (repeat' split_ifs at h) <;>
      cases h <;> dsimp only [example15NextLeft] <;> (repeat' split_ifs) <;> congr 2 <;> omega

/-- `example15Left` has no isolated vertices and is non-empty. -/
theorem example15Left_isCaucalGraph : example15Left.IsCaucalGraph :=
  isCaucal_of_out (fun s ↦ by cases s with
    | node _ => exact ⟨.c, _, (example15Left_edge _ _ _).mpr rfl⟩
    | bot1 _ | bot2 _ => exact ⟨.b, _, (example15Left_edge _ _ _).mpr rfl⟩
    | top1 _ | top2 _ | mid1 _ | mid2 _ => exact ⟨.a, _, (example15Left_edge _ _ _).mpr rfl⟩)
    (.node 0)

/-- `example15Left` is deterministic. -/
theorem example15Left_isDeterministic : example15Left.IsDeterministic := by
  rw [isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [example15Left_edge] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

/-- `example15Left` is co-deterministic. -/
theorem example15Left_isCoDeterministic : example15Left.IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [reverse_edge, example15Left_edge_iff_prev] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

private theorem reach_neg_step {V A : Type*} (G : LabeledGraph V A) (f : ℤ → V) (c : A)
    (hf : ∀ n : ℕ, G.Edge (f (-(n : ℤ))) c (f (-((n + 1 : ℕ) : ℤ))))
    {k : ℤ} (hk : k < 0) : G.Reachable (f 0) (f k) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
  have hk' : k = -(n : ℤ) := by omega
  subst hk'; clear hk hn; induction n with
  | zero => exact reachable_refl G (f 0) | succ n ih => exact reach_step ih c _ (hf n)

private theorem example15Left_reach_node (k : ℤ) : example15Left.Reachable (.node 0) (.node k) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; clear hk; induction n with
    | zero => exact reachable_refl example15Left (.node 0)
    | succ n ih =>
      exact reach_step (reach_step (reach_step ih .a (.mid1 n) (by simp [example15NextLeft]))
        .a (.mid2 n) ((example15Left_edge _ _ _).mpr rfl)) .a (.node ((n + 1 : ℕ) : ℤ))
        (by simp [example15NextLeft])
  · exact reach_neg_step example15Left .node .c (fun n ↦ by simp [example15NextLeft]; omega) hk

/-- `.node 0` is a root of `example15Left`. -/
theorem example15Left_isRoot_node0 : example15Left.IsRoot (.node 0) := by
  rw [isRoot_iff]; intro s
  have ht (n : ℕ) := reach_step (example15Left_reach_node (-(n : ℤ) - 1)) .a (.top1 n)
    (by simp [example15NextLeft]; omega)
  have hb (n : ℕ) := reach_step (example15Left_reach_node (-(n : ℤ) - 1)) .b (.bot1 n)
    (by simp [example15NextLeft]; omega)
  have hm (n : ℕ) := reach_step (example15Left_reach_node n) .a (.mid1 n)
    (by simp [example15NextLeft])
  cases s with
  | node k => exact example15Left_reach_node k
  | top1 n => exact ht n
  | top2 n => exact reach_step (ht n) .a (.top2 n) ((example15Left_edge _ _ _).mpr rfl)
  | bot1 n => exact hb n
  | bot2 n => exact reach_step (hb n) .b (.bot2 n) ((example15Left_edge _ _ _).mpr rfl)
  | mid1 n => exact hm n
  | mid2 n => exact reach_step (hm n) .a (.mid2 n) ((example15Left_edge _ _ _).mpr rfl)

/-- Forward transition function of `example15Right`. -/
def example15NextRight : Example15RightVertex → Example15Label → Option Example15RightVertex
  | .node k, .a => if k < 0 then some (.top1 (-k - 1).toNat)
    else if k = 0 then some .p1 else some (.mid1 (k - 1).toNat)
  | .node k, .b => if k < 0 then some (.bot1 (-k - 1).toNat)
    else if k = 0 then some .q1 else some (.mid1 (k - 1).toNat)
  | .node k, .c => some (.node (k - 1))
  | .top1 n, .a => some (.top2 n) | .top2 n, .a => some (.node (-(n : ℤ)))
  | .bot1 n, .b => some (.bot2 n) | .bot2 n, .b => some (.node (-(n : ℤ)))
  | .p1, .a | .q1, .b => some .v0' | .v0', .a | .v0', .b => some (.node 1)
  | .mid1 n, .a | .mid1 n, .b => some (.mid2 n)
  | .mid2 n, .a | .mid2 n, .b => some (.node ((n : ℤ) + 2)) | _, _ => none

/-- Backward transition function of `example15Right`. -/
def example15PrevRight : Example15Label → Example15RightVertex → Option Example15RightVertex
  | .a, .node k => if k ≤ 0 then some (.top2 (-k).toNat)
    else if k = 1 then some .v0' else some (.mid2 (k - 2).toNat)
  | .b, .node k => if k ≤ 0 then some (.bot2 (-k).toNat)
    else if k = 1 then some .v0' else some (.mid2 (k - 2).toNat)
  | .c, .node k => some (.node (k + 1))
  | .a, .top1 n => some (.node (-(n : ℤ) - 1)) | .a, .top2 n => some (.top1 n)
  | .b, .bot1 n => some (.node (-(n : ℤ) - 1)) | .b, .bot2 n => some (.bot1 n)
  | .a, .p1 | .b, .q1 => some (.node 0) | .a, .v0' => some .p1 | .b, .v0' => some .q1
  | .a, .mid1 n | .b, .mid1 n => some (.node ((n : ℤ) + 1))
  | .a, .mid2 n | .b, .mid2 n => some (.mid1 n) | _, _ => none

/-- Lower graph `G₂` of `example15` (`example15.eps`). -/
def example15Right : LabeledGraph Example15RightVertex Example15Label where
  layer l := { Adj s t := example15NextRight s l = some t }

@[simp] theorem example15Right_edge (s : Example15RightVertex) (l : Example15Label)
    (t : Example15RightVertex) : example15Right.Edge s l t ↔ example15NextRight s l = some t :=
  Iff.rfl

private theorem example15Right_edge_iff_prev (s : Example15RightVertex) (l : Example15Label)
    (t : Example15RightVertex) : example15Right.Edge s l t ↔ example15PrevRight l t = some s := by
  rw [example15Right_edge]; constructor <;> intro h
  · cases s <;> cases l <;> dsimp only [example15NextRight] at h <;> (repeat' split_ifs at h) <;>
      cases h <;> dsimp only [example15PrevRight] <;> (repeat' split_ifs) <;> congr 2 <;> omega
  · cases t <;> cases l <;> dsimp only [example15PrevRight] at h <;> (repeat' split_ifs at h) <;>
      cases h <;> dsimp only [example15NextRight] <;> (repeat' split_ifs) <;> congr 2 <;> omega

/-- `example15Right` has no isolated vertices and is non-empty. -/
theorem example15Right_isCaucalGraph : example15Right.IsCaucalGraph :=
  isCaucal_of_out (fun s ↦ by cases s with
    | node _ => exact ⟨.c, _, (example15Right_edge _ _ _).mpr rfl⟩
    | bot1 _ | bot2 _ | q1 => exact ⟨.b, _, (example15Right_edge _ _ _).mpr rfl⟩
    | top1 _ | top2 _ | p1 | v0' | mid1 _ | mid2 _ =>
      exact ⟨.a, _, (example15Right_edge _ _ _).mpr rfl⟩) (.node 0)

/-- `example15Right` is deterministic. -/
theorem example15Right_isDeterministic : example15Right.IsDeterministic := by
  rw [isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [example15Right_edge] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

/-- `example15Right` is co-deterministic. -/
theorem example15Right_isCoDeterministic : example15Right.IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [reverse_edge, example15Right_edge_iff_prev] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

private theorem example15Right_edge_mid1 (n : ℕ) :
    example15Right.Edge (.node ((n : ℤ) + 1)) .a (.mid1 n) := by
  simp [example15NextRight, show ¬((n : ℤ) + 1 < 0) by omega, show (n : ℤ) + 1 ≠ 0 by omega]

private theorem example15Right_reach_node (k : ℤ) :
    example15Right.Reachable (.node 0) (.node k) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; clear hk; induction n with
    | zero => exact reachable_refl example15Right (.node 0)
    | succ n ih =>
      rcases n with _ | n
      · exact reach_step (reach_step (reach_step ih .a .p1 ((example15Right_edge _ _ _).mpr rfl))
          .a .v0' ((example15Right_edge _ _ _).mpr rfl)) .a (.node 1)
          ((example15Right_edge _ _ _).mpr rfl)
      · exact reach_step (reach_step (reach_step ih .a (.mid1 n) (example15Right_edge_mid1 n))
          .a (.mid2 n) ((example15Right_edge _ _ _).mpr rfl)) .a (.node ↑(n + 1 + 1))
          (by simp [example15NextRight]; omega)
  · exact reach_neg_step example15Right .node .c (fun n ↦ by simp [example15NextRight]; omega) hk

/-- `.node 0` is a root of `example15Right`. -/
theorem example15Right_isRoot_node0 : example15Right.IsRoot (.node 0) := by
  rw [isRoot_iff]; intro s
  have ht (n : ℕ) := reach_step (example15Right_reach_node (-(n : ℤ) - 1)) .a (.top1 n)
    (by simp [example15NextRight]; omega)
  have hb (n : ℕ) := reach_step (example15Right_reach_node (-(n : ℤ) - 1)) .b (.bot1 n)
    (by simp [example15NextRight]; omega)
  have hp := reach_step (reachable_refl example15Right (.node 0)) .a .p1
    ((example15Right_edge _ _ _).mpr rfl)
  have hm (n : ℕ) := reach_step (example15Right_reach_node ((n : ℤ) + 1)) .a (.mid1 n)
    (example15Right_edge_mid1 n)
  cases s with
  | node k => exact example15Right_reach_node k
  | top1 n => exact ht n
  | top2 n => exact reach_step (ht n) .a (.top2 n) ((example15Right_edge _ _ _).mpr rfl)
  | bot1 n => exact hb n
  | bot2 n => exact reach_step (hb n) .b (.bot2 n) ((example15Right_edge _ _ _).mpr rfl)
  | p1 => exact hp
  | v0' => exact reach_step hp .a .v0' ((example15Right_edge _ _ _).mpr rfl)
  | q1 =>
    exact reach_step (reachable_refl example15Right (.node 0)) .b .q1
      ((example15Right_edge _ _ _).mpr rfl)
  | mid1 n => exact hm n
  | mid2 n => exact reach_step (hm n) .a (.mid2 n) ((example15Right_edge _ _ _).mpr rfl)

/-- Surjective morphism `example15Left → example15Right` shifting blocks right by `1`. -/
def example15ForwardHom : example15Left.Hom example15Right where
  toFun
    | .node k => .node (k + 1) | .mid1 n => .mid1 n | .mid2 n => .mid2 n
    | .top1 n => if n = 0 then .p1 else .top1 (n - 1)
    | .top2 n => if n = 0 then .v0' else .top2 (n - 1)
    | .bot1 n => if n = 0 then .q1 else .bot1 (n - 1)
    | .bot2 n => if n = 0 then .v0' else .bot2 (n - 1)
  map_edge' s t l h := by
    rw [example15Left_edge] at h; rw [example15Right_edge]
    cases s <;> cases l <;> dsimp only [example15NextLeft] at h <;> (repeat' split_ifs at h) <;>
      cases h <;> dsimp only <;> (repeat' split_ifs) <;> dsimp only [example15NextRight] <;>
      (repeat' split_ifs)
    (all_goals congr 2); all_goals omega

/-- `example15ForwardHom` is surjective. -/
theorem example15ForwardHom_surjective : Function.Surjective example15ForwardHom := fun y ↦ by
  cases y with
  | node k => exact ⟨.node (k - 1), by simp [example15ForwardHom]⟩
  | top1 n => exact ⟨.top1 (n + 1), by simp [example15ForwardHom]⟩
  | top2 n => exact ⟨.top2 (n + 1), by simp [example15ForwardHom]⟩
  | bot1 n => exact ⟨.bot1 (n + 1), by simp [example15ForwardHom]⟩
  | bot2 n => exact ⟨.bot2 (n + 1), by simp [example15ForwardHom]⟩
  | p1 => exact ⟨.top1 0, rfl⟩ | q1 => exact ⟨.bot1 0, rfl⟩ | v0' => exact ⟨.top2 0, rfl⟩
  | mid1 n => exact ⟨.mid1 n, rfl⟩ | mid2 n => exact ⟨.mid2 n, rfl⟩

/-- Surjective morphism `example15Right → example15Left` folding the middle block into `0`. -/
def example15BackwardHom : example15Right.Hom example15Left where
  toFun
    | .node k => .node k | .top1 n => .top1 n | .top2 n => .top2 n | .bot1 n => .bot1 n
    | .bot2 n => .bot2 n | .p1 | .q1 => .mid1 0 | .v0' => .mid2 0
    | .mid1 n => .mid1 (n + 1) | .mid2 n => .mid2 (n + 1)
  map_edge' s t l h := by
    rw [example15Right_edge] at h; rw [example15Left_edge]
    cases s <;> cases l <;> dsimp only [example15NextRight] at h <;> (repeat' split_ifs at h) <;>
      cases h <;> dsimp only [example15NextLeft] <;> (repeat' split_ifs)
    (all_goals congr 2); all_goals omega

/-- `example15BackwardHom` is surjective. -/
theorem example15BackwardHom_surjective : Function.Surjective example15BackwardHom := fun x ↦ by
  cases x with
  | node k => exact ⟨.node k, rfl⟩ | top1 n => exact ⟨.top1 n, rfl⟩
  | top2 n => exact ⟨.top2 n, rfl⟩ | bot1 n => exact ⟨.bot1 n, rfl⟩
  | bot2 n => exact ⟨.bot2 n, rfl⟩
  | mid1 n => cases n with | zero => exact ⟨.p1, rfl⟩ | succ n => exact ⟨.mid1 n, rfl⟩
  | mid2 n => cases n with | zero => exact ⟨.v0', rfl⟩ | succ n => exact ⟨.mid2 n, rfl⟩

/-- `example15Left` and `example15Right` are not isomorphic. -/
theorem example15_not_nonempty_iso : ¬ _root_.Nonempty (example15Left.Iso example15Right) := by
  rintro ⟨iso⟩; let f := iso.toEquiv.symm
  have ha := (iso.map_edge_iff (f .p1) (f .v0') .a).mp (by simp [f, example15NextRight])
  have hb := (iso.map_edge_iff (f .q1) (f .v0') .b).mp (by simp [f, example15NextRight])
  have hne : f .p1 ≠ f .q1 := fun h ↦ by cases f.injective h
  rw [example15Left_edge_iff_prev] at ha hb; cases hx : f .v0' with
  | node k =>
    rw [hx] at ha hb; by_cases hk : k ≤ 0
    · have hc := (iso.map_edge_iff (.node k) (.node (k - 1)) .c).mpr
        ((example15Left_edge _ _ _).mpr rfl)
      rw [← hx, iso.toEquiv.apply_symm_apply .v0'] at hc; simp [example15NextRight] at hc
    · simp only [example15PrevLeft, hk, ↓reduceIte] at ha hb
      exact hne (Option.some.inj (ha.symm.trans hb))
  | top1 _ | top2 _ => rw [hx] at hb; simp [example15PrevLeft] at hb
  | bot1 _ | bot2 _ => rw [hx] at ha; simp [example15PrevLeft] at ha
  | mid1 _ | mid2 _ =>
    rw [hx] at ha hb; simp only [example15PrevLeft] at ha hb
    exact hne (Option.some.inj (ha.symm.trans hb))

end Example15

/-! ### 2. Semiline, bi-infinite line, and inverse semiline -/
section Semilines

/-- The forward semiline `{ n →^a n + 1 | n ∈ ℕ }` on `ℕ`. -/
def natSemilineGraph : LabeledGraph ℕ Unit where layer _ := { Adj m n := n = m + 1 }

@[simp] theorem natSemilineGraph_edge (m : ℕ) (a : Unit) (n : ℕ) :
    natSemilineGraph.Edge m a n ↔ n = m + 1 := Iff.rfl

/-- `natSemilineGraph` has no isolated vertices and is non-empty. -/
theorem natSemilineGraph_isCaucalGraph : natSemilineGraph.IsCaucalGraph :=
  isCaucal_of_out (fun n ↦ ⟨(), n + 1, (natSemilineGraph_edge _ _ _).mpr rfl⟩) 0

/-- `natSemilineGraph` is deterministic. -/
theorem natSemilineGraph_isDeterministic : natSemilineGraph.IsDeterministic := by
  rw [isDeterministic_iff]; intro _ _ _ _ h₁ h₂; rw [natSemilineGraph_edge] at h₁ h₂; omega

/-- `natSemilineGraph` is co-deterministic. -/
theorem natSemilineGraph_isCoDeterministic : natSemilineGraph.IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [reverse_edge, natSemilineGraph_edge] at h₁ h₂; omega

/-- `natSemilineGraph` is source-complete. -/
theorem natSemilineGraph_isSourceComplete : natSemilineGraph.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro r; rw [isSourceCompleteVertex_iff]; intro _ _
  exact ⟨r + 1, (natSemilineGraph_edge _ _ _).mpr rfl⟩

/-- `natSemilineGraph` is not target-complete because `0` has no incoming edge. -/
theorem natSemilineGraph_not_isTargetComplete : ¬ natSemilineGraph.IsTargetComplete := fun htc ↦ by
  obtain ⟨_, hs⟩ := (natSemilineGraph.reverse.isSourceCompleteVertex_iff 0).mp
    ((natSemilineGraph.isTargetCompleteVertex_iff 0).mp ((natSemilineGraph.isTargetComplete_iff).mp
      htc 0)) () ((natSemilineGraph.reverse.mem_labels_iff ()).mpr ⟨1, 0,
        (natSemilineGraph.reverse_edge 1 () 0).mpr ((natSemilineGraph_edge _ _ _).mpr rfl)⟩)
  rw [reverse_edge, natSemilineGraph_edge] at hs; omega

private theorem natSemilineGraph_reachable_iff (s t : ℕ) :
    natSemilineGraph.Reachable s t ↔ s ≤ t := by
  rw [reachable_iff]; constructor
  · intro h; induction h with | refl => exact le_rfl | tail _ hbc _ =>
      obtain ⟨_, h⟩ := (natSemilineGraph.unlabeledAdj_iff _ _).mp hbc
      rw [natSemilineGraph_edge] at h; omega
  · intro h; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h; induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact Relation.ReflTransGen.tail ih
        ((natSemilineGraph.unlabeledAdj_iff _ _).mpr ⟨(), by rw [natSemilineGraph_edge]; omega⟩)

/-- `natSemilineGraph` is forward vertex-transitive. -/
theorem natSemilineGraph_isForwardVertexTransitive :
    natSemilineGraph.IsForwardVertexTransitive := by
  rw [isForwardVertexTransitive_iff]; intro s t; have hr := natSemilineGraph_reachable_iff
  refine (natSemilineGraph.accessibleIso_iff s t).mpr ⟨⟨
    ⟨fun x ↦ ⟨x.1 - s + t, (hr t _).mpr (by omega)⟩,
     fun y ↦ ⟨y.1 - t + s, (hr s _).mpr (by omega)⟩,
     fun x ↦ Subtype.ext (by have := (hr s x.1).mp x.2; dsimp only; omega),
     fun y ↦ Subtype.ext (by have := (hr t y.1).mp y.2; dsimp only; omega)⟩,
    fun x y _ ↦ by
      have := (hr s x.1).mp x.2; have := (hr s y.1).mp y.2
      simp only [reachableSubgraph_edge, Equiv.coe_fn_mk, natSemilineGraph_edge]; omega⟩,
    Subtype.ext (by simp [reachableRoot_coe])⟩

/-- `natSemilineGraph` is not vertex-transitive (`1` has a predecessor whereas `0` does not). -/
theorem natSemilineGraph_not_isVertexTransitive : ¬ natSemilineGraph.IsVertexTransitive :=
  fun h ↦ by
    obtain ⟨iso, h10⟩ := (natSemilineGraph.vertexIso_iff 1 0).mp
      ((natSemilineGraph.isVertexTransitive_iff).mp h 1 0)
    have he := (iso.map_edge_iff 0 1 ()).mpr ((natSemilineGraph_edge _ _ _).mpr rfl)
    rw [h10, natSemilineGraph_edge] at he; omega

/-- `natSemilineGraph` is not chain-propagating (`1` has an inverse step while `0` does not). -/
theorem natSemilineGraph_not_isChainPropagating : ¬ natSemilineGraph.IsChainPropagating := by
  intro hcp; have h1 : natSemilineGraph.double.HasConfluentWord 1
      (FreeMonoid.of (Sum.inr ())) (FreeMonoid.of (Sum.inr ())) :=
    (natSemilineGraph.double.hasConfluentWord_iff _ _ _).mpr
      ⟨0, (natSemilineGraph.double.confluentWord_iff _ _ _ _).mpr ⟨by simp, by simp⟩⟩
  obtain ⟨_, hm⟩ := (natSemilineGraph.double.hasConfluentWord_iff _ _ _).mp
    (((natSemilineGraph.double.isPropagatingVertex_iff 1).mp
      ((natSemilineGraph.double.isPropagating_iff).mp
        ((natSemilineGraph.isChainPropagating_iff).mp hcp) 1)) h1 0)
  have h0 := ((natSemilineGraph.double.confluentWord_iff _ _ _ _).mp hm).1
  rw [stepWord_of, double_edge_inr, natSemilineGraph_edge] at h0; omega

/-- The bi-infinite line `{ n →^a n + 1 | n ∈ ℤ }` on `ℤ`. -/
def intLineGraph : LabeledGraph ℤ Unit where layer _ := { Adj m n := n = m + 1 }

@[simp] theorem intLineGraph_edge (m : ℤ) (a : Unit) (n : ℤ) :
    intLineGraph.Edge m a n ↔ n = m + 1 := Iff.rfl

/-- `intLineGraph` has no isolated vertices and is non-empty. -/
theorem intLineGraph_isCaucalGraph : intLineGraph.IsCaucalGraph :=
  isCaucal_of_out (fun n ↦ ⟨(), n + 1, (intLineGraph_edge _ _ _).mpr rfl⟩) 0

/-- `intLineGraph` is deterministic. -/
theorem intLineGraph_isDeterministic : intLineGraph.IsDeterministic := by
  rw [isDeterministic_iff]; intro _ _ _ _ h₁ h₂; rw [intLineGraph_edge] at h₁ h₂; omega

/-- `intLineGraph` is co-deterministic. -/
theorem intLineGraph_isCoDeterministic : intLineGraph.IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [reverse_edge, intLineGraph_edge] at h₁ h₂; omega

/-- `intLineGraph` is vertex-transitive. -/
theorem intLineGraph_isVertexTransitive : intLineGraph.IsVertexTransitive := by
  rw [isVertexTransitive_iff]; intro s t
  refine (intLineGraph.vertexIso_iff s t).mpr ⟨⟨⟨fun x ↦ x + (t - s), fun y ↦ y - (t - s),
    fun _ ↦ by dsimp only; omega, fun _ ↦ by dsimp only; omega⟩,
    fun x y _ ↦ by simp [intLineGraph_edge]; omega⟩, by simp⟩

/-- `intLineGraph` is chain-propagating. -/
theorem intLineGraph_isChainPropagating : intLineGraph.IsChainPropagating :=
  (isChainPropagating_iff_isVertexTransitive intLineGraph_isDeterministic
    intLineGraph_isCoDeterministic).mpr intLineGraph_isVertexTransitive

/-- The inverse semiline `{ n + 1 →^a n | n ∈ ℕ }` on `ℕ`. -/
def natInvSemilineGraph : LabeledGraph ℕ Unit where layer _ := { Adj m n := m = n + 1 }

@[simp] theorem natInvSemilineGraph_edge (m : ℕ) (a : Unit) (n : ℕ) :
    natInvSemilineGraph.Edge m a n ↔ m = n + 1 := Iff.rfl

/-- `natInvSemilineGraph` has no isolated vertices and is non-empty. -/
theorem natInvSemilineGraph_isCaucalGraph : natInvSemilineGraph.IsCaucalGraph := by
  rw [isCaucalGraph_iff, noIsolated_iff, nonempty_iff]
  exact ⟨fun n ↦ (natInvSemilineGraph.mem_vertices_iff n).mpr
      ⟨(), n + 1, Or.inr ((natInvSemilineGraph_edge _ _ _).mpr rfl)⟩,
    1, (), 0, (natInvSemilineGraph_edge _ _ _).mpr rfl⟩

/-- `natInvSemilineGraph` is deterministic. -/
theorem natInvSemilineGraph_isDeterministic : natInvSemilineGraph.IsDeterministic := by
  rw [isDeterministic_iff]; intro _ _ _ _ h₁ h₂; rw [natInvSemilineGraph_edge] at h₁ h₂; omega

/-- `natInvSemilineGraph` is co-deterministic. -/
theorem natInvSemilineGraph_isCoDeterministic : natInvSemilineGraph.IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [reverse_edge, natInvSemilineGraph_edge] at h₁ h₂; omega

/-- `natInvSemilineGraph` is target-complete. -/
theorem natInvSemilineGraph_isTargetComplete : natInvSemilineGraph.IsTargetComplete := by
  rw [isTargetComplete_iff]; intro r; rw [isTargetCompleteVertex_iff, isSourceCompleteVertex_iff]
  intro _ _
  exact ⟨r + 1, (natInvSemilineGraph.reverse_edge r () (r + 1)).mpr
    ((natInvSemilineGraph_edge _ _ _).mpr rfl)⟩

/-- `0` is a co-root of `natInvSemilineGraph`. -/
theorem natInvSemilineGraph_isCoRoot_zero : natInvSemilineGraph.IsCoRoot 0 := by
  rw [isCoRoot_iff, isRoot_iff]; intro s; rw [reachable_iff]; induction s with
  | zero => exact Relation.ReflTransGen.refl
  | succ s ih =>
    exact Relation.ReflTransGen.tail ih ((natInvSemilineGraph.reverse.unlabeledAdj_iff _ _).mpr
      ⟨(), (natInvSemilineGraph.reverse_edge s () (s + 1)).mpr
        ((natInvSemilineGraph_edge _ _ _).mpr rfl)⟩)

/-- `0` is a propagating vertex of `natInvSemilineGraph`. -/
theorem natInvSemilineGraph_isPropagatingVertex_zero :
    natInvSemilineGraph.IsPropagatingVertex 0 := by
  rw [isPropagatingVertex_iff]; intro u v huv s
  obtain ⟨m, hm⟩ := (natInvSemilineGraph.hasConfluentWord_iff 0 u v).mp huv
  obtain ⟨hu, hv⟩ := (natInvSemilineGraph.confluentWord_iff 0 u v m).mp hm
  have hz : ∀ {w : FreeMonoid Unit}, natInvSemilineGraph.StepWord 0 w m → w = 1 := fun {w} hw ↦ by
    cases w using FreeMonoid.inductionOn' with | one => rfl | of_mul a w =>
      obtain ⟨_, hx, _⟩ := (natInvSemilineGraph.stepWord_of_mul 0 m a w).mp hw
      rw [natInvSemilineGraph_edge] at hx; omega
  have hu1 := hz hu; have hv1 := hz hv; subst hu1; subst hv1
  exact (natInvSemilineGraph.hasConfluentWord_iff s 1 1).mpr
    ⟨s, (natInvSemilineGraph.confluentWord_iff s 1 1 s).mpr ⟨by simp, by simp⟩⟩

/-- `natInvSemilineGraph` is not a propagating graph (`1` has an `a`-edge while `0` does not). -/
theorem natInvSemilineGraph_not_isPropagating : ¬ natInvSemilineGraph.IsPropagating := by
  intro hp; have h1 : natInvSemilineGraph.HasConfluentWord 1 (FreeMonoid.of ())
      (FreeMonoid.of ()) := (natInvSemilineGraph.hasConfluentWord_iff 1 _ _).mpr
    ⟨0, (natInvSemilineGraph.confluentWord_iff 1 _ _ 0).mpr ⟨by simp, by simp⟩⟩
  obtain ⟨_, hm⟩ := (natInvSemilineGraph.hasConfluentWord_iff 0 _ _).mp
    ((natInvSemilineGraph.isPropagatingVertex_iff 1).mp
      ((natInvSemilineGraph.isPropagating_iff).mp hp 1) h1 0)
  have h0 := ((natInvSemilineGraph.confluentWord_iff 0 _ _ _).mp hm).1
  rw [stepWord_of, natInvSemilineGraph_edge] at h0; omega

end Semilines

/-! ### 3. Disconnected line plus loop (necessity of connectedness in `VertexTransitive (e)`) -/
section LinePlusLoop

/-- `{ n →^a n + 1 | n ∈ ℤ } ∪ { ω →^a ω }` on `Option ℤ` (`none = ω`). -/
def linePlusLoopGraph : LabeledGraph (Option ℤ) Unit where
  layer _ :=
    { Adj s t := match s, t with
        | some m, some n => n = m + 1 | none, none => True | _, _ => False }

@[simp] theorem linePlusLoopGraph_edge (s : Option ℤ) (a : Unit) (t : Option ℤ) :
    linePlusLoopGraph.Edge s a t ↔
      match s, t with | some m, some n => n = m + 1 | none, none => True | _, _ => False := Iff.rfl

/-- `linePlusLoopGraph` has no isolated vertices and is non-empty. -/
theorem linePlusLoopGraph_isCaucalGraph : linePlusLoopGraph.IsCaucalGraph :=
  isCaucal_of_out (fun s ↦ by
    cases s with
    | none => exact ⟨(), none, (linePlusLoopGraph_edge _ _ _).mpr trivial⟩
    | some n => exact ⟨(), some (n + 1), (linePlusLoopGraph_edge _ _ _).mpr rfl⟩)
    none

/-- `linePlusLoopGraph` is deterministic. -/
theorem linePlusLoopGraph_isDeterministic : linePlusLoopGraph.IsDeterministic := by
  rw [isDeterministic_iff]; intro r s t _ h₁ h₂
  rw [linePlusLoopGraph_edge] at h₁ h₂; cases r <;> cases s <;> cases t <;> simp_all

/-- `linePlusLoopGraph` is co-deterministic. -/
theorem linePlusLoopGraph_isCoDeterministic : linePlusLoopGraph.IsCoDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff]; intro r s t _ h₁ h₂
  rw [reverse_edge, linePlusLoopGraph_edge] at h₁ h₂; cases r <;> cases s <;> cases t <;> simp_all

/-- `linePlusLoopGraph` is source-complete. -/
theorem linePlusLoopGraph_isSourceComplete : linePlusLoopGraph.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro r; rw [isSourceCompleteVertex_iff]; intro _ _
  cases r with
  | none => exact ⟨none, (linePlusLoopGraph_edge _ _ _).mpr trivial⟩
  | some n => exact ⟨some (n + 1), (linePlusLoopGraph_edge _ _ _).mpr rfl⟩

/-- `linePlusLoopGraph` is target-complete. -/
theorem linePlusLoopGraph_isTargetComplete : linePlusLoopGraph.IsTargetComplete := by
  rw [isTargetComplete_iff]; intro r; rw [isTargetCompleteVertex_iff, isSourceCompleteVertex_iff]
  intro _ _; cases r with
  | none =>
    exact ⟨none, (linePlusLoopGraph.reverse_edge none () none).mpr
      ((linePlusLoopGraph_edge _ _ _).mpr trivial)⟩
  | some n =>
    exact ⟨some (n - 1),
      (linePlusLoopGraph.reverse_edge (some n) () (some (n - 1))).mpr (by simp)⟩

private def chainStep : Unit ⊕ Unit → ℤ | Sum.inl () => 1 | Sum.inr () => -1
private def chainWeight (u : FreeMonoid (Unit ⊕ Unit)) : ℤ :=
  ((FreeMonoid.toList u).map chainStep).sum

private theorem linePlusLoop_double_some (m : ℤ) (l : Unit ⊕ Unit) (x : Option ℤ) :
    linePlusLoopGraph.double.Edge (some m) l x ↔ x = some (m + chainStep l) := by
  cases l <;> cases x
  all_goals simp [chainStep]
  omega

private theorem linePlusLoop_step_some (m : ℤ) (u : FreeMonoid (Unit ⊕ Unit)) (t : Option ℤ) :
    linePlusLoopGraph.double.StepWord (some m) u t ↔ t = some (m + chainWeight u) := by
  induction u using FreeMonoid.inductionOn' generalizing m with
  | one => simp [chainWeight, eq_comm]
  | of_mul l u ih =>
    rw [linePlusLoopGraph.double.stepWord_of_mul]
    simp only [linePlusLoop_double_some, exists_eq_left, ih, chainWeight, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, List.singleton_append, List.map_cons, List.sum_cons, add_assoc]

private theorem linePlusLoop_step_none (u : FreeMonoid (Unit ⊕ Unit)) (t : Option ℤ) :
    linePlusLoopGraph.double.StepWord none u t ↔ t = none := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp [eq_comm]
  | of_mul l u ih =>
    have h : ∀ x : Option ℤ, linePlusLoopGraph.double.Edge none l x ↔ x = none :=
      fun x ↦ by cases l <;> cases x <;> simp
    rw [linePlusLoopGraph.double.stepWord_of_mul]; simp only [h, exists_eq_left, ih]

/-- Every integer vertex `some n` of `linePlusLoopGraph` is chain-propagating. -/
theorem linePlusLoopGraph_isChainPropagatingVertex_some (n : ℤ) :
    linePlusLoopGraph.IsChainPropagatingVertex (some n) := by
  rw [isChainPropagatingVertex_iff, isPropagatingVertex_iff]; intro u v huv s
  obtain ⟨t, ht⟩ := (linePlusLoopGraph.double.hasConfluentWord_iff _ _ _).mp huv
  obtain ⟨htu, htv⟩ := (linePlusLoopGraph.double.confluentWord_iff _ _ _ _).mp ht
  rw [linePlusLoop_step_some] at htu htv
  have hw : chainWeight u = chainWeight v := by
    have := Option.some.inj (htu.symm.trans htv); omega
  refine (linePlusLoopGraph.double.hasConfluentWord_iff _ _ _).mpr ?_
  cases s with
  | none =>
    exact ⟨none, (linePlusLoopGraph.double.confluentWord_iff _ _ _ _).mpr
      ⟨(linePlusLoop_step_none u _).mpr rfl, (linePlusLoop_step_none v _).mpr rfl⟩⟩
  | some m =>
    exact ⟨some (m + chainWeight u), (linePlusLoopGraph.double.confluentWord_iff _ _ _ _).mpr
      ⟨(linePlusLoop_step_some m u _).mpr rfl, (linePlusLoop_step_some m v _).mpr (by rw [hw])⟩⟩

/-- `linePlusLoopGraph` is not connected (`some 0` cannot reach `none`). -/
theorem linePlusLoopGraph_not_isConnected : ¬ linePlusLoopGraph.IsConnected := fun hconn ↦ by
  have hsome : ∀ t, Relation.ReflTransGen linePlusLoopGraph.SymmAdj (some 0) t →
      ∃ m, t = some m := fun t ht ↦ by
    induction ht with | refl => exact ⟨0, rfl⟩ | @tail _ c _ hbc ih =>
      obtain ⟨_, rfl⟩ := ih
      rcases (linePlusLoopGraph.symmAdj_iff _ _).mp hbc with h1 | h1 <;>
        (obtain ⟨_, _⟩ := (linePlusLoopGraph.unlabeledAdj_iff _ _).mp h1; cases c <;> simp_all)
  obtain ⟨_, hm⟩ := hsome none ((linePlusLoopGraph.isConnected_iff).mp hconn (some 0) none)
  cases hm

/-- `linePlusLoopGraph` is not vertex-transitive (`none` has a self-loop whereas `some 0`
does not). -/
theorem linePlusLoopGraph_not_isVertexTransitive : ¬ linePlusLoopGraph.IsVertexTransitive := by
  intro hvt
  obtain ⟨iso, h0⟩ := (linePlusLoopGraph.vertexIso_iff (some 0) none).mp
    ((linePlusLoopGraph.isVertexTransitive_iff).mp hvt (some 0) none)
  have h := (iso.map_edge_iff (some 0) (some 0) ()).mp (by simp [h0]); simp at h

end LinePlusLoop
end Papers.arxiv_1903_06521
