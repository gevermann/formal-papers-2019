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
import Papers.arxiv_1903_06521.ElementaryCycles

/-!
# Propagation Counterexamples and Boundary Remarks (Section 3)

This module formalizes the propagation counterexamples from Section 3 (*Commutative and propagating
graphs*) of Didier Caucal, *On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`),
under standard Lean axioms:

1. **`example6` (`cayleyter.tex`, lines 520–527; `example6.eps`)**:
   A 9-vertex non-deterministic graph `example6Graph` where `r →^{u,v}` implies `s →^{u,v}` for all
   words `u, v`, yet there is no graph morphism from `example6Graph.reachableSubgraph .r` into
   `example6Graph` sending `r` to `s`, showing determinism is necessary in
   `propagating_iff_exists_hom_reachableSubgraph`.
2. **`example4` (`cayleyter.tex`, lines 534–538; `example4.eps`)**:
   A 2-vertex deterministic source-complete graph `example4Graph` having no `1`-propagating vertex.
3. **`example0` (`cayleyter.tex`, lines 697–704; `example0.eps`)**:
   The 3-vertex non-deterministic graph `r ↔^a s ↔^a t` depicted in `example0.eps`
   (`arXiv:1903.06521v1`, `%%Title: Example0.fig`: vertices `r, s, t` with four `a`-labeled edges
   `r → s`, `s → r`, `s → t`, `t → s`) is source-complete and propagating, yet not forward
   vertex-transitive (`example0Graph_not_isForwardVertexTransitive`), showing necessity of
   determinism in `isPropagating_iff_isForwardVertexTransitive`. Moreover, vertex `s` admits two
   internally vertex-disjoint `aa`-walks back to `s` (`s →^a r →^a s` and `s →^a t →^a s`,
   `example0Graph_internallyDisjoint_aa_s`), whereas no two `aa`-walks from `r` have disjoint
   intermediate vertices (`example0Graph_not_internallyDisjoint_aa_r`).
4. **Strict elementary-cycle counterexample for Proposition `ForwardVertexTransitive` (b) and (c)**:
   Under the strict distinct-endpoint predicate `LabeledGraph.ElementaryCycle` (requiring `s ≠ s_m`
   when `m ≥ 1`), the 4-vertex non-deterministic single-label graph `prop3bGraph` (`s → p, s → q,
   p → u, q → u, u → s`) is source-complete and propagating (`prop3bGraph_isPropagating`), yet
   neither elementary-propagating (`prop3bGraph_not_isElementaryPropagating`: `s ≠→^{aa, aa}` holds
   while `¬(p ≠→^{aa, aa})`) nor forward vertex-transitive
   (`prop3bGraph_not_isForwardVertexTransitive`).

## Main declarations

- `Example6Vertex`, `Example6Label`, `example6Graph`, `example6Graph_isCaucalGraph`,
  `example6Graph_not_isDeterministic`, `example6Graph_confluent_r_imp_s`, `example6Graph_no_hom`
- `Example4Vertex`, `Example4Label`, `example4Graph`, `example4Graph_isCaucalGraph`,
  `example4Graph_isDeterministic`, `example4Graph_isSourceComplete`,
  `example4Graph_no_isOnePropagatingVertex`
- `Example0Vertex`, `example0Graph`, `example0Graph_isCaucalGraph`,
  `example0Graph_isSourceComplete`, `example0Graph_not_isDeterministic`,
  `example0Graph_isPropagating`, `example0Graph_not_isForwardVertexTransitive`,
  `example0Graph_internallyDisjoint_aa_s`, `example0Graph_not_internallyDisjoint_aa_r`
- `Prop3bVertex`, `prop3bGraph`, `prop3bGraph_isCaucalGraph`, `prop3bGraph_isSourceComplete`,
  `prop3bGraph_not_isDeterministic`, `prop3bGraph_isPropagating`,
  `prop3bGraph_elementaryCycle_s`, `prop3bGraph_not_elementaryCycle_p`,
  `prop3bGraph_not_isElementaryPropagating`, `prop3bGraph_not_isForwardVertexTransitive`

## Source correspondence

- Section 3 (`cayleyter.tex`, lines 520–527, Figure `example6.eps`): `example6Graph` and theorems.
- Section 3 (`cayleyter.tex`, lines 534–538, Figure `example4.eps`): `example4Graph` and theorems.
- Section 3 (`cayleyter.tex`, lines 697–704, Figure `example0.eps`): `example0Graph`,
  `example0Graph_not_isForwardVertexTransitive`, `example0Graph_internallyDisjoint_aa_s`,
  `example0Graph_not_internallyDisjoint_aa_r`, and the strict `ElementaryCycle` witness
  `prop3bGraph`.
-/

public section

namespace Papers.arxiv_1903_06521

open LabeledGraph

private theorem isCaucal_of_nonempty_incident {V A : Type*} {G : LabeledGraph V A}
    (hinc : ∀ s : V, ∃ a t, G.Edge s a t ∨ G.Edge t a s) {r t : V} {a : A}
    (he : G.Edge r a t) : G.IsCaucalGraph :=
  (G.isCaucalGraph_iff).mpr ⟨(G.noIsolated_iff).mpr fun s ↦ (G.mem_vertices_iff s).mpr (hinc s),
    (G.nonempty_iff).mpr ⟨r, a, t, he⟩⟩

private theorem walk_two_verts {V A : Type*} {G : LabeledGraph V A} {s m : V} {a b : A}
    {vs : List V} (hw : G.LabeledWalk s [a, b] vs m) :
    ∃ z, vs = [z, m] ∧ G.Edge s a z ∧ G.Edge z b m := by
  cases hw with | cons h₁ hw₁ => cases hw₁ with | cons h₂ hw₂ => cases hw₂; exact ⟨_, rfl, h₁, h₂⟩

/-! ### 1. Example 6: Necessity of determinism in `Lemma PropagatingReducible` -/
section Example6

/-- Vertices of `example6Graph` (`example6.eps`). -/
inductive Example6Vertex | r | x | y1 | y2 | s | z1 | z2 | w1 | w2 deriving DecidableEq

/-- Labels `{a, b}` of `example6Graph`. -/
inductive Example6Label | a | b deriving DecidableEq

/-- Nine-vertex non-deterministic graph of `example6.eps` (`cayleyter.tex`, lines 520–527). -/
def example6Graph : LabeledGraph Example6Vertex Example6Label where
  layer l :=
    { Adj u v :=
        (u = .r ∧ l = .a ∧ v = .x) ∨ (u = .x ∧ l = .a ∧ v = .y1) ∨
        (u = .x ∧ l = .b ∧ v = .y2) ∨ (u = .s ∧ l = .a ∧ v = .z1) ∨
        (u = .s ∧ l = .a ∧ v = .z2) ∨ (u = .z1 ∧ l = .a ∧ v = .w1) ∨
        (u = .z2 ∧ l = .b ∧ v = .w2) }

@[simp] theorem example6Graph_edge (u : Example6Vertex) (l : Example6Label) (v : Example6Vertex) :
    example6Graph.Edge u l v ↔
      (u = .r ∧ l = .a ∧ v = .x) ∨ (u = .x ∧ l = .a ∧ v = .y1) ∨ (u = .x ∧ l = .b ∧ v = .y2) ∨
      (u = .s ∧ l = .a ∧ v = .z1) ∨ (u = .s ∧ l = .a ∧ v = .z2) ∨
      (u = .z1 ∧ l = .a ∧ v = .w1) ∨ (u = .z2 ∧ l = .b ∧ v = .w2) := Iff.rfl

/-- `example6Graph` has no isolated vertices and is non-empty. -/
theorem example6Graph_isCaucalGraph : example6Graph.IsCaucalGraph :=
  isCaucal_of_nonempty_incident (fun u ↦ by
    cases u with
    | r => exact ⟨.a, .x, Or.inl (by simp)⟩
    | x => exact ⟨.a, .y1, Or.inl (by simp)⟩
    | y1 => exact ⟨.a, .x, Or.inr (by simp)⟩
    | y2 => exact ⟨.b, .x, Or.inr (by simp)⟩
    | s => exact ⟨.a, .z1, Or.inl (by simp)⟩
    | z1 => exact ⟨.a, .w1, Or.inl (by simp)⟩
    | z2 => exact ⟨.b, .w2, Or.inl (by simp)⟩
    | w1 => exact ⟨.a, .z1, Or.inr (by simp)⟩
    | w2 => exact ⟨.b, .z2, Or.inr (by simp)⟩) (by simp : example6Graph.Edge .r .a .x)

/-- `example6Graph` is not deterministic (`s →^a z1` and `s →^a z2`). -/
theorem example6Graph_not_isDeterministic : ¬ example6Graph.IsDeterministic := fun hdet ↦ by
  cases (example6Graph.isDeterministic_iff).mp hdet
    (by simp : example6Graph.Edge .s .a .z1) (by simp : example6Graph.Edge .s .a .z2)

private theorem example6_step_r {u : FreeMonoid Example6Label} {m : Example6Vertex}
    (h : example6Graph.StepWord .r u m) :
    (u = 1 ∧ m = .r) ∨ (u = FreeMonoid.of .a ∧ m = .x) ∨
    (u = FreeMonoid.of .a * FreeMonoid.of .a ∧ m = .y1) ∨
    (u = FreeMonoid.of .a * FreeMonoid.of .b ∧ m = .y2) := by
  cases u using FreeMonoid.inductionOn' with
  | one => rw [stepWord_one] at h; exact Or.inl ⟨rfl, h.symm⟩
  | of_mul l₁ u₁ =>
    rw [stepWord_of_mul] at h; obtain ⟨x₁, hx₁, h₁⟩ := h
    have hrx : l₁ = .a ∧ x₁ = .x := by
      rcases (example6Graph_edge .r l₁ x₁).mp hx₁ with ⟨_, rfl, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> simp_all
    rcases hrx with ⟨rfl, rfl⟩
    cases u₁ using FreeMonoid.inductionOn' with
    | one => rw [stepWord_one] at h₁; exact Or.inr (Or.inl ⟨by simp, h₁.symm⟩)
    | of_mul l₂ u₂ =>
      rw [stepWord_of_mul] at h₁; obtain ⟨x₂, hx₂, h₂⟩ := h₁
      have hx_edge : (l₂ = .a ∧ x₂ = .y1) ∨ (l₂ = .b ∧ x₂ = .y2) := by
        rcases (example6Graph_edge .x l₂ x₂).mp hx₂ with ⟨h', _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
          ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> simp_all
      rcases hx_edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases u₂ using FreeMonoid.inductionOn' with
        | one => rw [stepWord_one] at h₂; exact Or.inr (Or.inr (Or.inl ⟨by simp, h₂.symm⟩))
        | of_mul l₃ u₃ =>
          rw [stepWord_of_mul] at h₂; obtain ⟨x₃, hx₃, _⟩ := h₂
          rcases (example6Graph_edge .y1 l₃ x₃).mp hx₃ with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
            ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> simp_all
      · cases u₂ using FreeMonoid.inductionOn' with
        | one => rw [stepWord_one] at h₂; exact Or.inr (Or.inr (Or.inr ⟨by simp, h₂.symm⟩))
        | of_mul l₃ u₃ =>
          rw [stepWord_of_mul] at h₂; obtain ⟨x₃, hx₃, _⟩ := h₂
          rcases (example6Graph_edge .y2 l₃ x₃).mp hx₃ with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
            ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> simp_all

/-- Every confluent word pair at `r` in `example6Graph` also occurs at `s`. -/
theorem example6Graph_confluent_r_imp_s (u v : FreeMonoid Example6Label)
    (h : example6Graph.HasConfluentWord .r u v) : example6Graph.HasConfluentWord .s u v := by
  obtain ⟨m, hm⟩ := (example6Graph.hasConfluentWord_iff .r u v).mp h
  obtain ⟨hu, hv⟩ := (example6Graph.confluentWord_iff .r u v m).mp hm
  have hsu : ∀ w : FreeMonoid Example6Label,
      (w = 1 ∨ w = FreeMonoid.of .a ∨ w = FreeMonoid.of .a * FreeMonoid.of .a ∨
        w = FreeMonoid.of .a * FreeMonoid.of .b) → ∃ t, example6Graph.StepWord .s w t := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨.s, by simp⟩
    · exact ⟨.z1, by simp⟩
    · exact ⟨.w1, (example6Graph.stepWord_of_mul .s .w1 .a _).mpr ⟨.z1, by simp, by simp⟩⟩
    · exact ⟨.w2, (example6Graph.stepWord_of_mul .s .w2 .a _).mpr ⟨.z2, by simp, by simp⟩⟩
  rcases example6_step_r hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases example6_step_r hv with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
    cases h'
  · obtain ⟨t, ht⟩ := hsu 1 (Or.inl rfl); exact (example6Graph.hasConfluentWord_iff _ _ _).mpr
      ⟨t, (example6Graph.confluentWord_iff _ _ _ _).mpr ⟨ht, ht⟩⟩
  · obtain ⟨t, ht⟩ := hsu _ (Or.inr (Or.inl rfl))
    exact (example6Graph.hasConfluentWord_iff _ _ _).mpr
      ⟨t, (example6Graph.confluentWord_iff _ _ _ _).mpr ⟨ht, ht⟩⟩
  · obtain ⟨t, ht⟩ := hsu _ (Or.inr (Or.inr (Or.inl rfl)))
    exact (example6Graph.hasConfluentWord_iff _ _ _).mpr
      ⟨t, (example6Graph.confluentWord_iff _ _ _ _).mpr ⟨ht, ht⟩⟩
  · obtain ⟨t, ht⟩ := hsu _ (Or.inr (Or.inr (Or.inr rfl)))
    exact (example6Graph.hasConfluentWord_iff _ _ _).mpr
      ⟨t, (example6Graph.confluentWord_iff _ _ _ _).mpr ⟨ht, ht⟩⟩

/-- There is no graph morphism from `example6Graph_{↓r}` into `example6Graph` mapping `r` to
`s`. -/
theorem example6Graph_no_hom :
    ¬ ∃ h : (example6Graph.reachableSubgraph .r).Hom example6Graph,
      h (example6Graph.reachableRoot .r) = .s := by
  rintro ⟨h, hrs⟩
  have hrx : example6Graph.Reachable .r .x :=
    Reachable.single _ ((example6Graph.unlabeledAdj_iff .r .x).mpr ⟨.a, by simp⟩)
  have hry1 : example6Graph.Reachable .r .y1 :=
    Reachable.trans _ hrx (Reachable.single _ ((example6Graph.unlabeledAdj_iff .x .y1).mpr
      ⟨.a, by simp⟩))
  have hry2 : example6Graph.Reachable .r .y2 :=
    Reachable.trans _ hrx (Reachable.single _ ((example6Graph.unlabeledAdj_iff .x .y2).mpr
      ⟨.b, by simp⟩))
  have hsx := h.map_edge ((example6Graph.reachableSubgraph_edge .r (example6Graph.reachableRoot .r)
    ⟨.x, hrx⟩ .a).mpr (by simp [reachableRoot_coe]))
  rw [hrs] at hsx
  have hxy1 := h.map_edge ((example6Graph.reachableSubgraph_edge .r ⟨.x, hrx⟩ ⟨.y1, hry1⟩ .a).mpr
    (by simp))
  have hxy2 := h.map_edge ((example6Graph.reachableSubgraph_edge .r ⟨.x, hrx⟩ ⟨.y2, hry2⟩ .b).mpr
    (by simp))
  rcases (example6Graph_edge .s .a _).mp hsx with
    ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, _, hx⟩ | ⟨_, _, hx⟩ | ⟨h', _⟩ | ⟨h', _⟩
  · cases h'
  · cases h'
  · cases h'
  · rw [hx] at hxy2; simp at hxy2
  · rw [hx] at hxy1; simp at hxy1
  · cases h'
  · cases h'

end Example6

/-! ### 2. Example 4: Deterministic source-complete graph without `1`-propagating vertex -/
section Example4

/-- Two vertices `{r, s}` of `example4Graph` (`example4.eps`). -/
inductive Example4Vertex | r | s deriving DecidableEq

/-- Three labels `{a, b, c}` of `example4Graph`. -/
inductive Example4Label | a | b | c deriving DecidableEq

/-- Deterministic transition target of `example4Graph` (`cayleyter.tex`, lines 534–538). -/
def example4Target : Example4Vertex → Example4Label → Example4Vertex
  | .r, .a => .s | .r, .b => .s | .r, .c => .r
  | .s, .a => .s | .s, .b => .r | .s, .c => .r

/-- Two-vertex deterministic source-complete graph without `1`-propagating vertices. -/
def example4Graph : LabeledGraph Example4Vertex Example4Label where
  layer l := { Adj u v := example4Target u l = v }

@[simp] theorem example4Graph_edge (u : Example4Vertex) (l : Example4Label) (v : Example4Vertex) :
    example4Graph.Edge u l v ↔ example4Target u l = v := Iff.rfl

/-- `example4Graph` has no isolated vertices and is non-empty. -/
theorem example4Graph_isCaucalGraph : example4Graph.IsCaucalGraph :=
  isCaucal_of_nonempty_incident
    (fun u ↦ ⟨.a, example4Target u .a, Or.inl ((example4Graph_edge _ _ _).mpr rfl)⟩)
    ((example4Graph_edge .r .a .s).mpr rfl)

/-- `example4Graph` is deterministic. -/
theorem example4Graph_isDeterministic : example4Graph.IsDeterministic := by
  rw [isDeterministic_iff]; intro _ _ _ _ h₁ h₂
  rw [example4Graph_edge] at h₁ h₂; exact h₁.symm.trans h₂

/-- `example4Graph` is source-complete. -/
theorem example4Graph_isSourceComplete : example4Graph.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro u; rw [isSourceCompleteVertex_iff]; intro l _
  exact ⟨example4Target u l, (example4Graph_edge _ _ _).mpr rfl⟩

/-- No vertex of `example4Graph` is `1`-propagating. -/
theorem example4Graph_no_isOnePropagatingVertex :
    ∀ v : Example4Vertex, ¬ example4Graph.IsOnePropagatingVertex v := by
  intro v hv; rw [isOnePropagatingVertex_iff] at hv; cases v
  · have hr : example4Graph.HasConfluentWord .r (FreeMonoid.of .a) (FreeMonoid.of .b) :=
      (example4Graph.hasConfluentWord_iff _ _ _).mpr
        ⟨.s, (example4Graph.confluentWord_iff _ _ _ _).mpr ⟨by simp [example4Target],
          by simp [example4Target]⟩⟩
    obtain ⟨t, ht⟩ := (example4Graph.hasConfluentWord_iff _ _ _).mp
      (hv ((example4Graph.mem_labels_iff .a).mpr ⟨.r, .s, (example4Graph_edge _ _ _).mpr rfl⟩)
        ((example4Graph.mem_labels_iff .b).mpr ⟨.r, .s, (example4Graph_edge _ _ _).mpr rfl⟩)
        hr .s)
    obtain ⟨h₁, h₂⟩ := (example4Graph.confluentWord_iff _ _ _ _).mp ht
    rw [stepWord_of, example4Graph_edge] at h₁ h₂
    have hne := h₁.trans h₂.symm; simp [example4Target] at hne
  · have hs : example4Graph.HasConfluentWord .s (FreeMonoid.of .b) (FreeMonoid.of .c) :=
      (example4Graph.hasConfluentWord_iff _ _ _).mpr
        ⟨.r, (example4Graph.confluentWord_iff _ _ _ _).mpr ⟨by simp [example4Target],
          by simp [example4Target]⟩⟩
    obtain ⟨t, ht⟩ := (example4Graph.hasConfluentWord_iff _ _ _).mp
      (hv ((example4Graph.mem_labels_iff .b).mpr ⟨.r, .s, (example4Graph_edge _ _ _).mpr rfl⟩)
        ((example4Graph.mem_labels_iff .c).mpr ⟨.r, .r, (example4Graph_edge _ _ _).mpr rfl⟩)
        hs .r)
    obtain ⟨h₁, h₂⟩ := (example4Graph.confluentWord_iff _ _ _ _).mp ht
    rw [stepWord_of, example4Graph_edge] at h₁ h₂
    have hne := h₁.trans h₂.symm; simp [example4Target] at hne

end Example4

/-! ### 3. Example 0: Non-deterministic propagating 3-vertex graph -/
section Example0

/-- Vertices `{r, s, t}` of `example0`. -/
inductive Example0Vertex | r | s | t

/-- The 3-vertex graph `r ↔^a s ↔^a t` depicted in `example0.eps` (`arXiv:1903.06521v1`,
`%%Title: Example0.fig`: three vertices `r`, `s`, `t` and four `a`-labeled edges
`r → s`, `s → r`, `s → t`, `t → s`). -/
def example0Graph : LabeledGraph Example0Vertex Unit where
  layer _ :=
    { Adj u v :=
        (u = .r ∧ v = .s) ∨ (u = .s ∧ v = .r) ∨ (u = .s ∧ v = .t) ∨ (u = .t ∧ v = .s) }

@[simp] theorem example0Graph_edge (u : Example0Vertex) (a : Unit) (v : Example0Vertex) :
    example0Graph.Edge u a v ↔
      (u = .r ∧ v = .s) ∨ (u = .s ∧ v = .r) ∨ (u = .s ∧ v = .t) ∨ (u = .t ∧ v = .s) := Iff.rfl

/-- `example0Graph` has no isolated vertices and is non-empty. -/
theorem example0Graph_isCaucalGraph : example0Graph.IsCaucalGraph :=
  isCaucal_of_nonempty_incident (fun u ↦ by
    cases u with
    | r | t => exact ⟨(), .s, Or.inl (by simp)⟩
    | s => exact ⟨(), .r, Or.inl (by simp)⟩)
    (by simp : example0Graph.Edge .r () .s)

/-- `example0Graph` is source-complete. -/
theorem example0Graph_isSourceComplete : example0Graph.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro u; rw [isSourceCompleteVertex_iff]; intro _ _
  cases u with | r | t => exact ⟨.s, by simp⟩ | s => exact ⟨.r, by simp⟩

/-- `example0Graph` is not deterministic (`s →^a r` and `s →^a t`). -/
theorem example0Graph_not_isDeterministic : ¬ example0Graph.IsDeterministic := fun hdet ↦ by
  cases (example0Graph.isDeterministic_iff).mp hdet
    ((example0Graph_edge .s () .r).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    ((example0Graph_edge .s () .t).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

private def ex0Center : Example0Vertex → Bool | .s => true | _ => false
private def ex0Mid : Example0Vertex → Example0Vertex | .s => .r | _ => .s

private theorem example0Graph_stepWord_iff (u : FreeMonoid Unit) (hu : u ≠ 1)
    (x m : Example0Vertex) : example0Graph.StepWord x u m ↔
      ex0Center m = xor (ex0Center x) (decide ((FreeMonoid.toList u).length % 2 = 1)) := by
  induction u using FreeMonoid.inductionOn' generalizing x with
  | one => exact absurd rfl hu
  | of_mul a u ih =>
    by_cases hu1 : u = 1
    · subst hu1; rw [mul_one, stepWord_of]; cases x <;> cases m <;> simp [ex0Center]
    · rw [example0Graph.stepWord_of_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of]
      simp only [List.singleton_append, List.length_cons, ih hu1]
      have hb : decide (((FreeMonoid.toList u).length + 1) % 2 = 1) =
          !(decide ((FreeMonoid.toList u).length % 2 = 1)) := by
        rcases Nat.mod_two_eq_zero_or_one (FreeMonoid.toList u).length with h | h <;>
          simp [h, Nat.add_mod]
      rw [hb]; generalize decide ((FreeMonoid.toList u).length % 2 = 1) = b
      cases x <;> cases m <;> cases b <;> simp [ex0Center]

private theorem example0Graph_center_of_stepWord {x m : Example0Vertex} {u : FreeMonoid Unit}
    (h : example0Graph.StepWord x u m) :
    ex0Center m = xor (ex0Center x) (decide ((FreeMonoid.toList u).length % 2 = 1)) := by
  by_cases hu : u = 1
  · subst hu; rw [stepWord_one] at h; subst h; simp
  · exact (example0Graph_stepWord_iff u hu x m).mp h

private theorem example0Graph_par_eq {x m : Example0Vertex} {u v : FreeMonoid Unit}
    (hmu : example0Graph.StepWord x u m) (hmv : example0Graph.StepWord x v m) :
    (FreeMonoid.toList u).length % 2 = (FreeMonoid.toList v).length % 2 := by
  have h := (example0Graph_center_of_stepWord hmu).symm.trans (example0Graph_center_of_stepWord hmv)
  rcases Nat.mod_two_eq_zero_or_one (FreeMonoid.toList u).length with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one (FreeMonoid.toList v).length with hv | hv <;>
    cases hx : ex0Center x <;> simp_all

private theorem ex0_step_self {y : Example0Vertex} {w : FreeMonoid Unit}
    (hw : (FreeMonoid.toList w).length % 2 = 0) : example0Graph.StepWord y w y := by
  by_cases h1 : w = 1
  · subst h1; simp
  · rw [example0Graph_stepWord_iff w h1]; cases ex0Center y <;> simp [hw]

/-- `example0Graph` is propagating. -/
theorem example0Graph_isPropagating : example0Graph.IsPropagating := by
  rw [isPropagating_iff]; intro x; rw [isPropagatingVertex_iff]; intro u v huv y
  obtain ⟨m, hm⟩ := (example0Graph.hasConfluentWord_iff x u v).mp huv
  obtain ⟨hmu, hmv⟩ := (example0Graph.confluentWord_iff x u v m).mp hm
  have hpar := example0Graph_par_eq hmu hmv
  rcases Nat.mod_two_eq_zero_or_one (FreeMonoid.toList u).length with hu | hu
  · exact (example0Graph.hasConfluentWord_iff y u v).mpr ⟨y, (example0Graph.confluentWord_iff
      y u v y).mpr ⟨ex0_step_self hu, ex0_step_self (hpar.symm.trans hu)⟩⟩
  · have hu1 : u ≠ 1 := fun h ↦ by simp [h] at hu
    have hv1 : v ≠ 1 := fun h ↦ by simp [h] at hpar; omega
    have hz : ex0Center (ex0Mid y) = xor (ex0Center y) true := by cases y <;> rfl
    exact (example0Graph.hasConfluentWord_iff y u v).mpr ⟨ex0Mid y,
      (example0Graph.confluentWord_iff y u v (ex0Mid y)).mpr
        ⟨(example0Graph_stepWord_iff u hu1 y (ex0Mid y)).mpr (by simp [hz, hu]),
         (example0Graph_stepWord_iff v hv1 y (ex0Mid y)).mpr (by simp [hz, ← hpar, hu])⟩⟩

/-- `example0Graph` is not forward vertex-transitive (`s` has two successors while `r` has
one). -/
theorem example0Graph_not_isForwardVertexTransitive :
    ¬ example0Graph.IsForwardVertexTransitive := by
  intro hfvt
  obtain ⟨iso, hsr⟩ := (example0Graph.accessibleIso_iff .s .r).mp
    ((example0Graph.isForwardVertexTransitive_iff).mp hfvt .s .r)
  let rt := example0Graph.reachableRoot .s
  have hr := Reachable.single _ ((example0Graph.unlabeledAdj_iff .s .r).mpr ⟨(), by simp⟩)
  have ht := Reachable.single _ ((example0Graph.unlabeledAdj_iff .s .t).mpr ⟨(), by simp⟩)
  have h1 := (iso.map_edge_iff rt ⟨.r, hr⟩ ()).mpr (by simp [rt, reachableRoot_coe])
  have h2 := (iso.map_edge_iff rt ⟨.t, ht⟩ ()).mpr (by simp [rt, reachableRoot_coe])
  rw [hsr, reachableSubgraph_edge, reachableRoot_coe, example0Graph_edge] at h1 h2
  have hne : (⟨.r, hr⟩ : { x // example0Graph.Reachable .s x }) ≠ ⟨.t, ht⟩ :=
    fun h ↦ by cases congrArg Subtype.val h
  exact hne (iso.toEquiv.injective (Subtype.ext (by
    rcases h1 with ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    rcases h2 with ⟨_, h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try cases h
    exact h1'.trans h2'.symm)))

/-- In `example0Graph`, vertex `s` admits two `aa`-walks returning to `s` (`s →^a r →^a s` and
`s →^a t →^a s`) whose intermediate vertices (`r` and `t`) are distinct and distinct from `s`. -/
theorem example0Graph_internallyDisjoint_aa_s :
    ∃ (m : Example0Vertex) (vs₁ vs₂ : List Example0Vertex),
      example0Graph.LabeledWalk .s
        (FreeMonoid.toList (FreeMonoid.of () * FreeMonoid.of ())) vs₁ m ∧
      example0Graph.LabeledWalk .s
        (FreeMonoid.toList (FreeMonoid.of () * FreeMonoid.of ())) vs₂ m ∧
      (.s :: (vs₁.dropLast ++ vs₂.dropLast)).Nodup := by
  refine ⟨.s, [.r, .s], [.t, .s], ?_, ?_, ?_⟩
  · exact .cons (by simp) (.cons (by simp) (.nil _))
  · exact .cons (by simp) (.cons (by simp) (.nil _))
  · simp

/-- In `example0Graph`, no two `aa`-walks from `r` to a common target have pairwise distinct
intermediate vertices (every `aa`-walk from `r` passes through `s`). -/
theorem example0Graph_not_internallyDisjoint_aa_r :
    ¬ ∃ (m : Example0Vertex) (vs₁ vs₂ : List Example0Vertex),
      example0Graph.LabeledWalk .r
        (FreeMonoid.toList (FreeMonoid.of () * FreeMonoid.of ())) vs₁ m ∧
      example0Graph.LabeledWalk .r
        (FreeMonoid.toList (FreeMonoid.of () * FreeMonoid.of ())) vs₂ m ∧
      (.r :: (vs₁.dropLast ++ vs₂.dropLast)).Nodup := by
  rintro ⟨m, vs₁, vs₂, hw₁, hw₂, hnd⟩
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hw₁ hw₂
  obtain ⟨z₁, rfl, hz₁, _⟩ := walk_two_verts hw₁
  obtain ⟨z₂, rfl, hz₂, _⟩ := walk_two_verts hw₂
  have h₁ : z₁ = .s := by cases z₁ <;> simp_all
  have h₂ : z₂ = .s := by cases z₂ <;> simp_all
  subst h₁ h₂
  simp at hnd

end Example0

/-! ### 4. Four-vertex counterexample for Proposition `ForwardVertexTransitive` (b)/(c) -/
section SharpProp3b

/-- Four vertices `{s, p, q, u}` of the strict `ElementaryCycle` counterexample for
`ForwardVertexTransitive` (b) and (c). -/
inductive Prop3bVertex | s | p | q | u deriving DecidableEq

/-- The 4-vertex non-deterministic graph `s → p, s → q, p → u, q → u, u → s`. -/
def prop3bGraph : LabeledGraph Prop3bVertex Unit where
  layer _ :=
    { Adj x y :=
        (x = .s ∧ (y = .p ∨ y = .q)) ∨ ((x = .p ∨ x = .q) ∧ y = .u) ∨ (x = .u ∧ y = .s) }

@[simp] theorem prop3bGraph_edge (x : Prop3bVertex) (a : Unit) (y : Prop3bVertex) :
    prop3bGraph.Edge x a y ↔
      (x = .s ∧ (y = .p ∨ y = .q)) ∨ ((x = .p ∨ x = .q) ∧ y = .u) ∨ (x = .u ∧ y = .s) :=
  Iff.rfl

/-- `prop3bGraph` has no isolated vertices and is non-empty. -/
theorem prop3bGraph_isCaucalGraph : prop3bGraph.IsCaucalGraph :=
  isCaucal_of_nonempty_incident (fun x ↦ by
    cases x with
    | s => exact ⟨(), .p, Or.inl (by simp)⟩
    | p | q => exact ⟨(), .u, Or.inl (by simp)⟩
    | u => exact ⟨(), .s, Or.inl (by simp)⟩) (by simp : prop3bGraph.Edge .s () .p)

/-- `prop3bGraph` is source-complete. -/
theorem prop3bGraph_isSourceComplete : prop3bGraph.IsSourceComplete := by
  rw [isSourceComplete_iff]; intro x; rw [isSourceCompleteVertex_iff]; intro _ _
  cases x with
  | s => exact ⟨.p, by simp⟩
  | p | q => exact ⟨.u, by simp⟩
  | u => exact ⟨.s, by simp⟩

/-- `prop3bGraph` is not deterministic (`s → p` and `s → q`). -/
theorem prop3bGraph_not_isDeterministic : ¬ prop3bGraph.IsDeterministic := fun hdet ↦ by
  cases (prop3bGraph.isDeterministic_iff).mp hdet
    (by simp : prop3bGraph.Edge .s () .p) (by simp : prop3bGraph.Edge .s () .q)

private def prop3bPhase : Prop3bVertex → ℕ | .s => 0 | .p | .q => 1 | .u => 2

private theorem prop3b_step_phase {x y : Prop3bVertex} {w : FreeMonoid Unit}
    (h : prop3bGraph.StepWord x w y) :
    (prop3bPhase x + (FreeMonoid.toList w).length) % 3 = prop3bPhase y % 3 := by
  induction w using FreeMonoid.inductionOn' generalizing x with
  | one => rw [stepWord_one] at h; subst h; simp
  | of_mul a w ih =>
    rw [stepWord_of_mul] at h; obtain ⟨z, hxz, hzy⟩ := h
    have hz : (prop3bPhase x + 1) % 3 = prop3bPhase z % 3 := by
      cases x <;> cases z <;> simp_all [prop3bPhase]
    have hlen : (FreeMonoid.toList (FreeMonoid.of a * w)).length =
        (FreeMonoid.toList w).length + 1 := by simp
    rw [hlen, ← ih hzy]; omega

private def prop3bNext : Prop3bVertex → Prop3bVertex
  | .s => .p | .p | .q => .u | .u => .s

private theorem prop3bNext_edge (x : Prop3bVertex) : prop3bGraph.Edge x () (prop3bNext x) := by
  cases x <;> simp [prop3bNext]

private theorem prop3b_cycle3 (x : Prop3bVertex) :
    prop3bGraph.StepWord x (FreeMonoid.of () * FreeMonoid.of () * FreeMonoid.of ()) x := by
  have step3 (a b c d : Prop3bVertex) (h₁ : prop3bGraph.Edge a () b)
      (h₂ : prop3bGraph.Edge b () c) (h₃ : prop3bGraph.Edge c () d) :
      prop3bGraph.StepWord a (FreeMonoid.of () * FreeMonoid.of () * FreeMonoid.of ()) d :=
    (prop3bGraph.stepWord_mul _ _ _ _).mpr ⟨c, (prop3bGraph.stepWord_mul _ _ _ _).mpr ⟨b,
      (prop3bGraph.stepWord_of _ _ _).mpr h₁, (prop3bGraph.stepWord_of _ _ _).mpr h₂⟩,
      (prop3bGraph.stepWord_of _ _ _).mpr h₃⟩
  cases x with
  | s => exact step3 .s .p .u .s (by simp) (by simp) (by simp)
  | p => exact step3 .p .u .s .p (by simp) (by simp) (by simp)
  | q => exact step3 .q .u .s .q (by simp) (by simp) (by simp)
  | u => exact step3 .u .s .p .u (by simp) (by simp) (by simp)

private theorem prop3b_step_add_three_mul {x z : Prop3bVertex} {w w' : FreeMonoid Unit}
    (hw : prop3bGraph.StepWord x w z) (k : ℕ)
    (hlen : (FreeMonoid.toList w').length = (FreeMonoid.toList w).length + 3 * k) :
    prop3bGraph.StepWord x w' z := by
  have heq_word : ∀ a b : FreeMonoid Unit,
      (FreeMonoid.toList a).length = (FreeMonoid.toList b).length → a = b := fun a b hab ↦ by
    rw [← FreeMonoid.ofList_toList a, ← FreeMonoid.ofList_toList b]
    congr 1; exact List.ext_getElem hab fun i _ _ ↦ rfl
  have hrep : ∀ n : ℕ, ∃ c : FreeMonoid Unit,
      (FreeMonoid.toList c).length = 3 * n ∧ prop3bGraph.StepWord z c z := fun n ↦ by
    induction n with
    | zero => exact ⟨1, by simp, (prop3bGraph.stepWord_one z z).mpr rfl⟩
    | succ n ih =>
      obtain ⟨c, hclen, hcstep⟩ := ih
      refine ⟨c * (FreeMonoid.of () * FreeMonoid.of () * FreeMonoid.of ()), ?_, ?_⟩
      · simp [hclen]; omega
      · exact (prop3bGraph.stepWord_mul z z c _).mpr ⟨z, hcstep, prop3b_cycle3 z⟩
  obtain ⟨c, hclen, hcstep⟩ := hrep k
  have hwc : w' = w * c := heq_word w' (w * c) (by simp [hclen, hlen])
  rw [hwc]; exact (prop3bGraph.stepWord_mul x z w c).mpr ⟨z, hw, hcstep⟩

private theorem prop3b_exists_step (y : Prop3bVertex) (w : FreeMonoid Unit) :
    ∃ z : Prop3bVertex, prop3bGraph.StepWord y w z := by
  induction w using FreeMonoid.inductionOn' generalizing y with
  | one => exact ⟨y, (prop3bGraph.stepWord_one y y).mpr rfl⟩
  | of_mul a w ih =>
    obtain ⟨z, hz⟩ := ih (prop3bNext y)
    exact ⟨z, (prop3bGraph.stepWord_of_mul y z a w).mpr ⟨prop3bNext y, prop3bNext_edge y, hz⟩⟩

/-- `prop3bGraph` is a propagating graph. -/
theorem prop3bGraph_isPropagating : prop3bGraph.IsPropagating := by
  rw [isPropagating_iff]; intro x; rw [isPropagatingVertex_iff]; intro u v huv y
  obtain ⟨m, hm⟩ := (prop3bGraph.hasConfluentWord_iff x u v).mp huv
  obtain ⟨hmu, hmv⟩ := (prop3bGraph.confluentWord_iff x u v m).mp hm
  have hpu := prop3b_step_phase hmu; have hpv := prop3b_step_phase hmv
  have hmod : (FreeMonoid.toList u).length % 3 = (FreeMonoid.toList v).length % 3 := by omega
  rcases le_or_gt (FreeMonoid.toList u).length (FreeMonoid.toList v).length with hle | hlt
  · obtain ⟨z, hz⟩ := prop3b_exists_step y u
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hdiv : ∃ q : ℕ, k = 3 * q := ⟨k / 3, by omega⟩
    obtain ⟨q, hq⟩ := hdiv
    exact (prop3bGraph.hasConfluentWord_iff y u v).mpr ⟨z,
      (prop3bGraph.confluentWord_iff y u v z).mpr
        ⟨hz, prop3b_step_add_three_mul hz q (by omega)⟩⟩
  · obtain ⟨z, hz⟩ := prop3b_exists_step y v
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt)
    have hdiv : ∃ q : ℕ, k = 3 * q := ⟨k / 3, by omega⟩
    obtain ⟨q, hq⟩ := hdiv
    exact (prop3bGraph.hasConfluentWord_iff y u v).mpr ⟨z,
      (prop3bGraph.confluentWord_iff y u v z).mpr
        ⟨prop3b_step_add_three_mul hz q (by omega), hz⟩⟩

/-- `prop3bGraph` admits an elementary cycle `(aa, aa)` at vertex `s` (`s → p → u` and
`s → q → u`). -/
theorem prop3bGraph_elementaryCycle_s : prop3bGraph.ElementaryCycle .s
    (FreeMonoid.of () * FreeMonoid.of ()) (FreeMonoid.of () * FreeMonoid.of ()) := by
  refine (prop3bGraph.elementaryCycle_iff .s _ _).mpr ⟨by simp, .u, [.p, .u], [.q, .u], ?_, ?_, ?_⟩
  · exact .cons (by simp) (.cons (by simp) (.nil _))
  · exact .cons (by simp) (.cons (by simp) (.nil _))
  · decide

/-- `prop3bGraph` has no elementary cycle `(aa, aa)` at vertex `p`. -/
theorem prop3bGraph_not_elementaryCycle_p : ¬ prop3bGraph.ElementaryCycle .p
    (FreeMonoid.of () * FreeMonoid.of ()) (FreeMonoid.of () * FreeMonoid.of ()) := by
  intro hc
  obtain ⟨_, m, vs₁, vs₂, hw₁, hw₂, hnd⟩ := (prop3bGraph.elementaryCycle_iff _ _ _).mp hc
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hw₁ hw₂
  obtain ⟨z₁, rfl, hp₁, hz₁⟩ := walk_two_verts hw₁
  obtain ⟨z₂, rfl, hp₂, hz₂⟩ := walk_two_verts hw₂
  have hz1_eq : z₁ = .u := by cases z₁ <;> simp_all
  have hz2_eq : z₂ = .u := by cases z₂ <;> simp_all
  subst hz1_eq; subst hz2_eq
  have hm_eq : m = .s := by cases m <;> simp_all
  subst hm_eq; simp_all

/-- `prop3bGraph` is not elementary-propagating. -/
theorem prop3bGraph_not_isElementaryPropagating : ¬ prop3bGraph.IsElementaryPropagating := by
  intro hep
  exact prop3bGraph_not_elementaryCycle_p <|
    ((prop3bGraph.isElementaryPropagatingVertex_iff .s).mp
      ((prop3bGraph.isElementaryPropagating_iff).mp hep .s)) prop3bGraph_elementaryCycle_s .p

/-- `prop3bGraph` is not forward vertex-transitive (`s` has two distinct successors while `p`
has only one). -/
theorem prop3bGraph_not_isForwardVertexTransitive : ¬ prop3bGraph.IsForwardVertexTransitive := by
  intro hfvt
  obtain ⟨iso, hsp⟩ := (prop3bGraph.accessibleIso_iff .s .p).mp
    ((prop3bGraph.isForwardVertexTransitive_iff).mp hfvt .s .p)
  let rt := prop3bGraph.reachableRoot .s
  have hp := Reachable.single _ ((prop3bGraph.unlabeledAdj_iff .s .p).mpr ⟨(), by simp⟩)
  have hq := Reachable.single _ ((prop3bGraph.unlabeledAdj_iff .s .q).mpr ⟨(), by simp⟩)
  have h1 := (iso.map_edge_iff rt ⟨.p, hp⟩ ()).mpr (by simp [rt, reachableRoot_coe])
  have h2 := (iso.map_edge_iff rt ⟨.q, hq⟩ ()).mpr (by simp [rt, reachableRoot_coe])
  rw [hsp, reachableSubgraph_edge, reachableRoot_coe, prop3bGraph_edge] at h1 h2
  have hne : (⟨.p, hp⟩ : { x // prop3bGraph.Reachable .s x }) ≠ ⟨.q, hq⟩ :=
    fun h ↦ by cases congrArg Subtype.val h
  exact hne (iso.toEquiv.injective (Subtype.ext (by
    rcases h1 with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ <;> try cases h
    rcases h2 with ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> try cases h
    exact h1'.trans h2'.symm)))

end SharpProp3b

end Papers.arxiv_1903_06521
