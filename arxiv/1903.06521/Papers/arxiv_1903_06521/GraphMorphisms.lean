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

/-!
# Graph Morphisms, Transitivity, and Doubled Graphs

This module formalizes Section 2 of Didier Caucal, *On Cayley graphs of basic algebraic structures*
(`arXiv:1903.06521v1`), under standard Lean axioms:

1. **Rooted morphisms and accessible subgraphs**:
   - `LabeledGraph.isomorphism_of_rooted_hom`, `LabeledGraph.Hom.map_reachable`,
     `LabeledGraph.Iso.toHom`, `LabeledGraph.Iso.map_reachable_iff`,
     `LabeledGraph.reachableSubgraph_reachable_iff`, `LabeledGraph.reachableSubgraph_isRoot`,
     `LabeledGraph.reachableSubgraph_isDeterministic`.
   - Equivalence properties of accessible isomorphism: `LabeledGraph.accessibleIso_refl`,
     `LabeledGraph.accessibleIso_symm`, `LabeledGraph.accessibleIso_trans`.
2. **Vertex-transitivity and forward vertex-transitivity**:
   - `LabeledGraph.isForwardVertexTransitive_of_isVertexTransitive` and
     `LabeledGraph.isVertexTransitive_of_isStronglyConnected_isForwardVertexTransitive`.
   - Doubled-graph properties (`double_vertices`, `mem_double_labels_inl`,
     `mem_double_labels_inr`, `double_isDeterministic_iff`, `double_isCoDeterministic_iff`,
     `double_isSourceCompleteVertex_iff`, `double_isSourceComplete_iff`,
     `double_isTargetComplete_iff`, `double_unlabeledAdj_iff`, `double_reachable_iff`,
     `double_isStronglyConnected_iff`), `LabeledGraph.vertexIso_iff_double_accessibleIso`,
     `LabeledGraph.isVertexTransitive_iff_double_isForwardVertexTransitive`, and
     `LabeledGraph.chainWord_iff_mirrorInv`.
   - Completeness and adjacency characterizations:
     `LabeledGraph.isSourceComplete_of_isForwardVertexTransitive`,
     `LabeledGraph.isSourceAndTargetComplete_of_isVertexTransitive`,
     `LabeledGraph.isForwardVertexTransitive_iff_adj_root`, and
     `LabeledGraph.isVertexTransitive_iff_symmAdj`.

## Source correspondence

- Section 2 (`cayleyter.tex`, lines 244–356):
  - Lemma `\ref{Isomorphism}` (lines 244–249): `isomorphism_of_rooted_hom`.
  - Properties of `(forward) vertex-transitive` and doubled graphs (lines 286–323):
    `isForwardVertexTransitive_of_isVertexTransitive`,
    `isVertexTransitive_of_isStronglyConnected_isForwardVertexTransitive`, `double_vertices`,
    `mem_double_labels_inl`, `mem_double_labels_inr`, `double_isDeterministic_iff`,
    `double_isCoDeterministic_iff`, `double_isSourceCompleteVertex_iff`,
    `double_isSourceComplete_iff`, `double_isTargetComplete_iff`, `double_unlabeledAdj_iff`,
    `double_reachable_iff`, `double_isStronglyConnected_iff`,
    `vertexIso_iff_double_accessibleIso`,
    `isVertexTransitive_iff_double_isForwardVertexTransitive`, `chainWord_iff_mirrorInv`.
  - Fact `\ref{SourceComplet}` (lines 325–328):
    `isSourceComplete_of_isForwardVertexTransitive`,
    `isSourceAndTargetComplete_of_isVertexTransitive`.
  - Lemma `\ref{AccessTransitive}` (lines 333–339):
    `isForwardVertexTransitive_iff_adj_root`, `isVertexTransitive_iff_symmAdj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

namespace LabeledGraph

universe u v u'

section RootedIsomorphismsAndDouble

variable {V : Type u} {W : Type u'} {A : Type v}

private theorem rsingle {G : LabeledGraph V A} {s t : V} (h : G.UnlabeledAdj s t) :
    G.Reachable s t :=
  Reachable.single G h

private theorem rtrans {G : LabeledGraph V A} {r s t : V}
    (h₁ : G.Reachable r s) (h₂ : G.Reachable s t) : G.Reachable r t :=
  Reachable.trans G h₁ h₂

private theorem leftInv_of_rooted_hom {G : LabeledGraph V A} {H : LabeledGraph W A}
    {s : V} {t : W} (hG : G.IsDeterministic) (hs : G.IsRoot s)
    (g : G.Hom H) (h : H.Hom G) (hgs : g s = t) (hht : h t = s) (x : V) : h (g x) = x := by
  rw [isRoot_iff] at hs
  rw [isDeterministic_iff] at hG
  have hreach := (G.reachable_iff s x).mp (hs x)
  induction hreach with
  | refl => rw [hgs, hht]
  | tail _ hbc ih =>
    obtain ⟨a, he⟩ := (G.unlabeledAdj_iff _ _).mp hbc
    have hh : G.Edge (h (g _)) a (h (g _)) := h.map_edge (g.map_edge he)
    rw [ih] at hh
    exact hG hh he

/-- If `g : G → H` and `h : H → G` are graph morphisms between deterministic graphs rooted at
`s` and `t` with `g s = t` and `h t = s`, then `g` underlies a graph isomorphism `G ≡ H`. -/
theorem isomorphism_of_rooted_hom {G : LabeledGraph V A} {H : LabeledGraph W A}
    {s : V} {t : W} (hG : G.IsDeterministic) (hH : H.IsDeterministic)
    (hs : G.IsRoot s) (ht : H.IsRoot t)
    (g : G.Hom H) (h : H.Hom G) (hgs : g s = t) (hht : h t = s) :
    ∃ iso : G.Iso H, ⇑iso.toEquiv = ⇑g := by
  have hleft : Function.LeftInverse h g := leftInv_of_rooted_hom hG hs g h hgs hht
  have hright : Function.RightInverse h g := leftInv_of_rooted_hom hH ht h g hht hgs
  refine ⟨{ toEquiv := ⟨g, h, hleft, hright⟩, map_edge_iff' := fun x y a ↦ ⟨fun he ↦ ?_,
    fun he ↦ g.map_edge he⟩ }, rfl⟩
  have hh := h.map_edge he
  change G.Edge (h (g x)) a (h (g y)) at hh
  rwa [hleft x, hleft y] at hh

/-- Graph morphisms preserve unlabeled reachability. -/
theorem Hom.map_reachable {G : LabeledGraph V A} {H : LabeledGraph W A}
    (f : G.Hom H) {s t : V} (h : G.Reachable s t) : H.Reachable (f s) (f t) := by
  rw [reachable_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨a, he⟩ := (G.unlabeledAdj_iff _ _).mp hbc
    exact ih.tail ((H.unlabeledAdj_iff _ _).mpr ⟨a, f.map_edge he⟩)

/-- Underlying graph morphism of an isomorphism. -/
def Iso.toHom {G : LabeledGraph V A} {H : LabeledGraph W A} (f : G.Iso H) : G.Hom H where
  toFun := f.toEquiv
  map_edge' _ _ _ he := (f.map_edge_iff _ _ _).mpr he

/-- Application of the underlying graph morphism of an isomorphism. -/
@[simp]
theorem Iso.toHom_apply {G : LabeledGraph V A} {H : LabeledGraph W A} (f : G.Iso H) (s : V) :
    f.toHom s = f.toEquiv s := by
  simp [Iso.toHom]

/-- Graph isomorphisms preserve and reflect unlabeled reachability. -/
theorem Iso.map_reachable_iff {G : LabeledGraph V A} {H : LabeledGraph W A}
    (f : G.Iso H) (s t : V) :
    H.Reachable (f.toEquiv s) (f.toEquiv t) ↔ G.Reachable s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [Iso.toHom_apply] using f.toHom.map_reachable h⟩
  have h' := f.symm.toHom.map_reachable h
  simpa using h'

/-- Reachability inside `G.reachableSubgraph r` coincides with reachability in `G`. -/
theorem reachableSubgraph_reachable_iff (G : LabeledGraph V A) (r : V)
    (x y : { z : V // G.Reachable r z }) :
    (G.reachableSubgraph r).Reachable x y ↔ G.Reachable x.1 y.1 := by
  rw [reachable_iff, reachable_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨a, he⟩ := ((G.reachableSubgraph r).unlabeledAdj_iff _ _).mp hbc
      exact ih.tail
        ((G.unlabeledAdj_iff _ _).mpr ⟨a, (G.reachableSubgraph_edge r _ _ a).mp he⟩)
  · have hval : ∀ z : V, Relation.ReflTransGen G.UnlabeledAdj x.1 z →
        ∀ hz : G.Reachable r z,
          Relation.ReflTransGen (G.reachableSubgraph r).UnlabeledAdj x ⟨z, hz⟩ := by
      intro z hxz
      induction hxz with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | tail hxy' hyz ih =>
        intro hz
        have hy : G.Reachable r _ := rtrans x.2 ((G.reachable_iff _ _).mpr hxy')
        obtain ⟨a, he⟩ := (G.unlabeledAdj_iff _ _).mp hyz
        exact (ih hy).tail (((G.reachableSubgraph r).unlabeledAdj_iff _ _).mpr
          ⟨a, (G.reachableSubgraph_edge r _ _ a).mpr he⟩)
    exact hval y.1 h y.2

/-- The base vertex `G.reachableRoot r` is a root of `G.reachableSubgraph r`. -/
theorem reachableSubgraph_isRoot (G : LabeledGraph V A) (r : V) :
    (G.reachableSubgraph r).IsRoot (G.reachableRoot r) := by
  rw [isRoot_iff]
  intro x
  rw [reachableSubgraph_reachable_iff, reachableRoot_coe]
  exact x.2

/-- The accessible subgraph `G.reachableSubgraph r` inherits determinism from `G`. -/
theorem reachableSubgraph_isDeterministic {G : LabeledGraph V A}
    (hdet : G.IsDeterministic) (r : V) : (G.reachableSubgraph r).IsDeterministic := by
  rw [isDeterministic_iff] at hdet ⊢
  intro x y z a hxy hxz
  exact Subtype.ext (hdet ((G.reachableSubgraph_edge r x y a).mp hxy)
    ((G.reachableSubgraph_edge r x z a).mp hxz))

/-- Accessible isomorphism is reflexive. -/
theorem accessibleIso_refl (G : LabeledGraph V A) (s : V) : G.AccessibleIso s s :=
  (G.accessibleIso_iff s s).mpr
    ⟨Iso.refl (G.reachableSubgraph s), Iso.refl_apply (G.reachableSubgraph s) (G.reachableRoot s)⟩

/-- Accessible isomorphism is symmetric. -/
theorem accessibleIso_symm {G : LabeledGraph V A} {s t : V}
    (h : G.AccessibleIso s t) : G.AccessibleIso t s := by
  obtain ⟨iso, hroot⟩ := (G.accessibleIso_iff s t).mp h
  refine (G.accessibleIso_iff t s).mpr ⟨iso.symm, ?_⟩
  rw [Iso.symm_apply, ← hroot, Equiv.symm_apply_apply]

/-- Accessible isomorphism is transitive. -/
theorem accessibleIso_trans {G : LabeledGraph V A} {r s t : V}
    (h₁ : G.AccessibleIso r s) (h₂ : G.AccessibleIso s t) : G.AccessibleIso r t := by
  obtain ⟨iso₁, hr₁⟩ := (G.accessibleIso_iff r s).mp h₁
  obtain ⟨iso₂, hr₂⟩ := (G.accessibleIso_iff s t).mp h₂
  refine (G.accessibleIso_iff r t).mpr ⟨iso₁.trans iso₂, ?_⟩
  rw [Iso.trans_apply, hr₁, hr₂]

private def restrictIsoToReachable {G : LabeledGraph V A} (iso : G.Iso G) {s t : V}
    (hst : iso.toEquiv s = t) : (G.reachableSubgraph s).Iso (G.reachableSubgraph t) where
  toEquiv := {
    toFun := fun x ↦ ⟨iso.toEquiv x.1, by rw [← hst, iso.map_reachable_iff]; exact x.2⟩
    invFun := fun y ↦ ⟨iso.toEquiv.symm y.1, by
      have h : G.Reachable (iso.toEquiv s) (iso.toEquiv (iso.toEquiv.symm y.1)) := by
        simpa [hst] using y.2
      exact (iso.map_reachable_iff s _).mp h⟩
    left_inv := fun x ↦ Subtype.ext (iso.toEquiv.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (iso.toEquiv.apply_symm_apply y.1)
  }
  map_edge_iff' x y a := by
    rw [reachableSubgraph_edge, reachableSubgraph_edge]
    exact iso.map_edge_iff x.1 y.1 a

/-- Every vertex-transitive graph is forward vertex-transitive. -/
theorem isForwardVertexTransitive_of_isVertexTransitive {G : LabeledGraph V A}
    (h : G.IsVertexTransitive) : G.IsForwardVertexTransitive := by
  rw [isVertexTransitive_iff] at h
  rw [isForwardVertexTransitive_iff]
  intro s t
  obtain ⟨iso, hst⟩ := (G.vertexIso_iff s t).mp (h s t)
  exact (G.accessibleIso_iff s t).mpr ⟨restrictIsoToReachable iso hst,
    Subtype.ext (by simp [restrictIsoToReachable, hst])⟩

/-- Every strongly connected forward vertex-transitive graph is vertex-transitive. -/
theorem isVertexTransitive_of_isStronglyConnected_isForwardVertexTransitive {G : LabeledGraph V A}
    (hsc : G.IsStronglyConnected) (hfvt : G.IsForwardVertexTransitive) :
    G.IsVertexTransitive := by
  rw [isStronglyConnected_iff] at hsc
  rw [isForwardVertexTransitive_iff] at hfvt
  rw [isVertexTransitive_iff]
  intro s t
  obtain ⟨iso, hroot⟩ := (G.accessibleIso_iff s t).mp (hfvt s t)
  refine (G.vertexIso_iff s t).mpr ⟨{
    toEquiv := ⟨fun x ↦ (iso.toEquiv ⟨x, hsc s x⟩).1,
      fun y ↦ (iso.toEquiv.symm ⟨y, hsc t y⟩).1,
      fun x ↦ congrArg Subtype.val (iso.toEquiv.symm_apply_apply ⟨x, hsc s x⟩),
      fun y ↦ congrArg Subtype.val (iso.toEquiv.apply_symm_apply ⟨y, hsc t y⟩)⟩
    map_edge_iff' := fun x y a ↦ by
      simpa only [Equiv.coe_fn_mk, reachableSubgraph_edge] using
        iso.map_edge_iff ⟨x, hsc s x⟩ ⟨y, hsc s y⟩ a
  }, ?_⟩
  have h1 : (⟨s, hsc s s⟩ : { x : V // G.Reachable s x }) = G.reachableRoot s :=
    Subtype.ext (G.reachableRoot_coe s).symm
  simp only [Equiv.coe_fn_mk]
  rw [h1, hroot, G.reachableRoot_coe]

/-- Label membership in `G.reverse` coincides with label membership in `G`. -/
theorem mem_reverse_labels (G : LabeledGraph V A) (a : A) :
    a ∈ G.reverse.labels ↔ a ∈ G.labels := by
  simp only [mem_labels_iff, reverse_edge]
  exact ⟨fun ⟨s, t, h⟩ ↦ ⟨t, s, h⟩, fun ⟨s, t, h⟩ ↦ ⟨t, s, h⟩⟩

/-- `G.double` has the same non-isolated vertices as `G`. -/
@[simp]
theorem double_vertices (G : LabeledGraph V A) : G.double.vertices = G.vertices := by
  ext s
  simp only [mem_vertices_iff]
  constructor
  · rintro ⟨a | a, t, h | h⟩
    · exact ⟨a, t, Or.inl ((G.double_edge_inl s t a).mp h)⟩
    · exact ⟨a, t, Or.inr ((G.double_edge_inl t s a).mp h)⟩
    · exact ⟨a, t, Or.inr ((G.double_edge_inr s t a).mp h)⟩
    · exact ⟨a, t, Or.inl ((G.double_edge_inr t s a).mp h)⟩
  · rintro ⟨a, t, h | h⟩
    · exact ⟨Sum.inl a, t, Or.inl ((G.double_edge_inl s t a).mpr h)⟩
    · exact ⟨Sum.inl a, t, Or.inr ((G.double_edge_inl t s a).mpr h)⟩

/-- Direct label membership in `G.double.labels`. -/
theorem mem_double_labels_inl (G : LabeledGraph V A) (a : A) :
    Sum.inl a ∈ G.double.labels ↔ a ∈ G.labels := by
  simp [mem_labels_iff]

/-- Inverse label membership in `G.double.labels`. -/
theorem mem_double_labels_inr (G : LabeledGraph V A) (a : A) :
    Sum.inr a ∈ G.double.labels ↔ a ∈ G.labels := by
  simp only [mem_labels_iff, double_edge_inr]
  exact ⟨fun ⟨s, t, h⟩ ↦ ⟨t, s, h⟩, fun ⟨s, t, h⟩ ↦ ⟨t, s, h⟩⟩

/-- `G.double` is deterministic iff `G` is both deterministic and co-deterministic. -/
theorem double_isDeterministic_iff (G : LabeledGraph V A) :
    G.double.IsDeterministic ↔ G.IsDeterministic ∧ G.IsCoDeterministic := by
  rw [isDeterministic_iff, isDeterministic_iff, isCoDeterministic_iff, isDeterministic_iff]
  refine ⟨fun h ↦ ⟨fun {r s t a} he₁ he₂ ↦
      h ((G.double_edge_inl r s a).mpr he₁) ((G.double_edge_inl r t a).mpr he₂),
    fun {r s t a} he₁ he₂ ↦
      h ((G.double_edge_inr r s a).mpr ((G.reverse_edge r a s).mp he₁))
        ((G.double_edge_inr r t a).mpr ((G.reverse_edge r a t).mp he₂))⟩, ?_⟩
  rintro ⟨hdet, hcodet⟩ r s t (a | a) he₁ he₂
  · exact hdet ((G.double_edge_inl r s a).mp he₁) ((G.double_edge_inl r t a).mp he₂)
  · exact hcodet ((G.reverse_edge r a s).mpr ((G.double_edge_inr r s a).mp he₁))
      ((G.reverse_edge r a t).mpr ((G.double_edge_inr r t a).mp he₂))

/-- `G.double` is co-deterministic iff `G` is both co-deterministic and deterministic. -/
theorem double_isCoDeterministic_iff (G : LabeledGraph V A) :
    G.double.IsCoDeterministic ↔ G.IsCoDeterministic ∧ G.IsDeterministic := by
  rw [isCoDeterministic_iff, isDeterministic_iff, isCoDeterministic_iff, isDeterministic_iff,
    isDeterministic_iff]
  refine ⟨fun h ↦ ⟨fun {r s t a} he₁ he₂ ↦
      h ((G.double.reverse_edge r (Sum.inl a) s).mpr
          ((G.double_edge_inl s r a).mpr ((G.reverse_edge r a s).mp he₁)))
        ((G.double.reverse_edge r (Sum.inl a) t).mpr
          ((G.double_edge_inl t r a).mpr ((G.reverse_edge r a t).mp he₂))),
    fun {r s t a} he₁ he₂ ↦
      h ((G.double.reverse_edge r (Sum.inr a) s).mpr ((G.double_edge_inr s r a).mpr he₁))
        ((G.double.reverse_edge r (Sum.inr a) t).mpr ((G.double_edge_inr t r a).mpr he₂))⟩, ?_⟩
  rintro ⟨hcodet, hdet⟩ r s t (a | a) he₁ he₂
  · exact hcodet
      ((G.reverse_edge r a s).mpr
        ((G.double_edge_inl s r a).mp ((G.double.reverse_edge r (Sum.inl a) s).mp he₁)))
      ((G.reverse_edge r a t).mpr
        ((G.double_edge_inl t r a).mp ((G.double.reverse_edge r (Sum.inl a) t).mp he₂)))
  · exact hdet
      ((G.double_edge_inr s r a).mp ((G.double.reverse_edge r (Sum.inr a) s).mp he₁))
      ((G.double_edge_inr t r a).mp ((G.double.reverse_edge r (Sum.inr a) t).mp he₂))

/-- Vertex `r` is source-complete in `G.double` iff it is source- and target-complete in `G`. -/
theorem double_isSourceCompleteVertex_iff (G : LabeledGraph V A) (r : V) :
    G.double.IsSourceCompleteVertex r ↔
      G.IsSourceCompleteVertex r ∧ G.IsTargetCompleteVertex r := by
  rw [isSourceCompleteVertex_iff, isSourceCompleteVertex_iff, isTargetCompleteVertex_iff,
    isSourceCompleteVertex_iff]
  refine ⟨fun h ↦ ⟨fun a ha ↦ by
      obtain ⟨s, hs⟩ := h (Sum.inl a) ((G.mem_double_labels_inl a).mpr ha)
      exact ⟨s, (G.double_edge_inl r s a).mp hs⟩,
    fun a ha ↦ by
      obtain ⟨s, hs⟩ := h (Sum.inr a)
        ((G.mem_double_labels_inr a).mpr ((G.mem_reverse_labels a).mp ha))
      exact ⟨s, (G.reverse_edge r a s).mpr ((G.double_edge_inr r s a).mp hs)⟩⟩, ?_⟩
  rintro ⟨hsc, htc⟩ (a | a) ha
  · obtain ⟨s, hs⟩ := hsc a ((G.mem_double_labels_inl a).mp ha)
    exact ⟨s, (G.double_edge_inl r s a).mpr hs⟩
  · obtain ⟨s, hs⟩ := htc a ((G.mem_reverse_labels a).mpr ((G.mem_double_labels_inr a).mp ha))
    exact ⟨s, (G.double_edge_inr r s a).mpr ((G.reverse_edge r a s).mp hs)⟩

/-- `G.double` is source-complete iff `G` is both source-complete and target-complete. -/
theorem double_isSourceComplete_iff (G : LabeledGraph V A) :
    G.double.IsSourceComplete ↔ G.IsSourceComplete ∧ G.IsTargetComplete := by
  simp only [isSourceComplete_iff, isTargetComplete_iff, double_isSourceCompleteVertex_iff,
    forall_and]

/-- `G.double` is target-complete iff `G` is both target-complete and source-complete. -/
theorem double_isTargetComplete_iff (G : LabeledGraph V A) :
    G.double.IsTargetComplete ↔ G.IsTargetComplete ∧ G.IsSourceComplete := by
  rw [isTargetComplete_iff, isTargetComplete_iff, isSourceComplete_iff]
  simp only [isTargetCompleteVertex_iff, isSourceCompleteVertex_iff, mem_reverse_labels]
  refine ⟨fun h ↦ ⟨fun r a ha ↦ by
      obtain ⟨s, hs⟩ := h r (Sum.inl a) ((G.mem_double_labels_inl a).mpr ha)
      exact ⟨s, (G.reverse_edge r a s).mpr
        ((G.double_edge_inl s r a).mp ((G.double.reverse_edge r (Sum.inl a) s).mp hs))⟩,
    fun r a ha ↦ by
      obtain ⟨s, hs⟩ := h r (Sum.inr a) ((G.mem_double_labels_inr a).mpr ha)
      exact ⟨s, (G.double_edge_inr s r a).mp ((G.double.reverse_edge r (Sum.inr a) s).mp hs)⟩⟩,
    ?_⟩
  rintro ⟨htc, hsc⟩ r (a | a) ha
  · obtain ⟨s, hs⟩ := htc r a ((G.mem_double_labels_inl a).mp ha)
    exact ⟨s, (G.double.reverse_edge r (Sum.inl a) s).mpr
      ((G.double_edge_inl s r a).mpr ((G.reverse_edge r a s).mp hs))⟩
  · obtain ⟨s, hs⟩ := hsc r a ((G.mem_double_labels_inr a).mp ha)
    exact ⟨s, (G.double.reverse_edge r (Sum.inr a) s).mpr ((G.double_edge_inr s r a).mpr hs)⟩

/-- Unlabeled adjacency in `G.double` coincides with symmetric adjacency in `G`. -/
theorem double_unlabeledAdj_iff (G : LabeledGraph V A) (s t : V) :
    G.double.UnlabeledAdj s t ↔ G.SymmAdj s t := by
  rw [unlabeledAdj_iff, symmAdj_iff, unlabeledAdj_iff, unlabeledAdj_iff]
  exact ⟨fun ⟨l, h⟩ ↦ match l with
      | Sum.inl a => Or.inl ⟨a, (G.double_edge_inl s t a).mp h⟩
      | Sum.inr a => Or.inr ⟨a, (G.double_edge_inr s t a).mp h⟩,
    fun h ↦ match h with
      | Or.inl ⟨a, h⟩ => ⟨Sum.inl a, (G.double_edge_inl s t a).mpr h⟩
      | Or.inr ⟨a, h⟩ => ⟨Sum.inr a, (G.double_edge_inr s t a).mpr h⟩⟩

/-- Reachability in `G.double` coincides with symmetric unlabeled connectivity in `G`. -/
theorem double_reachable_iff (G : LabeledGraph V A) (s t : V) :
    G.double.Reachable s t ↔ Relation.ReflTransGen G.SymmAdj s t := by
  rw [reachable_iff]
  have hrel : G.double.UnlabeledAdj = G.SymmAdj := by
    ext x y
    exact G.double_unlabeledAdj_iff x y
  rw [hrel]

/-- `G.double` is strongly connected iff `G` is connected. -/
theorem double_isStronglyConnected_iff (G : LabeledGraph V A) :
    G.double.IsStronglyConnected ↔ G.IsConnected := by
  simp only [isStronglyConnected_iff, isConnected_iff, double_reachable_iff]

private theorem double_reachable_symm (G : LabeledGraph V A) {s t : V}
    (h : G.double.Reachable s t) : G.double.Reachable t s := by
  rw [double_reachable_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    have hsymm : G.SymmAdj _ _ := (G.symmAdj_iff _ _).mpr ((G.symmAdj_iff _ _).mp hbc).symm
    exact (Relation.ReflTransGen.single hsymm).trans ih

private theorem double_reachable_of_edge (G : LabeledGraph V A) {x y : V} {a : A}
    (he : G.Edge x a y) : G.double.Reachable x y :=
  rsingle ((G.double_unlabeledAdj_iff x y).mpr
    ((G.symmAdj_iff x y).mpr (Or.inl ((G.unlabeledAdj_iff x y).mpr ⟨a, he⟩))))

/-- Two vertices are isomorphic in `G` iff they are accessible-isomorphic in `G.double`. -/
theorem vertexIso_iff_double_accessibleIso (G : LabeledGraph V A) (s t : V) :
    G.VertexIso s t ↔ G.double.AccessibleIso s t := by
  classical
  constructor
  · intro h
    obtain ⟨iso, hst⟩ := (G.vertexIso_iff s t).mp h
    let diso : G.double.Iso G.double := {
      toEquiv := iso.toEquiv
      map_edge_iff' := fun x y l ↦ match l with
        | Sum.inl a => by
          simp only [double_edge_inl]
          exact iso.map_edge_iff x y a
        | Sum.inr a => by
          simp only [double_edge_inr]
          exact iso.map_edge_iff y x a
    }
    exact (G.double.accessibleIso_iff s t).mpr
      ⟨restrictIsoToReachable diso hst, Subtype.ext (by simp [restrictIsoToReachable, diso, hst])⟩
  · intro h
    obtain ⟨iso, hroot⟩ := (G.double.accessibleIso_iff s t).mp h
    by_cases hst : G.double.Reachable s t
    · have hcomp : ∀ x : V, G.double.Reachable s x ↔ G.double.Reachable t x :=
        fun x ↦ ⟨fun hsx ↦ rtrans (G.double_reachable_symm hst) hsx, fun htx ↦ rtrans hst htx⟩
      let toFun : V → V := fun x ↦
        if hx : G.double.Reachable s x then (iso.toEquiv ⟨x, hx⟩).1 else x
      let invFun : V → V := fun y ↦
        if hy : G.double.Reachable t y then (iso.symm.toEquiv ⟨y, hy⟩).1 else y
      have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
        by_cases hx : G.double.Reachable s x
        · have hfx : toFun x = (iso.toEquiv ⟨x, hx⟩).1 := by simp [toFun, hx]
          have hy : G.double.Reachable t (toFun x) := hfx ▸ (iso.toEquiv ⟨x, hx⟩).2
          have hsub : (⟨toFun x, hy⟩ : { y : V // G.double.Reachable t y }) =
              iso.toEquiv ⟨x, hx⟩ := Subtype.ext hfx
          have hinv : invFun (toFun x) = (iso.symm.toEquiv ⟨toFun x, hy⟩).1 := by
            simp [invFun, hy]
          rw [hinv, hsub, Iso.symm_apply, Equiv.symm_apply_apply]
        · have hfx : toFun x = x := by simp [toFun, hx]
          have hny : ¬ G.double.Reachable t x := fun hy ↦ hx ((hcomp x).mpr hy)
          simp [invFun, hfx, hny]
      have hright : Function.RightInverse invFun toFun := fun y ↦ by
        by_cases hy : G.double.Reachable t y
        · have hgy : invFun y = (iso.symm.toEquiv ⟨y, hy⟩).1 := by simp [invFun, hy]
          have hx : G.double.Reachable s (invFun y) := hgy ▸ (iso.symm.toEquiv ⟨y, hy⟩).2
          have hsub : (⟨invFun y, hx⟩ : { x : V // G.double.Reachable s x }) =
              iso.symm.toEquiv ⟨y, hy⟩ := Subtype.ext hgy
          have hfwd : toFun (invFun y) = (iso.toEquiv ⟨invFun y, hx⟩).1 := by
            simp [toFun, hx]
          rw [hfwd, hsub, Iso.symm_apply, Equiv.apply_symm_apply]
        · have hgy : invFun y = y := by simp [invFun, hy]
          have hnx : ¬ G.double.Reachable s y := fun hx ↦ hy ((hcomp y).mp hx)
          simp [toFun, hgy, hnx]
      have hfwd : ∀ x y a, G.Edge x a y → G.Edge (toFun x) a (toFun y) := fun x y a he ↦ by
        have hxy := G.double_reachable_of_edge he
        by_cases hx : G.double.Reachable s x
        · have hy : G.double.Reachable s y := rtrans hx hxy
          have hfx : toFun x = (iso.toEquiv ⟨x, hx⟩).1 := by simp [toFun, hx]
          have hfy : toFun y = (iso.toEquiv ⟨y, hy⟩).1 := by simp [toFun, hy]
          rw [hfx, hfy, ← G.double_edge_inl, ← G.double.reachableSubgraph_edge t]
          exact (iso.map_edge_iff ⟨x, hx⟩ ⟨y, hy⟩ (Sum.inl a)).mpr
            ((G.double.reachableSubgraph_edge s _ _ _).mpr ((G.double_edge_inl x y a).mpr he))
        · have hny : ¬ G.double.Reachable s y :=
            fun hy ↦ hx (rtrans hy (G.double_reachable_symm hxy))
          simpa [toFun, hx, hny] using he
      have hrev : ∀ x y a, G.Edge x a y → G.Edge (invFun x) a (invFun y) := fun x y a he ↦ by
        have hxy := G.double_reachable_of_edge he
        by_cases hx : G.double.Reachable t x
        · have hy : G.double.Reachable t y := rtrans hx hxy
          have hgx : invFun x = (iso.symm.toEquiv ⟨x, hx⟩).1 := by simp [invFun, hx]
          have hgy : invFun y = (iso.symm.toEquiv ⟨y, hy⟩).1 := by simp [invFun, hy]
          rw [hgx, hgy, ← G.double_edge_inl, ← G.double.reachableSubgraph_edge s]
          exact (iso.symm.map_edge_iff ⟨x, hx⟩ ⟨y, hy⟩ (Sum.inl a)).mpr
            ((G.double.reachableSubgraph_edge t _ _ _).mpr ((G.double_edge_inl x y a).mpr he))
        · have hny : ¬ G.double.Reachable t y :=
            fun hy ↦ hx (rtrans hy (G.double_reachable_symm hxy))
          simpa [invFun, hx, hny] using he
      refine (G.vertexIso_iff s t).mpr ⟨{
        toEquiv := ⟨toFun, invFun, hleft, hright⟩
        map_edge_iff' := fun x y a ↦ ⟨fun he ↦ by
          have h' := hrev (toFun x) (toFun y) a he
          rwa [hleft x, hleft y] at h', hfwd x y a⟩
      }, ?_⟩
      have hs : G.double.Reachable s s := G.double.reachable_refl s
      have hfs : toFun s = (iso.toEquiv ⟨s, hs⟩).1 := by simp [toFun]
      have hs_eq : (⟨s, hs⟩ : { x : V // G.double.Reachable s x }) = G.double.reachableRoot s :=
        Subtype.ext (G.double.reachableRoot_coe s).symm
      rw [show (⟨toFun, invFun, hleft, hright⟩ : Equiv V V) s = toFun s from rfl,
        hfs, hs_eq, hroot, G.double.reachableRoot_coe]
    · have hdisj : ∀ x : V, G.double.Reachable s x → G.double.Reachable t x → False :=
        fun x hsx htx ↦ hst (rtrans hsx (G.double_reachable_symm htx))
      let e : V → V := fun x ↦
        if hsx : G.double.Reachable s x then (iso.toEquiv ⟨x, hsx⟩).1
        else if htx : G.double.Reachable t x then (iso.symm.toEquiv ⟨x, htx⟩).1
        else x
      have he_pos : ∀ y (hy : G.double.Reachable s y), e y = (iso.toEquiv ⟨y, hy⟩).1 :=
        fun y hy ↦ by simp [e, hy]
      have he_neg_pos : ∀ y, ¬ G.double.Reachable s y → ∀ (hy : G.double.Reachable t y),
          e y = (iso.symm.toEquiv ⟨y, hy⟩).1 :=
        fun y hny hy ↦ by simp [e, hny, hy]
      have he_neg_neg : ∀ y, ¬ G.double.Reachable s y → ¬ G.double.Reachable t y → e y = y :=
        fun y hny hnty ↦ by simp [e, hny, hnty]
      have hinv : Function.LeftInverse e e := fun x ↦ by
        by_cases hsx : G.double.Reachable s x
        · have hex := he_pos x hsx
          have htex : G.double.Reachable t (e x) := hex ▸ (iso.toEquiv ⟨x, hsx⟩).2
          have hnsex : ¬ G.double.Reachable s (e x) := fun h' ↦ hdisj (e x) h' htex
          have h1 := he_neg_pos (e x) hnsex htex
          have hsub : (⟨e x, htex⟩ : { y : V // G.double.Reachable t y }) =
              iso.toEquiv ⟨x, hsx⟩ := Subtype.ext hex
          rw [h1, hsub, Iso.symm_apply, Equiv.symm_apply_apply]
        · by_cases htx : G.double.Reachable t x
          · have hex := he_neg_pos x hsx htx
            have hsex : G.double.Reachable s (e x) := hex ▸ (iso.symm.toEquiv ⟨x, htx⟩).2
            have h1 := he_pos (e x) hsex
            have hsub : (⟨e x, hsex⟩ : { y : V // G.double.Reachable s y }) =
                iso.symm.toEquiv ⟨x, htx⟩ := Subtype.ext hex
            rw [h1, hsub, Iso.symm_apply, Equiv.apply_symm_apply]
          · rw [he_neg_neg x hsx htx, he_neg_neg x hsx htx]
      have hfwd : ∀ x y a, G.Edge x a y → G.Edge (e x) a (e y) := fun x y a he ↦ by
        have hxy := G.double_reachable_of_edge he
        have hyx := G.double_reachable_symm hxy
        by_cases hsx : G.double.Reachable s x
        · have hsy : G.double.Reachable s y := rtrans hsx hxy
          rw [he_pos x hsx, he_pos y hsy, ← G.double_edge_inl, ← G.double.reachableSubgraph_edge t]
          exact (iso.map_edge_iff ⟨x, hsx⟩ ⟨y, hsy⟩ (Sum.inl a)).mpr
            ((G.double.reachableSubgraph_edge s _ _ _).mpr ((G.double_edge_inl x y a).mpr he))
        · have hnsy : ¬ G.double.Reachable s y := fun hsy ↦ hsx (rtrans hsy hyx)
          by_cases htx : G.double.Reachable t x
          · have hty : G.double.Reachable t y := rtrans htx hxy
            rw [he_neg_pos x hsx htx, he_neg_pos y hnsy hty, ← G.double_edge_inl,
              ← G.double.reachableSubgraph_edge s]
            exact (iso.symm.map_edge_iff ⟨x, htx⟩ ⟨y, hty⟩ (Sum.inl a)).mpr
              ((G.double.reachableSubgraph_edge t _ _ _).mpr ((G.double_edge_inl x y a).mpr he))
          · have hnty : ¬ G.double.Reachable t y := fun hty ↦ htx (rtrans hty hyx)
            rw [he_neg_neg x hsx htx, he_neg_neg y hnsy hnty]
            exact he
      refine (G.vertexIso_iff s t).mpr ⟨{
        toEquiv := ⟨e, e, hinv, hinv⟩
        map_edge_iff' := fun x y a ↦ ⟨fun he ↦ by
          have h' := hfwd (e x) (e y) a he
          rwa [hinv x, hinv y] at h', hfwd x y a⟩
      }, ?_⟩
      change e s = t
      have hs : G.double.Reachable s s := G.double.reachable_refl s
      have hex := he_pos s hs
      have hs_eq : (⟨s, hs⟩ : { x : V // G.double.Reachable s x }) = G.double.reachableRoot s :=
        Subtype.ext (G.double.reachableRoot_coe s).symm
      rw [hex, hs_eq, hroot, G.double.reachableRoot_coe]

/-- `G` is vertex-transitive iff `G.double` is forward vertex-transitive. -/
theorem isVertexTransitive_iff_double_isForwardVertexTransitive (G : LabeledGraph V A) :
    G.IsVertexTransitive ↔ G.double.IsForwardVertexTransitive := by
  simp only [isVertexTransitive_iff, isForwardVertexTransitive_iff,
    vertexIso_iff_double_accessibleIso]

/-- Reversing a chain reverses the word and swaps direct and inverse labels. -/
theorem chainWord_iff_mirrorInv (G : LabeledGraph V A) (s t : V) (u : FreeMonoid (A ⊕ A)) :
    G.ChainWord s u t ↔ G.ChainWord t (chainWordMirrorInv u) s := by
  rw [chainWord_iff, chainWord_iff]
  induction u using FreeMonoid.inductionOn' generalizing s t with
  | one => simp [eq_comm]
  | of_mul l u ih =>
    rw [chainWordMirrorInv_mul, chainWordMirrorInv_of, G.double.stepWord_of_mul,
      G.double.stepWord_mul_of]
    have hedge : ∀ x : V, G.double.Edge s l x ↔ G.double.Edge x (chainLabelInv l) s :=
      fun x ↦ by cases l <;> simp
    exact ⟨fun ⟨x, hsx, hxt⟩ ↦ ⟨x, (ih x t).mp hxt, (hedge x).mp hsx⟩,
      fun ⟨x, htx, hxs⟩ ↦ ⟨x, (hedge x).mpr hxs, (ih x t).mpr htx⟩⟩

/-- Any forward vertex-transitive graph is source-complete. -/
theorem isSourceComplete_of_isForwardVertexTransitive {G : LabeledGraph V A}
    (h : G.IsForwardVertexTransitive) : G.IsSourceComplete := by
  rw [isForwardVertexTransitive_iff] at h
  rw [isSourceComplete_iff]
  intro r
  rw [isSourceCompleteVertex_iff]
  intro a ha
  obtain ⟨p, q, hpq⟩ := (G.mem_labels_iff a).mp ha
  obtain ⟨iso, hroot⟩ := (G.accessibleIso_iff p r).mp (h p r)
  have hq : G.Reachable p q := rsingle ((G.unlabeledAdj_iff p q).mpr ⟨a, hpq⟩)
  have he := (iso.map_edge_iff (G.reachableRoot p) ⟨q, hq⟩ a).mpr
    ((G.reachableSubgraph_edge p (G.reachableRoot p) ⟨q, hq⟩ a).mpr
      (by simpa [G.reachableRoot_coe] using hpq))
  rw [hroot, reachableSubgraph_edge, G.reachableRoot_coe] at he
  exact ⟨(iso.toEquiv ⟨q, hq⟩).1, he⟩

/-- Any vertex-transitive graph is both source-complete and target-complete. -/
theorem isSourceAndTargetComplete_of_isVertexTransitive {G : LabeledGraph V A}
    (h : G.IsVertexTransitive) : G.IsSourceComplete ∧ G.IsTargetComplete :=
  (G.double_isSourceComplete_iff).mp (isSourceComplete_of_isForwardVertexTransitive
    ((G.isVertexTransitive_iff_double_isForwardVertexTransitive).mp h))

private theorem accessibleIso_of_reachableSubgraph_iso {G : LabeledGraph V A} {r t : V}
    (f : (G.reachableSubgraph r).Iso (G.reachableSubgraph t))
    (x : { z : V // G.Reachable r z }) :
    G.AccessibleIso x.1 (f.toEquiv x).1 := by
  let y := f.toEquiv x
  have hreach_fwd : ∀ (z : V) (hxz : G.Reachable x.1 z),
      G.Reachable y.1 (f.toEquiv ⟨z, rtrans x.2 hxz⟩).1 := fun z hxz ↦ by
    have hsub := (reachableSubgraph_reachable_iff G r x ⟨z, rtrans x.2 hxz⟩).mpr hxz
    exact (reachableSubgraph_reachable_iff G t y _).mp ((f.map_reachable_iff x _).mpr hsub)
  have hreach_bwd : ∀ (w : V) (hyw : G.Reachable y.1 w),
      G.Reachable x.1 (f.toEquiv.symm ⟨w, rtrans y.2 hyw⟩).1 := fun w hyw ↦ by
    have hsub := (reachableSubgraph_reachable_iff G t y ⟨w, rtrans y.2 hyw⟩).mpr hyw
    have hsub' : (G.reachableSubgraph r).Reachable x (f.toEquiv.symm ⟨w, rtrans y.2 hyw⟩) := by
      have := (f.symm.map_reachable_iff y ⟨w, rtrans y.2 hyw⟩).mpr hsub
      simpa [y] using this
    exact (reachableSubgraph_reachable_iff G r x _).mp hsub'
  refine (G.accessibleIso_iff x.1 y.1).mpr ⟨{
    toEquiv := ⟨fun z ↦ ⟨(f.toEquiv ⟨z.1, rtrans x.2 z.2⟩).1, hreach_fwd z.1 z.2⟩,
      fun w ↦ ⟨(f.toEquiv.symm ⟨w.1, rtrans y.2 w.2⟩).1, hreach_bwd w.1 w.2⟩,
      fun z ↦ Subtype.ext (by
        have hsub : (⟨(f.toEquiv ⟨z.1, rtrans x.2 z.2⟩).1,
            rtrans y.2 (hreach_fwd z.1 z.2)⟩ : { w : V // G.Reachable t w }) =
              f.toEquiv ⟨z.1, rtrans x.2 z.2⟩ := Subtype.ext rfl
        dsimp only
        rw [hsub]
        exact congrArg Subtype.val (f.toEquiv.symm_apply_apply ⟨z.1, rtrans x.2 z.2⟩)),
      fun w ↦ Subtype.ext (by
        have hsub : (⟨(f.toEquiv.symm ⟨w.1, rtrans y.2 w.2⟩).1,
            rtrans x.2 (hreach_bwd w.1 w.2)⟩ : { z : V // G.Reachable r z }) =
              f.toEquiv.symm ⟨w.1, rtrans y.2 w.2⟩ := Subtype.ext rfl
        dsimp only
        rw [hsub]
        exact congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨w.1, rtrans y.2 w.2⟩))⟩
    map_edge_iff' := fun z₁ z₂ a ↦ by
      rw [reachableSubgraph_edge, reachableSubgraph_edge]
      simpa only [Equiv.coe_fn_mk, reachableSubgraph_edge] using
        f.map_edge_iff ⟨z₁.1, rtrans x.2 z₁.2⟩ ⟨z₂.1, rtrans x.2 z₂.2⟩ a
  }, Subtype.ext ?_⟩
  simp [y]

/-- A graph `G` rooted at `r` is forward vertex-transitive iff `r` is accessible-isomorphic to
all its immediate successors. -/
theorem isForwardVertexTransitive_iff_adj_root {G : LabeledGraph V A} {r : V} (hr : G.IsRoot r) :
    G.IsForwardVertexTransitive ↔ ∀ s : V, G.UnlabeledAdj r s → G.AccessibleIso r s := by
  rw [isForwardVertexTransitive_iff]
  refine ⟨fun h s _ ↦ h r s, fun hadj ↦ ?_⟩
  have hfrom_root : ∀ s : V, G.Reachable r s → G.AccessibleIso r s := by
    intro s hrs
    rw [reachable_iff] at hrs
    induction hrs with
    | refl => exact accessibleIso_refl G r
    | tail hrt hts ih =>
      rename_i t s'
      obtain ⟨f, hfroot⟩ := (G.accessibleIso_iff r t).mp ih
      obtain ⟨a, hts_edge⟩ := (G.unlabeledAdj_iff t s').mp hts
      let s'_sub : { y : V // G.Reachable t y } := ⟨s', rsingle hts⟩
      let r'_sub : { x : V // G.Reachable r x } := f.toEquiv.symm s'_sub
      have hfr' : f.toEquiv r'_sub = s'_sub := f.toEquiv.apply_symm_apply s'_sub
      have hrr'_edge : G.Edge r a r'_sub.1 := by
        have he : (G.reachableSubgraph t).Edge (f.toEquiv (G.reachableRoot r)) a
            (f.toEquiv r'_sub) := by
          rw [hfroot, hfr', reachableSubgraph_edge, G.reachableRoot_coe]
          exact hts_edge
        have he' := (f.map_edge_iff (G.reachableRoot r) r'_sub a).mp he
        rw [reachableSubgraph_edge, G.reachableRoot_coe] at he'
        exact he'
      have hr'_s' : G.AccessibleIso r'_sub.1 s' := by
        have h := accessibleIso_of_reachableSubgraph_iso f r'_sub
        rwa [hfr'] at h
      exact accessibleIso_trans
        (hadj r'_sub.1 ((G.unlabeledAdj_iff r r'_sub.1).mpr ⟨a, hrr'_edge⟩)) hr'_s'
  rw [isRoot_iff] at hr
  intro s t
  exact accessibleIso_trans (accessibleIso_symm (hfrom_root s (hr s))) (hfrom_root t (hr t))

/-- A connected graph `G` with vertex `r` is vertex-transitive iff `r` is isomorphic to all its
adjacent vertices. -/
theorem isVertexTransitive_iff_symmAdj {G : LabeledGraph V A} (hconn : G.IsConnected) (r : V) :
    G.IsVertexTransitive ↔ ∀ s : V, G.SymmAdj r s → G.VertexIso r s := by
  have hr : G.double.IsRoot r := (G.double.isRoot_iff r).mpr fun s ↦
    ((G.double.isStronglyConnected_iff).mp ((G.double_isStronglyConnected_iff).mpr hconn)) r s
  rw [isVertexTransitive_iff_double_isForwardVertexTransitive,
    isForwardVertexTransitive_iff_adj_root hr]
  simp only [double_unlabeledAdj_iff, vertexIso_iff_double_accessibleIso]

end RootedIsomorphismsAndDouble

end LabeledGraph

end Papers.arxiv_1903_06521
