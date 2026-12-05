module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Caucal, "On Cayley graphs of basic
   algebraic structures", arXiv:1903.06521 (v1), https://arxiv.org/abs/1903.06521v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation

/-!
# Directed Labeled Graphs and Generalized Cayley Graphs

This module defines the foundational graph-theoretic and algebraic concepts from Sections 2–7 of
Didier Caucal, *On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`):

1. **Directed labeled graphs (`LabeledGraph V A`)**: `A`-indexed directed graph layers
   `layer : A → Digraph V`, edge relations `Edge : V → A → V → Prop`, non-isolated vertex sets
   `vertices` (`V_G`), edge label sets `labels` (`A_G`), standing graph assumptions `NoIsolated`,
   `Nonempty`, and `IsCaucalGraph`, vertex/label restrictions, graph converse `reverse` (`G⁻¹`),
   underlying unlabeled `Digraph`, and out-simplicity and in-simplicity.
2. **Accessibility, paths, cycles, and morphisms**: unlabeled reachability `Reachable` (`→*_G`),
   accessible subgraphs `reachableSubgraph` (`G_{↓r}`), roots, strong connectivity, `1`-roots,
   completeness, labeled word paths `StepWord` (`s →^u_G t` for `u : FreeMonoid A`), elementary
   paths and elementary cycles (`s ≠→^{u,v}_G`), graph morphisms `Hom`, isomorphisms `Iso`,
   vertex-transitivity, and forward vertex-transitivity.
3. **Chains, commutation, and propagation**: doubled/symmetrized graphs `double` (`\overline{G}`),
   determinism, co-determinism, source- and target-completeness, word commutation congruence
   `CommCongr` (`≅_A`), local commutativity, loop-propagation, path propagation, elementary
   propagation, chain-commutation, and chain-propagation.
4. **Generalized Cayley graphs**: `generalizedCayleyGraph` (`\mathcal{C}\llbracket M, Q \rrbracket`)
   and `cayleyGraph` (`\mathcal{C}(M, Q)`) for magmas, monoids, semigroups, semilattices, and
   groups on canonical Mathlib algebraic structures.

## Main declarations

- `LabeledGraph`, `LabeledGraph.vertices`, `LabeledGraph.labels`, `LabeledGraph.IsCaucalGraph`
- `LabeledGraph.IsOutSimpleVertex`, `LabeledGraph.IsInSimpleVertex`, `LabeledGraph.IsSimple`
- `LabeledGraph.reverse`, `LabeledGraph.restrictVertices`, `LabeledGraph.restrictLabels`
- `LabeledGraph.UnlabeledAdj`, `LabeledGraph.SymmAdj`, `LabeledGraph.Reachable`,
  `LabeledGraph.reachableSubgraph`, `LabeledGraph.IsRoot`, `LabeledGraph.IsConnected`
- `LabeledGraph.StepWord`, `LabeledGraph.HasStepWord`, `LabeledGraph.ConfluentWord`,
  `LabeledGraph.HasConfluentWord`, `LabeledGraph.ElementaryPath`, `LabeledGraph.ElementaryCycle`
- `LabeledGraph.Hom`, `LabeledGraph.Iso`, `LabeledGraph.VertexIso`,
  `LabeledGraph.IsVertexTransitive`, `LabeledGraph.AccessibleIso`,
  `LabeledGraph.IsForwardVertexTransitive`
- `LabeledGraph.double`, `LabeledGraph.ChainWord`, `LabeledGraph.HasChainConfluent`
- `LabeledGraph.IsDeterministic`, `LabeledGraph.IsCoDeterministic`,
  `LabeledGraph.IsSourceComplete`, `LabeledGraph.IsTargetComplete`, `LabeledGraph.CommCongr`,
  `LabeledGraph.IsCommutative`, `LabeledGraph.IsLocallyCommutativeVertex`,
  `LabeledGraph.IsLoopPropagatingVertex`, `LabeledGraph.IsPropagating`,
  `LabeledGraph.IsOnePropagating`, `LabeledGraph.IsElementaryPropagating`,
  `LabeledGraph.IsChainCommutative`, `LabeledGraph.IsChainPropagating`
- `generalizedCayleyGraph`, `cayleyGraph`, `IsSemilattice`, `IsCayleyGraphOfMonoid`,
  `IsCayleyGraphOfSemigroup`, `IsCayleyGraphOfSemilattice`, `IsCayleyGraphOfGroup`

## Source correspondence

- Section 2 (*Directed labeled graphs*, `cayleyter.tex`, lines 134–323): `LabeledGraph`,
  `vertices`, `labels`, `IsCaucalGraph`, `IsOutSimpleVertex`, `IsInSimpleVertex`, `IsSimple`,
  `reverse`, `restrictVertices`, `restrictLabels`, `UnlabeledAdj`, `SymmAdj`, `Reachable`,
  `reachableSubgraph`, `IsRoot`, `IsStronglyConnected`, `IsOneRoot`, `IsComplete`, `IsConnected`,
  `StepWord`, `ElementaryPath`, `ElementaryCycle`, `Hom`, `Iso`, `VertexIso`,
  `IsVertexTransitive`, `AccessibleIso`, `IsForwardVertexTransitive`, `double`.
- Section 3 (*Commutative and propagating graphs*, `cayleyter.tex`, lines 372–477, 584–608,
  711–803): `IsDeterministic`, `IsCoDeterministic`, `IsSourceCompleteVertex`, `IsSourceComplete`,
  `IsTargetCompleteVertex`, `IsTargetComplete`, `CommCongr`, `IsCommutativeVertex`,
  `IsCommutative`, `IsLocallyCommutativeVertex`, `IsLoopPropagatingVertex`, `IsPropagatingVertex`,
  `IsOnePropagatingVertex`, `IsPropagating`, `IsOnePropagating`, `IsElementaryPropagatingVertex`,
  `IsElementaryPropagating`, `IsChainCommutativeVertex`, `IsChainCommutative`,
  `IsLocallyChainCommutativeVertex`, `IsChainPropagatingVertex`, `IsChainPropagating`,
  `elemCycleLang`.
- Sections 4–7 (`cayleyter.tex`, lines 842–908, 1341–1345, 1411–1420, 1647–1650, 1824–1825,
  1890–1891, 1930–1935): `generalizedCayleyGraph`, `cayleyGraph`, `IsLeftIdentity`, `IsIdentity`,
  `IsLeftInvertible`, `IsRightInvertible`, `IsSemilattice`, `IsCayleyGraphOfMonoid`,
  `IsCayleyGraphOfSemigroup`, `IsCayleyGraphOfSemilattice`, `IsCayleyGraphOfGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1903_06521

universe u v w u' v'

/-- A directed `A`-labeled graph on vertex type `V`, represented as an `A`-indexed family of
Mathlib `Digraph V` adjacency structures. -/
structure LabeledGraph (V : Type u) (A : Type v) where
  /-- The underlying `a`-labeled digraph on `V` for each label `a : A`. -/
  layer : A → Digraph V

namespace LabeledGraph

section BasicDefs

variable {V : Type u} {A : Type v} (G : LabeledGraph V A)

/-- Labeled directed edge `s \xrightarrow{a}_G t`. -/
@[expose]
def Edge (s : V) (a : A) (t : V) : Prop :=
  (G.layer a).Adj s t

/-- Extensionality for `LabeledGraph` by edge equivalence `G.Edge s a t ↔ H.Edge s a t`. -/
@[ext]
theorem ext {G H : LabeledGraph V A} (h : ∀ s a t, G.Edge s a t ↔ H.Edge s a t) :
    G = H := by
  cases G; cases H
  congr 1
  funext a
  exact Digraph.ext (funext fun s ↦ funext fun t ↦ propext (h s a t))

/-- The set `V_G` of non-isolated vertices of `G`, i.e., vertices incident to at least one
incoming or outgoing edge. -/
def vertices : Set V :=
  { s | ∃ a t, G.Edge s a t ∨ G.Edge t a s }

/-- Definitional characterization of membership in `G.vertices`. -/
@[simp]
theorem mem_vertices_iff (s : V) :
    s ∈ G.vertices ↔ ∃ a t, G.Edge s a t ∨ G.Edge t a s := Iff.rfl

/-- The set `A_G` of edge labels appearing in `G`. -/
def labels : Set A :=
  { a | ∃ s t, G.Edge s a t }

/-- Definitional characterization of membership in `G.labels`. -/
@[simp]
theorem mem_labels_iff (a : A) :
    a ∈ G.labels ↔ ∃ s t, G.Edge s a t := Iff.rfl

/-- `G` has no isolated vertices (`V = V_G`). -/
def NoIsolated : Prop :=
  ∀ s : V, s ∈ G.vertices

/-- `G` is non-empty (has at least one labeled edge). -/
def Nonempty : Prop :=
  ∃ s a t, G.Edge s a t

/-- Standing assumption of Caucal's paper: `G` has no isolated vertices and is non-empty. -/
def IsCaucalGraph : Prop :=
  G.NoIsolated ∧ G.Nonempty

/-- A vertex `s` is *out-simple* if no two edges out of `s` share the same target. -/
def IsOutSimpleVertex (s : V) : Prop :=
  ∀ ⦃a b : A⦄ ⦃t : V⦄, G.Edge s a t → G.Edge s b t → a = b

/-- A graph is *simple* if all its vertices are out-simple. -/
def IsSimple : Prop :=
  ∀ s : V, G.IsOutSimpleVertex s

/-- A vertex `s` is *in-simple* if no two edges into `s` share the same source. -/
def IsInSimpleVertex (s : V) : Prop :=
  ∀ ⦃a b : A⦄ ⦃t : V⦄, G.Edge t a s → G.Edge t b s → a = b

/-- The converse (inverse) labeled graph `G⁻¹ = { (t, a, s) | (s, a, t) ∈ G }`. -/
def reverse : LabeledGraph V A where
  layer a := { Adj t s := G.Edge s a t }

/-- Edge characterization for `G.reverse`. -/
@[simp]
theorem reverse_edge (t : V) (a : A) (s : V) :
    G.reverse.Edge t a s ↔ G.Edge s a t := Iff.rfl

/-- Double converse returns the original graph. -/
@[simp]
theorem reverse_reverse : G.reverse.reverse = G := by
  ext
  rfl

/-- `s` is in-simple in `G` iff `s` is out-simple in `G.reverse`. -/
@[simp]
theorem isInSimpleVertex_iff_reverse (s : V) :
    G.IsInSimpleVertex s ↔ G.reverse.IsOutSimpleVertex s := Iff.rfl

/-- Vertex-restriction `G_{|P}` of `G` to a subset `P : Set V`. -/
def restrictVertices (P : Set V) : LabeledGraph V A where
  layer a := { Adj s t := G.Edge s a t ∧ s ∈ P ∧ t ∈ P }

/-- Edge characterization for `G.restrictVertices P`. -/
@[simp]
theorem restrictVertices_edge (P : Set V) (s : V) (a : A) (t : V) :
    (G.restrictVertices P).Edge s a t ↔ G.Edge s a t ∧ s ∈ P ∧ t ∈ P := Iff.rfl

/-- Label-restriction `G^{|B}` of `G` to a subset `B : Set A`. -/
def restrictLabels (B : Set A) : LabeledGraph V A where
  layer a := { Adj s t := G.Edge s a t ∧ a ∈ B }

/-- Edge characterization for `G.restrictLabels B`. -/
@[simp]
theorem restrictLabels_edge (B : Set A) (s : V) (a : A) (t : V) :
    (G.restrictLabels B).Edge s a t ↔ G.Edge s a t ∧ a ∈ B := Iff.rfl

/-- Restricting labels to `G.labels` leaves `G` unchanged. -/
@[simp]
theorem restrictLabels_labels : G.restrictLabels G.labels = G := by
  ext s a t
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨s, t, h⟩⟩⟩

/-- Unlabeled directed edge relation `s →_G t`. -/
def UnlabeledAdj (s t : V) : Prop :=
  ∃ a : A, G.Edge s a t

/-- Characterization of `UnlabeledAdj`. -/
@[simp]
theorem unlabeledAdj_iff (s t : V) :
    G.UnlabeledAdj s t ↔ ∃ a : A, G.Edge s a t := Iff.rfl

/-- Underlying unlabeled `Digraph V` obtained by forgetting edge labels. -/
def toDigraph : Digraph V where
  Adj s t := G.UnlabeledAdj s t

/-- Symmetric unlabeled adjacency relation `s ↔_G t` (`s →_G t ∨ t →_G s`). -/
def SymmAdj (s t : V) : Prop :=
  G.UnlabeledAdj s t ∨ G.UnlabeledAdj t s

/-- Characterization of `SymmAdj`. -/
@[simp]
theorem symmAdj_iff (s t : V) :
    G.SymmAdj s t ↔ G.UnlabeledAdj s t ∨ G.UnlabeledAdj t s := Iff.rfl

/-- Set of successors `→_G(s) = { t | s →_G t }` of `s`. -/
def successors (s : V) : Set V :=
  { t | G.UnlabeledAdj s t }

/-- Membership in `G.successors s`. -/
@[simp]
theorem mem_successors_iff (s t : V) :
    t ∈ G.successors s ↔ G.UnlabeledAdj s t := Iff.rfl

/-- Absence of any directed edge `s ↛_G t`. -/
def NoEdge (s t : V) : Prop :=
  ¬ G.UnlabeledAdj s t

/-- Accessibility relation `s →*_G t` (reflexive-transitive closure of `UnlabeledAdj`). -/
def Reachable (s t : V) : Prop :=
  Relation.ReflTransGen G.UnlabeledAdj s t

/-- `n`-step accessibility `s →^n_G t`. -/
inductive ReachableN (G : LabeledGraph V A) : ℕ → V → V → Prop
  | zero (s : V) : ReachableN G 0 s s
  | succ {n : ℕ} {s t u : V} (h1 : G.ReachableN n s t) (h2 : G.UnlabeledAdj t u) :
      ReachableN G (n + 1) s u

/-- Equivalence between `Reachable` and `∃ n, ReachableN n`. -/
theorem reachable_iff_exists_reachableN (s t : V) :
    G.Reachable s t ↔ ∃ n : ℕ, G.ReachableN n s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, ReachableN.zero s⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, ReachableN.succ hn hbc⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero s => exact Relation.ReflTransGen.refl
    | succ _ h2 ih => exact ih.tail h2

/-- `G` is accessible from a vertex subset `P : Set V`. -/
def IsAccessibleFrom (P : Set V) : Prop :=
  ∀ s : V, ∃ r ∈ P, G.Reachable r s

/-- The induced subgraph `G_{↓r}` on vertices reachable from `r`. -/
def reachableSubgraph (r : V) : LabeledGraph { x : V // G.Reachable r x } A where
  layer a := { Adj x y := G.Edge x.1 a y.1 }

/-- Edge characterization for `G.reachableSubgraph r`. -/
@[simp]
theorem reachableSubgraph_edge (r : V) (x y : { x : V // G.Reachable r x }) (a : A) :
    (G.reachableSubgraph r).Edge x a y ↔ G.Edge x.1 a y.1 := Iff.rfl

/-- The base vertex `r` as a vertex of `G.reachableSubgraph r`. -/
def reachableRoot (r : V) : { x : V // G.Reachable r x } :=
  ⟨r, Relation.ReflTransGen.refl⟩

/-- `r` is a *root* of `G` if every vertex of `G` is reachable from `r`. -/
def IsRoot (r : V) : Prop :=
  ∀ s : V, G.Reachable r s

/-- `r` is a *co-root* of `G` if `r` is a root of `G⁻¹`. -/
def IsCoRoot (r : V) : Prop :=
  G.reverse.IsRoot r

/-- `G` is *strongly connected* if every vertex is a root. -/
def IsStronglyConnected : Prop :=
  ∀ s t : V, G.Reachable s t

/-- `r` is a *`1`-root* of `G` if `r →_G s` for every vertex `s` of `G`. -/
def IsOneRoot (r : V) : Prop :=
  ∀ s : V, G.UnlabeledAdj r s

/-- `G` is *complete* if all its vertices are `1`-roots. -/
def IsComplete : Prop :=
  ∀ s t : V, G.UnlabeledAdj s t

/-- `r` is a *`1`-coroot* of `G` if `r` is a `1`-root of `G⁻¹`. -/
def IsOneCoroot (r : V) : Prop :=
  G.reverse.IsOneRoot r

/-- `G` is *connected* if the undirected adjacency relation `SymmAdj` connects all vertices. -/
def IsConnected : Prop :=
  ∀ s t : V, Relation.ReflTransGen G.SymmAdj s t

end BasicDefs

section WordsAndPaths

variable {V : Type u} {A : Type v} (G : LabeledGraph V A)

/-- Auxiliary recursion defining a directed path in `G` labeled by a list of letters. -/
def StepWordList (G : LabeledGraph V A) : V → List A → V → Prop
  | s, [], t => s = t
  | s, a :: w, t => ∃ x : V, G.Edge s a x ∧ StepWordList G x w t

/-- Existence of a directed path `s →^u_G t` labeled by a word `u : FreeMonoid A`. -/
def StepWord (s : V) (u : FreeMonoid A) (t : V) : Prop :=
  StepWordList G s (FreeMonoid.toList u) t

/-- Empty-word path characterization `s →^1_G t ↔ s = t`. -/
@[simp]
theorem stepWord_one (s t : V) :
    G.StepWord s 1 t ↔ s = t := by
  simp [StepWord, StepWordList]

/-- Single-letter path characterization `s →^{of a}_G t ↔ G.Edge s a t`. -/
@[simp]
theorem stepWord_of (s : V) (a : A) (t : V) :
    G.StepWord s (FreeMonoid.of a) t ↔ G.Edge s a t := by
  simp [StepWord, StepWordList]

/-- Concatenation law for `StepWordList`. -/
theorem stepWordList_append (s t : V) (w₁ w₂ : List A) :
    G.StepWordList s (w₁ ++ w₂) t ↔ ∃ x : V, G.StepWordList s w₁ x ∧ G.StepWordList x w₂ t := by
  induction w₁ generalizing s with
  | nil =>
    simp only [List.nil_append, StepWordList]
    exact ⟨fun h ↦ ⟨s, rfl, h⟩, fun ⟨x, hx, hxt⟩ ↦ hx ▸ hxt⟩
  | cons a w₁ ih =>
    simp only [List.cons_append, StepWordList]
    constructor
    · rintro ⟨y, hsy, hy⟩
      obtain ⟨x, hyx, hxt⟩ := (ih y).mp hy
      exact ⟨x, ⟨y, hsy, hyx⟩, hxt⟩
    · rintro ⟨x, ⟨y, hsy, hyx⟩, hxt⟩
      exact ⟨y, hsy, (ih y).mpr ⟨x, hyx, hxt⟩⟩

/-- Concatenation law `s →^{u * v}_G t ↔ ∃ x, s →^u_G x ∧ x →^v_G t`. -/
@[simp]
theorem stepWord_mul (s t : V) (u v : FreeMonoid A) :
    G.StepWord s (u * v) t ↔ ∃ x : V, G.StepWord s u x ∧ G.StepWord x v t := by
  simp only [StepWord, FreeMonoid.toList_mul]
  exact G.stepWordList_append s t (FreeMonoid.toList u) (FreeMonoid.toList v)

/-- `s →^{of a * u}_G t ↔ ∃ x, G.Edge s a x ∧ x →^u_G t`. -/
theorem stepWord_of_mul (s t : V) (a : A) (u : FreeMonoid A) :
    G.StepWord s (FreeMonoid.of a * u) t ↔ ∃ x : V, G.Edge s a x ∧ G.StepWord x u t := by
  simp [StepWord, StepWordList]

/-- `s →^{u * of a}_G t ↔ ∃ x, s →^u_G x ∧ G.Edge x a t`. -/
theorem stepWord_mul_of (s t : V) (u : FreeMonoid A) (a : A) :
    G.StepWord s (u * FreeMonoid.of a) t ↔ ∃ x : V, G.StepWord s u x ∧ G.Edge x a t := by
  simp

/-- Word mirror `\widetilde{u}` reversing the order of letters in a word `u : FreeMonoid A`. -/
def wordMirror (u : FreeMonoid A) : FreeMonoid A :=
  FreeMonoid.ofList (FreeMonoid.toList u).reverse

@[simp]
theorem wordMirror_one : wordMirror (1 : FreeMonoid A) = 1 := by
  simp [wordMirror]

@[simp]
theorem wordMirror_of (a : A) : wordMirror (FreeMonoid.of a) = FreeMonoid.of a := by
  simp [wordMirror]

@[simp]
theorem wordMirror_mul (u v : FreeMonoid A) :
    wordMirror (u * v) = wordMirror v * wordMirror u := by
  simp [wordMirror, FreeMonoid.ofList_append]

/-- Path reversal `G.reverse.StepWord t (wordMirror u) s ↔ G.StepWord s u t`. -/
@[simp]
theorem reverse_stepWord (s t : V) (u : FreeMonoid A) :
    G.reverse.StepWord t (wordMirror u) s ↔ G.StepWord s u t := by
  induction u using FreeMonoid.inductionOn' generalizing s t with
  | one => simp [eq_comm]
  | of_mul a u ih =>
    rw [wordMirror_mul, wordMirror_of, G.reverse.stepWord_mul_of, G.stepWord_of_mul]
    constructor
    · rintro ⟨x, htx, hxs⟩
      exact ⟨x, hxs, (ih x t).mp htx⟩
    · rintro ⟨x, hsx, hxt⟩
      exact ⟨x, (ih x t).mpr hxt, hsx⟩

/-- If `s →^u_G t`, then `t` is reachable from `s`. -/
theorem reachable_of_stepWord {s t : V} {u : FreeMonoid A} (h : G.StepWord s u t) :
    G.Reachable s t := by
  induction u using FreeMonoid.inductionOn' generalizing s with
  | one =>
    rw [stepWord_one] at h
    subst h
    exact Relation.ReflTransGen.refl
  | of_mul a u ih =>
    rw [stepWord_of_mul] at h
    obtain ⟨x, hsx, hxt⟩ := h
    exact Relation.ReflTransGen.head ⟨a, hsx⟩ (ih hxt)

/-- If `t` is reachable from `s`, there exists a word `u : FreeMonoid A` with `s →^u_G t`. -/
theorem exists_stepWord_of_reachable {s t : V} (h : G.Reachable s t) :
    ∃ u : FreeMonoid A, G.StepWord s u t := by
  induction h with
  | refl => exact ⟨1, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨a, ha⟩ := hbc
    exact ⟨u * FreeMonoid.of a, (G.stepWord_mul_of _ _ _ _).mpr ⟨_, hu, ha⟩⟩

/-- `s` has an outgoing path `s →^u_G` labeled by `u`. -/
def HasStepWord (s : V) (u : FreeMonoid A) : Prop :=
  ∃ t : V, G.StepWord s u t

/-- Two paths from `s` to `t` labeled by `u` and `v`: `s →^{u,v}_G t`. -/
def ConfluentWord (s : V) (u v : FreeMonoid A) (t : V) : Prop :=
  G.StepWord s u t ∧ G.StepWord s v t

/-- Confluence from `s`: `s →^{u,v}_G` (`∃ t, s →^u_G t ∧ s →^v_G t`). -/
def HasConfluentWord (s : V) (u v : FreeMonoid A) : Prop :=
  ∃ t : V, G.ConfluentWord s u v t

/-- Explicit walk witness `(s_0, a_1, s_1, ..., a_n, s_n)` from `s` to `t` labeled by `w : List A`,
recording the intermediate vertices `vs : List V` (`s_1, ..., s_n`). -/
inductive LabeledWalk (G : LabeledGraph V A) : V → List A → List V → V → Prop
  | nil (s : V) : LabeledWalk G s [] [] s
  | cons {s x t : V} {a : A} {w : List A} {vs : List V}
      (he : G.Edge s a x) (hw : LabeledWalk G x w vs t) :
      LabeledWalk G s (a :: w) (x :: vs) t

/-- A `LabeledWalk` from `s` to `t` labeled by `w` implies `StepWordList G s w t`. -/
theorem stepWordList_of_labeledWalk {s t : V} {w : List A} {vs : List V}
    (h : G.LabeledWalk s w vs t) : G.StepWordList s w t := by
  induction h with
  | nil _ => rfl
  | cons he _ ih => exact ⟨_, he, ih⟩

/-- Every `StepWordList` admits a `LabeledWalk` witness. -/
theorem exists_labeledWalk_of_stepWordList {s t : V} {w : List A}
    (h : G.StepWordList s w t) : ∃ vs : List V, G.LabeledWalk s w vs t := by
  induction w generalizing s with
  | nil =>
    rw [StepWordList] at h
    subst h
    exact ⟨[], LabeledWalk.nil s⟩
  | cons a w ih =>
    obtain ⟨x, he, hw⟩ := h
    obtain ⟨vs, hwalk⟩ := ih hw
    exact ⟨x :: vs, LabeledWalk.cons he hwalk⟩

/-- Elementary path `s ≠→^u_G t`: a walk from `s` to `t` labeled by `u` visiting pairwise
distinct vertices `s :: vs`. -/
def ElementaryPath (s : V) (u : FreeMonoid A) (t : V) : Prop :=
  ∃ vs : List V, G.LabeledWalk s (FreeMonoid.toList u) vs t ∧ (s :: vs).Nodup

/-- Elementary cycle `s ≠→^{u,v}_G`: `u * v ≠ 1` and there exist walks
`s →^u_G m` (visiting `vs₁` ending at `m`) and `s →^v_G m` (visiting `vs₂ ++ [m]` if `v ≠ 1`,
or `m = s` if `v = 1`) whose vertices `s :: vs₁ ++ vs₂.dropLast` are pairwise distinct. -/
def ElementaryCycle (s : V) (u v : FreeMonoid A) : Prop :=
  u * v ≠ 1 ∧ ∃ (m : V) (vs₁ vs₂ : List V),
    G.LabeledWalk s (FreeMonoid.toList u) vs₁ m ∧
    G.LabeledWalk s (FreeMonoid.toList v) vs₂ m ∧
    (s :: (vs₁ ++ vs₂.dropLast)).Nodup

end WordsAndPaths

section MorphismsAndChains

variable {V : Type u} {A : Type v} {W : Type u'} {B : Type v'}

/-- A graph morphism `G →_h H` between `A`-labeled graphs preserves `A`-labeled edges. -/
structure Hom (G : LabeledGraph V A) (H : LabeledGraph W A) where
  /-- Underlying vertex map. -/
  toFun : V → W
  /-- Preservation of labeled edges. -/
  map_edge' : ∀ ⦃s t : V⦄ ⦃a : A⦄, G.Edge s a t → H.Edge (toFun s) a (toFun t)

instance (G : LabeledGraph V A) (H : LabeledGraph W A) : CoeFun (G.Hom H) (fun _ ↦ V → W) where
  coe h := h.toFun

/-- A graph isomorphism `G ≡_h H` between `A`-labeled graphs. -/
structure Iso (G : LabeledGraph V A) (H : LabeledGraph W A) where
  /-- Forward vertex bijection. -/
  toEquiv : V ≃ W
  /-- Preservation and reflection of labeled edges. -/
  map_edge_iff' : ∀ (s t : V) (a : A), H.Edge (toEquiv s) a (toEquiv t) ↔ G.Edge s a t

/-- Identity isomorphism `G ≡ G`. -/
def Iso.refl (G : LabeledGraph V A) : G.Iso G where
  toEquiv := Equiv.refl V
  map_edge_iff' _ _ _ := Iff.rfl

/-- Inverse of a graph isomorphism. -/
def Iso.symm {G : LabeledGraph V A} {H : LabeledGraph W A} (h : G.Iso H) : H.Iso G where
  toEquiv := h.toEquiv.symm
  map_edge_iff' s t a := by
    have := h.map_edge_iff' (h.toEquiv.symm s) (h.toEquiv.symm t) a
    simpa using this.symm

/-- Composition of graph isomorphisms. -/
def Iso.trans {Z : Type w} {G : LabeledGraph V A} {H : LabeledGraph W A} {K : LabeledGraph Z A}
    (h₁ : G.Iso H) (h₂ : H.Iso K) : G.Iso K where
  toEquiv := h₁.toEquiv.trans h₂.toEquiv
  map_edge_iff' s t a := (h₂.map_edge_iff' _ _ a).trans (h₁.map_edge_iff' s t a)

/-- Two vertices `s, t` of `G` are *isomorphic* (`s ≃_G t`) if an automorphism maps `s` to `t`. -/
def VertexIso (G : LabeledGraph V A) (s t : V) : Prop :=
  ∃ h : G.Iso G, h.toEquiv s = t

/-- `G` is *vertex-transitive* if `s ≃_G t` for all vertices `s, t`. -/
def IsVertexTransitive (G : LabeledGraph V A) : Prop :=
  ∀ s t : V, G.VertexIso s t

/-- Two vertices `s, t` of `G` are *accessible-isomorphic* (`s ↓_G t`) if an isomorphism
`G_{↓s} ≡ G_{↓t}` maps `s` to `t`. -/
def AccessibleIso (G : LabeledGraph V A) (s t : V) : Prop :=
  ∃ h : (G.reachableSubgraph s).Iso (G.reachableSubgraph t),
    h.toEquiv (G.reachableRoot s) = G.reachableRoot t

/-- `G` is *forward vertex-transitive* if `s ↓_G t` for all vertices `s, t`. -/
def IsForwardVertexTransitive (G : LabeledGraph V A) : Prop :=
  ∀ s t : V, G.AccessibleIso s t

/-- The doubled (chain) graph `\overline{G} = G ∪ { t \xrightarrow{\overline{a}} s | s →^a_G t }`
with labels `A ⊕ A` (`Sum.inl a` for direct edges, `Sum.inr a` for inverse edges). -/
def double (G : LabeledGraph V A) : LabeledGraph V (A ⊕ A) where
  layer l := match l with
    | Sum.inl a => { Adj s t := G.Edge s a t }
    | Sum.inr a => { Adj s t := G.Edge t a s }

/-- Edge characterization for `G.double` on direct labels `Sum.inl a`. -/
@[simp]
theorem double_edge_inl (G : LabeledGraph V A) (s t : V) (a : A) :
    G.double.Edge s (Sum.inl a) t ↔ G.Edge s a t := Iff.rfl

/-- Edge characterization for `G.double` on inverse labels `Sum.inr a`. -/
@[simp]
theorem double_edge_inr (G : LabeledGraph V A) (s t : V) (a : A) :
    G.double.Edge s (Sum.inr a) t ↔ G.Edge t a s := Iff.rfl

/-- Label involution `\overline{l}` swapping direct labels `Sum.inl a` and inverse labels
`Sum.inr a`. -/
def chainLabelInv (l : A ⊕ A) : A ⊕ A :=
  Sum.swap l

/-- Word involution `\overline{u}` on `FreeMonoid (A ⊕ A)`. -/
def chainWordInv : FreeMonoid (A ⊕ A) →* FreeMonoid (A ⊕ A) :=
  FreeMonoid.map Sum.swap

/-- Mirror-involution `\widetilde{\overline{u}}` reversing a chain word and swapping edge
directions. -/
def chainWordMirrorInv (u : FreeMonoid (A ⊕ A)) : FreeMonoid (A ⊕ A) :=
  wordMirror (chainWordInv u)

/-- A chain `s →^u_G t` in `G` labeled by `u : FreeMonoid (A ⊕ A)` is a path in `G.double`. -/
def ChainWord (G : LabeledGraph V A) (s : V) (u : FreeMonoid (A ⊕ A)) (t : V) : Prop :=
  G.double.StepWord s u t

/-- Chain confluence `s →^{u,v}_G` in `G.double`. -/
def HasChainConfluent (G : LabeledGraph V A) (s : V) (u v : FreeMonoid (A ⊕ A)) : Prop :=
  G.double.HasConfluentWord s u v

end MorphismsAndChains

section SectionThreeProperties

variable {V : Type u} {A : Type v} (G : LabeledGraph V A)

/-- `G` is *deterministic* if no vertex has two outgoing edges with the same label. -/
def IsDeterministic : Prop :=
  ∀ ⦃r s t : V⦄ ⦃a : A⦄, G.Edge r a s → G.Edge r a t → s = t

/-- `G` is *co-deterministic* if `G⁻¹` is deterministic. -/
def IsCoDeterministic : Prop :=
  G.reverse.IsDeterministic

/-- Vertex `r` is *source-complete* if for every `a ∈ A_G` there exists `s` with `r →^a_G s`. -/
def IsSourceCompleteVertex (r : V) : Prop :=
  ∀ a ∈ G.labels, ∃ s : V, G.Edge r a s

/-- `G` is *source-complete* if every vertex of `G` is source-complete. -/
def IsSourceComplete : Prop :=
  ∀ r : V, G.IsSourceCompleteVertex r

/-- Vertex `r` is *target-complete* if `r` is source-complete in `G⁻¹`. -/
def IsTargetCompleteVertex (r : V) : Prop :=
  G.reverse.IsSourceCompleteVertex r

/-- `G` is *target-complete* if every vertex of `G` is target-complete. -/
def IsTargetComplete : Prop :=
  ∀ r : V, G.IsTargetCompleteVertex r

/-- Single adjacent-letter transposition `x a b y ≈_A x b a y` in `FreeMonoid A`. -/
def CommStep (u v : FreeMonoid A) : Prop :=
  ∃ (x y : FreeMonoid A) (a b : A),
    u = x * FreeMonoid.of a * FreeMonoid.of b * y ∧
    v = x * FreeMonoid.of b * FreeMonoid.of a * y

/-- Commutation congruence `u ≅_A v` on `FreeMonoid A` generated by `CommStep`. -/
def CommCongr (u v : FreeMonoid A) : Prop :=
  Relation.EqvGen CommStep u v

/-- Vertex `r` is *commutative* if `r →^u_G s` and `u ≅_A v` imply `r →^v_G s`. -/
def IsCommutativeVertex (r : V) : Prop :=
  ∀ ⦃s : V⦄ ⦃u v : FreeMonoid A⦄, G.StepWord r u s → CommCongr u v → G.StepWord r v s

/-- `G` is *commutative* if all its vertices are commutative. -/
def IsCommutative : Prop :=
  ∀ r : V, G.IsCommutativeVertex r

/-- Vertex `r` is *locally commutative* if `r →^{ab}_G s` implies `r →^{ba}_G s` for all
`a, b ∈ A_G`. -/
def IsLocallyCommutativeVertex (r : V) : Prop :=
  ∀ ⦃s : V⦄ ⦃a b : A⦄, a ∈ G.labels → b ∈ G.labels →
    G.StepWord r (FreeMonoid.of a * FreeMonoid.of b) s →
    G.StepWord r (FreeMonoid.of b * FreeMonoid.of a) s

/-- Vertex `r` is *loop-propagating* if every loop `r →^a_G r` propagates to `s →^a_G s` for all
vertices `s`. -/
def IsLoopPropagatingVertex (r : V) : Prop :=
  ∀ ⦃a : A⦄, G.Edge r a r → ∀ s : V, G.Edge s a s

/-- Vertex `r` is *propagating* if `r →^{u,v}_G` implies `s →^{u,v}_G` for all `s` and
`u, v ∈ FreeMonoid A`. -/
def IsPropagatingVertex (r : V) : Prop :=
  ∀ ⦃u v : FreeMonoid A⦄, G.HasConfluentWord r u v → ∀ s : V, G.HasConfluentWord s u v

/-- Vertex `r` is *`1`-propagating* if `r →^{a,b}_G` implies `s →^{a,b}_G` for all `s` and
`a, b ∈ A_G`. -/
def IsOnePropagatingVertex (r : V) : Prop :=
  ∀ ⦃a b : A⦄, a ∈ G.labels → b ∈ G.labels →
    G.HasConfluentWord r (FreeMonoid.of a) (FreeMonoid.of b) →
    ∀ s : V, G.HasConfluentWord s (FreeMonoid.of a) (FreeMonoid.of b)

/-- `G` is *propagating* if every vertex of `G` is propagating. -/
def IsPropagating : Prop :=
  ∀ r : V, G.IsPropagatingVertex r

/-- `G` is *`1`-propagating* if every vertex of `G` is `1`-propagating. -/
def IsOnePropagating : Prop :=
  ∀ r : V, G.IsOnePropagatingVertex r

/-- Vertex `r` is *elementary-propagating* if `r ≠→^{u,v}_G` implies `s ≠→^{u,v}_G` for all `s`. -/
def IsElementaryPropagatingVertex (r : V) : Prop :=
  ∀ ⦃u v : FreeMonoid A⦄, G.ElementaryCycle r u v → ∀ s : V, G.ElementaryCycle s u v

/-- `G` is *elementary-propagating* if every vertex of `G` is elementary-propagating. -/
def IsElementaryPropagating : Prop :=
  ∀ r : V, G.IsElementaryPropagatingVertex r

/-- Vertex `r` is *chain-commutative* if `r` is commutative in `G.double`. -/
def IsChainCommutativeVertex (r : V) : Prop :=
  G.double.IsCommutativeVertex r

/-- `G` is *chain-commutative* if `G.double` is commutative. -/
def IsChainCommutative : Prop :=
  G.double.IsCommutative

/-- Vertex `r` is *locally chain-commutative* if `r` is locally commutative in `G.double`. -/
def IsLocallyChainCommutativeVertex (r : V) : Prop :=
  G.double.IsLocallyCommutativeVertex r

/-- Vertex `r` is *chain-propagating* if `r` is propagating in `G.double`. -/
def IsChainPropagatingVertex (r : V) : Prop :=
  G.double.IsPropagatingVertex r

/-- `G` is *chain-propagating* if `G.double` is propagating. -/
def IsChainPropagating : Prop :=
  G.double.IsPropagating

/-- Language `C_G(s) = { u ∈ (A_G ∪ \overline{A_G})* | s ≠→^{ε,u}_{\overline{G}} }` of non-empty
words labeling elementary cycles from `s`. -/
def elemCycleLang (s : V) : Set (FreeMonoid (A ⊕ A)) :=
  { u | G.double.ElementaryCycle s 1 u }

end SectionThreeProperties

section CayleyDefinitions

/-- Generalized Cayley graph `\mathcal{C}\llbracket M, Q \rrbracket` of a magma `(M, *)` with
respect to a subset `Q : Set M` and an injective labeling `emb : Q ↪ A`, whose edges are
`p →^{\mathrm{emb}(q)} p * q` for `p : M` and `q ∈ Q`. -/
def generalizedCayleyGraph (M : Type u) [Mul M] (Q : Set M) {A : Type v} (emb : Q ↪ A) :
    LabeledGraph M A where
  layer a := { Adj p t := ∃ q : Q, emb q = a ∧ p * q.1 = t }

/-- Edge characterization for `generalizedCayleyGraph`. -/
@[simp]
theorem generalizedCayleyGraph_edge (M : Type u) [Mul M] (Q : Set M) {A : Type v} (emb : Q ↪ A)
    (p : M) (a : A) (t : M) :
    (generalizedCayleyGraph M Q emb).Edge p a t ↔ ∃ q : Q, emb q = a ∧ p * q.1 = t := Iff.rfl

/-- Unencoded generalized Cayley graph `\mathcal{C}(M, Q)` where labels are elements of `Q`
embedded via `Subtype.val`. -/
def cayleyGraph (M : Type u) [Mul M] (Q : Set M) : LabeledGraph M M :=
  generalizedCayleyGraph M Q ⟨Subtype.val, Subtype.val_injective⟩

/-- Full Cayley graph `\mathcal{C}(M) = \mathcal{C}(M, Set.univ)`. -/
def fullCayleyGraph (M : Type u) [Mul M] : LabeledGraph M M :=
  cayleyGraph M Set.univ

/-- Edge characterization for `fullCayleyGraph`. -/
@[simp]
theorem fullCayleyGraph_edge (M : Type u) [Mul M] (p q t : M) :
    (fullCayleyGraph M).Edge p q t ↔ p * q = t := by
  simp [fullCayleyGraph, cayleyGraph]

/-- `e : M` is a left identity of a magma `(M, *)`. -/
def IsLeftIdentity {M : Type u} [Mul M] (e : M) : Prop :=
  ∀ p : M, e * p = p

/-- `e : M` is a two-sided identity of a magma `(M, *)`. -/
def IsIdentity {M : Type u} [Mul M] (e : M) : Prop :=
  (∀ p : M, e * p = p) ∧ (∀ p : M, p * e = p)

/-- Magma `(M, *)` is left-invertible with respect to `e : M`. -/
def IsLeftInvertible {M : Type u} [Mul M] (e : M) : Prop :=
  ∀ p : M, ∃ q : M, q * p = e

/-- Magma `(M, *)` is right-invertible with respect to `e : M`. -/
def IsRightInvertible {M : Type u} [Mul M] (e : M) : Prop :=
  ∀ p : M, ∃ q : M, p * q = e

/-- An algebraic semilattice: a commutative semigroup whose elements are all idempotent. -/
def IsSemilattice (M : Type u) [CommSemigroup M] : Prop :=
  ∀ p : M, p * p = p

/-- `G : LabeledGraph V A` is a Cayley graph of a monoid `(V, *)` (generated by `Q : Set V`). -/
def IsCayleyGraphOfMonoid {V : Type u} {A : Type v} (G : LabeledGraph V A) : Prop :=
  ∃ (_ : Monoid V) (Q : Set V) (emb : Q ↪ A),
    Submonoid.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb

/-- `G : LabeledGraph V A` is a Cayley graph of a semigroup `(V, *)` (generated by `Q : Set V`). -/
def IsCayleyGraphOfSemigroup {V : Type u} {A : Type v} (G : LabeledGraph V A) : Prop :=
  ∃ (_ : Semigroup V) (Q : Set V) (emb : Q ↪ A),
    Subsemigroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb

/-- `G : LabeledGraph V A` is a Cayley graph of a semilattice `(V, *)`. -/
def IsCayleyGraphOfSemilattice {V : Type u} {A : Type v} (G : LabeledGraph V A) : Prop :=
  ∃ (inst : CommSemigroup V) (Q : Set V) (emb : Q ↪ A),
    @IsSemilattice V inst ∧ Subsemigroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb

/-- `G : LabeledGraph V A` is a Cayley graph of a group `(V, *)` (generated by `Q : Set V`). -/
def IsCayleyGraphOfGroup {V : Type u} {A : Type v} (G : LabeledGraph V A) : Prop :=
  ∃ (_ : Group V) (Q : Set V) (emb : Q ↪ A),
    Subgroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb

end CayleyDefinitions

section PublicApi

variable {V : Type u} {A : Type v} {W : Type u'} (G : LabeledGraph V A)

theorem noIsolated_iff : G.NoIsolated ↔ ∀ s : V, s ∈ G.vertices := Iff.rfl

theorem nonempty_iff : G.Nonempty ↔ ∃ s a t, G.Edge s a t := Iff.rfl

theorem isCaucalGraph_iff : G.IsCaucalGraph ↔ G.NoIsolated ∧ G.Nonempty := Iff.rfl

theorem isOutSimpleVertex_iff (s : V) :
    G.IsOutSimpleVertex s ↔ ∀ ⦃a b : A⦄ ⦃t : V⦄, G.Edge s a t → G.Edge s b t → a = b := Iff.rfl

theorem isSimple_iff : G.IsSimple ↔ ∀ s : V, G.IsOutSimpleVertex s := Iff.rfl

theorem isInSimpleVertex_iff (s : V) :
    G.IsInSimpleVertex s ↔ ∀ ⦃a b : A⦄ ⦃t : V⦄, G.Edge t a s → G.Edge t b s → a = b := Iff.rfl

@[simp]
theorem toDigraph_adj (s t : V) : G.toDigraph.Adj s t ↔ G.UnlabeledAdj s t := Iff.rfl

@[simp]
theorem noEdge_iff (s t : V) : G.NoEdge s t ↔ ¬ G.UnlabeledAdj s t := Iff.rfl

theorem reachable_iff (s t : V) :
    G.Reachable s t ↔ Relation.ReflTransGen G.UnlabeledAdj s t := Iff.rfl

@[simp]
theorem reachable_refl (s : V) : G.Reachable s s := Relation.ReflTransGen.refl

theorem Reachable.single {s t : V} (h : G.UnlabeledAdj s t) : G.Reachable s t :=
  Relation.ReflTransGen.single h

theorem Reachable.trans {s t r : V} (h₁ : G.Reachable s t) (h₂ : G.Reachable t r) :
    G.Reachable s r :=
  Relation.ReflTransGen.trans h₁ h₂

theorem isAccessibleFrom_iff (P : Set V) :
    G.IsAccessibleFrom P ↔ ∀ s : V, ∃ r ∈ P, G.Reachable r s := Iff.rfl

@[simp]
theorem reachableRoot_coe (r : V) : (G.reachableRoot r).1 = r := by
  simp [reachableRoot]

theorem isRoot_iff (r : V) : G.IsRoot r ↔ ∀ s : V, G.Reachable r s := Iff.rfl

theorem isCoRoot_iff (r : V) : G.IsCoRoot r ↔ G.reverse.IsRoot r := Iff.rfl

theorem isStronglyConnected_iff : G.IsStronglyConnected ↔ ∀ s t : V, G.Reachable s t := Iff.rfl

theorem isOneRoot_iff (r : V) : G.IsOneRoot r ↔ ∀ s : V, G.UnlabeledAdj r s := Iff.rfl

theorem isComplete_iff : G.IsComplete ↔ ∀ s t : V, G.UnlabeledAdj s t := Iff.rfl

theorem isOneCoroot_iff (r : V) : G.IsOneCoroot r ↔ G.reverse.IsOneRoot r := Iff.rfl

theorem isConnected_iff :
    G.IsConnected ↔ ∀ s t : V, Relation.ReflTransGen G.SymmAdj s t := Iff.rfl

@[simp]
theorem wordMirror_wordMirror (u : FreeMonoid A) : wordMirror (wordMirror u) = u := by
  simp [wordMirror]

theorem hasStepWord_iff (s : V) (u : FreeMonoid A) :
    G.HasStepWord s u ↔ ∃ t : V, G.StepWord s u t := Iff.rfl

theorem confluentWord_iff (s : V) (u v : FreeMonoid A) (t : V) :
    G.ConfluentWord s u v t ↔ G.StepWord s u t ∧ G.StepWord s v t := Iff.rfl

theorem hasConfluentWord_iff (s : V) (u v : FreeMonoid A) :
    G.HasConfluentWord s u v ↔ ∃ t : V, G.ConfluentWord s u v t := Iff.rfl

theorem elementaryPath_iff (s : V) (u : FreeMonoid A) (t : V) :
    G.ElementaryPath s u t ↔
      ∃ vs : List V, G.LabeledWalk s (FreeMonoid.toList u) vs t ∧ (s :: vs).Nodup := Iff.rfl

theorem elementaryCycle_iff (s : V) (u v : FreeMonoid A) :
    G.ElementaryCycle s u v ↔
      u * v ≠ 1 ∧ ∃ (m : V) (vs₁ vs₂ : List V),
        G.LabeledWalk s (FreeMonoid.toList u) vs₁ m ∧
        G.LabeledWalk s (FreeMonoid.toList v) vs₂ m ∧
        (s :: (vs₁ ++ vs₂.dropLast)).Nodup := Iff.rfl

@[simp]
theorem Hom.map_edge {G : LabeledGraph V A} {H : LabeledGraph W A} (h : G.Hom H) {s t : V}
    {a : A} (he : G.Edge s a t) : H.Edge (h s) a (h t) :=
  h.map_edge' he

@[simp]
theorem Iso.map_edge_iff {G : LabeledGraph V A} {H : LabeledGraph W A} (h : G.Iso H)
    (s t : V) (a : A) :
    H.Edge (h.toEquiv s) a (h.toEquiv t) ↔ G.Edge s a t :=
  h.map_edge_iff' s t a

@[simp]
theorem Iso.refl_apply (s : V) : (Iso.refl G).toEquiv s = s := by
  simp [Iso.refl]

@[simp]
theorem Iso.symm_apply {G : LabeledGraph V A} {H : LabeledGraph W A} (h : G.Iso H) (s : W) :
    h.symm.toEquiv s = h.toEquiv.symm s := by
  simp [Iso.symm]

@[simp]
theorem Iso.trans_apply {Z : Type w} {G : LabeledGraph V A} {H : LabeledGraph W A}
    {K : LabeledGraph Z A} (h₁ : G.Iso H) (h₂ : H.Iso K) (s : V) :
    (h₁.trans h₂).toEquiv s = h₂.toEquiv (h₁.toEquiv s) := by
  simp [Iso.trans]

theorem vertexIso_iff (s t : V) : G.VertexIso s t ↔ ∃ h : G.Iso G, h.toEquiv s = t := Iff.rfl

theorem isVertexTransitive_iff : G.IsVertexTransitive ↔ ∀ s t : V, G.VertexIso s t := Iff.rfl

theorem accessibleIso_iff (s t : V) :
    G.AccessibleIso s t ↔
      ∃ h : (G.reachableSubgraph s).Iso (G.reachableSubgraph t),
        h.toEquiv (G.reachableRoot s) = G.reachableRoot t := Iff.rfl

theorem isForwardVertexTransitive_iff :
    G.IsForwardVertexTransitive ↔ ∀ s t : V, G.AccessibleIso s t := Iff.rfl

@[simp]
theorem chainLabelInv_inl (a : A) : chainLabelInv (Sum.inl a) = Sum.inr a := by
  simp [chainLabelInv]

@[simp]
theorem chainLabelInv_inr (a : A) : chainLabelInv (Sum.inr a) = Sum.inl a := by
  simp [chainLabelInv]

@[simp]
theorem chainLabelInv_involutive (l : A ⊕ A) : chainLabelInv (chainLabelInv l) = l := by
  cases l <;> simp

@[simp]
theorem chainWordInv_of (l : A ⊕ A) :
    chainWordInv (FreeMonoid.of l) = FreeMonoid.of (chainLabelInv l) := by
  simp [chainWordInv, chainLabelInv]

@[simp]
theorem chainWordInv_involutive (u : FreeMonoid (A ⊕ A)) :
    chainWordInv (chainWordInv u) = u := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul l u ih => simp [ih]

@[simp]
theorem chainWordInv_wordMirror (u : FreeMonoid (A ⊕ A)) :
    chainWordInv (wordMirror u) = wordMirror (chainWordInv u) := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul l u ih => simp [ih]

@[simp]
theorem chainWordMirrorInv_one : chainWordMirrorInv (1 : FreeMonoid (A ⊕ A)) = 1 := by
  simp [chainWordMirrorInv]

@[simp]
theorem chainWordMirrorInv_of (l : A ⊕ A) :
    chainWordMirrorInv (FreeMonoid.of l) = FreeMonoid.of (chainLabelInv l) := by
  simp [chainWordMirrorInv]

@[simp]
theorem chainWordMirrorInv_mul (u v : FreeMonoid (A ⊕ A)) :
    chainWordMirrorInv (u * v) = chainWordMirrorInv v * chainWordMirrorInv u := by
  simp [chainWordMirrorInv]

@[simp]
theorem chainWordMirrorInv_involutive (u : FreeMonoid (A ⊕ A)) :
    chainWordMirrorInv (chainWordMirrorInv u) = u := by
  simp [chainWordMirrorInv]

theorem chainWord_iff (s : V) (u : FreeMonoid (A ⊕ A)) (t : V) :
    G.ChainWord s u t ↔ G.double.StepWord s u t := Iff.rfl

theorem hasChainConfluent_iff (s : V) (u v : FreeMonoid (A ⊕ A)) :
    G.HasChainConfluent s u v ↔ G.double.HasConfluentWord s u v := Iff.rfl

theorem isDeterministic_iff :
    G.IsDeterministic ↔ ∀ ⦃r s t : V⦄ ⦃a : A⦄, G.Edge r a s → G.Edge r a t → s = t := Iff.rfl

theorem isCoDeterministic_iff : G.IsCoDeterministic ↔ G.reverse.IsDeterministic := Iff.rfl

theorem isSourceCompleteVertex_iff (r : V) :
    G.IsSourceCompleteVertex r ↔ ∀ a ∈ G.labels, ∃ s : V, G.Edge r a s := Iff.rfl

theorem isSourceComplete_iff : G.IsSourceComplete ↔ ∀ r : V, G.IsSourceCompleteVertex r := Iff.rfl

theorem isTargetCompleteVertex_iff (r : V) :
    G.IsTargetCompleteVertex r ↔ G.reverse.IsSourceCompleteVertex r := Iff.rfl

theorem isTargetComplete_iff : G.IsTargetComplete ↔ ∀ r : V, G.IsTargetCompleteVertex r := Iff.rfl

theorem commStep_iff (u v : FreeMonoid A) :
    CommStep u v ↔
      ∃ (x y : FreeMonoid A) (a b : A),
        u = x * FreeMonoid.of a * FreeMonoid.of b * y ∧
        v = x * FreeMonoid.of b * FreeMonoid.of a * y := Iff.rfl

theorem commCongr_iff (u v : FreeMonoid A) :
    CommCongr u v ↔ Relation.EqvGen CommStep u v := Iff.rfl

theorem isCommutativeVertex_iff (r : V) :
    G.IsCommutativeVertex r ↔
      ∀ ⦃s : V⦄ ⦃u v : FreeMonoid A⦄, G.StepWord r u s → CommCongr u v → G.StepWord r v s := Iff.rfl

theorem isCommutative_iff : G.IsCommutative ↔ ∀ r : V, G.IsCommutativeVertex r := Iff.rfl

theorem isLocallyCommutativeVertex_iff (r : V) :
    G.IsLocallyCommutativeVertex r ↔
      ∀ ⦃s : V⦄ ⦃a b : A⦄, a ∈ G.labels → b ∈ G.labels →
        G.StepWord r (FreeMonoid.of a * FreeMonoid.of b) s →
        G.StepWord r (FreeMonoid.of b * FreeMonoid.of a) s := Iff.rfl

theorem isLoopPropagatingVertex_iff (r : V) :
    G.IsLoopPropagatingVertex r ↔ ∀ ⦃a : A⦄, G.Edge r a r → ∀ s : V, G.Edge s a s := Iff.rfl

theorem isPropagatingVertex_iff (r : V) :
    G.IsPropagatingVertex r ↔
      ∀ ⦃u v : FreeMonoid A⦄, G.HasConfluentWord r u v → ∀ s : V, G.HasConfluentWord s u v :=
  Iff.rfl

theorem isOnePropagatingVertex_iff (r : V) :
    G.IsOnePropagatingVertex r ↔
      ∀ ⦃a b : A⦄, a ∈ G.labels → b ∈ G.labels →
        G.HasConfluentWord r (FreeMonoid.of a) (FreeMonoid.of b) →
        ∀ s : V, G.HasConfluentWord s (FreeMonoid.of a) (FreeMonoid.of b) := Iff.rfl

theorem isPropagating_iff : G.IsPropagating ↔ ∀ r : V, G.IsPropagatingVertex r := Iff.rfl

theorem isOnePropagating_iff : G.IsOnePropagating ↔ ∀ r : V, G.IsOnePropagatingVertex r := Iff.rfl

theorem isElementaryPropagatingVertex_iff (r : V) :
    G.IsElementaryPropagatingVertex r ↔
      ∀ ⦃u v : FreeMonoid A⦄, G.ElementaryCycle r u v → ∀ s : V, G.ElementaryCycle s u v :=
  Iff.rfl

theorem isElementaryPropagating_iff :
    G.IsElementaryPropagating ↔ ∀ r : V, G.IsElementaryPropagatingVertex r := Iff.rfl

theorem isChainCommutativeVertex_iff (r : V) :
    G.IsChainCommutativeVertex r ↔ G.double.IsCommutativeVertex r := Iff.rfl

theorem isChainCommutative_iff : G.IsChainCommutative ↔ G.double.IsCommutative := Iff.rfl

theorem isLocallyChainCommutativeVertex_iff (r : V) :
    G.IsLocallyChainCommutativeVertex r ↔ G.double.IsLocallyCommutativeVertex r := Iff.rfl

theorem isChainPropagatingVertex_iff (r : V) :
    G.IsChainPropagatingVertex r ↔ G.double.IsPropagatingVertex r := Iff.rfl

theorem isChainPropagating_iff : G.IsChainPropagating ↔ G.double.IsPropagating := Iff.rfl

@[simp]
theorem mem_elemCycleLang_iff (s : V) (u : FreeMonoid (A ⊕ A)) :
    u ∈ G.elemCycleLang s ↔ G.double.ElementaryCycle s 1 u := Iff.rfl

@[simp]
theorem cayleyGraph_edge {M : Type u} [Mul M] (Q : Set M) (p q t : M) :
    (cayleyGraph M Q).Edge p q t ↔ q ∈ Q ∧ p * q = t := by
  simp [cayleyGraph]

theorem isLeftIdentity_iff {M : Type u} [Mul M] (e : M) :
    IsLeftIdentity e ↔ ∀ p : M, e * p = p := Iff.rfl

theorem isIdentity_iff {M : Type u} [Mul M] (e : M) :
    IsIdentity e ↔ (∀ p : M, e * p = p) ∧ (∀ p : M, p * e = p) := Iff.rfl

theorem isLeftInvertible_iff {M : Type u} [Mul M] (e : M) :
    IsLeftInvertible e ↔ ∀ p : M, ∃ q : M, q * p = e := Iff.rfl

theorem isRightInvertible_iff {M : Type u} [Mul M] (e : M) :
    IsRightInvertible e ↔ ∀ p : M, ∃ q : M, p * q = e := Iff.rfl

theorem isSemilattice_iff {M : Type u} [CommSemigroup M] :
    IsSemilattice M ↔ ∀ p : M, p * p = p := Iff.rfl

theorem isCayleyGraphOfMonoid_iff :
    G.IsCayleyGraphOfMonoid ↔
      ∃ (_ : Monoid V) (Q : Set V) (emb : Q ↪ A),
        Submonoid.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb := Iff.rfl

theorem isCayleyGraphOfSemigroup_iff :
    G.IsCayleyGraphOfSemigroup ↔
      ∃ (_ : Semigroup V) (Q : Set V) (emb : Q ↪ A),
        Subsemigroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb := Iff.rfl

theorem isCayleyGraphOfSemilattice_iff :
    G.IsCayleyGraphOfSemilattice ↔
      ∃ (inst : CommSemigroup V) (Q : Set V) (emb : Q ↪ A),
        @IsSemilattice V inst ∧ Subsemigroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb :=
  Iff.rfl

theorem isCayleyGraphOfGroup_iff :
    G.IsCayleyGraphOfGroup ↔
      ∃ (_ : Group V) (Q : Set V) (emb : Q ↪ A),
        Subgroup.closure Q = ⊤ ∧ G = generalizedCayleyGraph V Q emb := Iff.rfl

end PublicApi

end LabeledGraph

end Papers.arxiv_1903_06521
