module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02083.Trees

/-!
# Raw Greg Trees, Statistics, Cayley Embedding, and Figure 1

This module formalizes vertex-indexed raw Greg trees (`RawGregTree n`) as genuine `SimpleGraph`
trees on labelled vertices `1..n` and unlabelled vertices `Fin u` of degree at least `3`, together
with the Euler bound `u ≤ n - 2`, rooted tree statistics (`beta`, `impe`, `impp`, `degRoot`, `gap`,
`isLeading`, `lead`), the improper-parent equivalence (`RawGregTree.isImproperParent_iff`), root
degree and leading-vertex bounds (`RawGregTree.one_le_degRoot`,
`RawGregTree.degRoot_add_one_le_lead`), the bijection `cayleyTreeEquivRawGregTreeZero` with
`CayleyTree n` when `unl = 0`, and the concrete Figure 1 witness `fig1RawGregTree`. Label-fixing
graph isomorphism quotienting (`GregTree n`) is constructed in `GregQuotient.lean`.

## Main declarations

- `GregVert`, `isLabelled`, `isUnlabelled`, `card_gregVert`
- `gregTree_one_le`, `gregTree_unlabelled_le`, `gregTree_unlabelled_eq_zero_of_le_two`
- `RawGregTree`, `RawGregTree.ofUnbounded`, `RawGregTree.ofNeighborFinset`, `instFintypeRawGregTree`
- `RawGregTree.beta`, `RawGregTree.impe`, `RawGregTree.impp`, `RawGregTree.degRoot`,
  `RawGregTree.gap`, `RawGregTree.gapHead`, `RawGregTree.isLeading`, `RawGregTree.lead`
- `RawGregTree.isImproperParent_iff`, `RawGregTree.isLeading_root`, `RawGregTree.isLeading_two`,
  `RawGregTree.not_isImproperParent_of_isLeading`, `RawGregTree.one_le_degRoot`,
  `RawGregTree.degRoot_add_one_le_lead`
- `cayleyTreeEquivRawGregTreeZero` and preservation theorems for `beta`, `impe`, `impp`, `degRoot`,
  `isLeading`, and `lead`
- `fig1RawGregTree` and verified statistic values (`fig1RawGregTree_beta_four`,
  `fig1RawGregTree_beta_seven`, `fig1RawGregTree_beta_inr`, `fig1RawGregTree_impe`,
  `fig1RawGregTree_gap_three`, `fig1RawGregTree_gap_two`, `fig1RawGregTree_gap_six`)

## Source correspondence

- `greg.tex` (Section 2, Preliminaries):
  - Definition 2.1 (Greg trees, `greg.tex:117-123`): `GregVert`, `RawGregTree`,
    `gregTree_unlabelled_le`.
  - Figure 1 (`figures/atree.tex`): `fig1RawGregTree`.
  - Definition 2.2 (`β_T` and improper edges, `greg.tex:137-141`): `RawGregTree.beta`,
    `RawGregTree.isImproperEdge`, `RawGregTree.impe`.
  - Definition 2.4 (`greg.tex:168-171`): `RawGregTree.isImproperParent_iff`,
    `RawGregTree.impp`.
  - Definitions 2.9–2.10 (greater ancestors path `gap(i)` and leading vertices,
    `greg.tex:226-236`): `RawGregTree.gap`, `RawGregTree.gapHead`, `RawGregTree.isLeading`,
    `RawGregTree.lead`, `RawGregTree.isLeading_root`, `RawGregTree.isLeading_two`,
    `RawGregTree.beta_eq_of_mem_gap_of_isLeading`, `RawGregTree.not_isImproperParent_of_isLeading`.

## Formalization notes

- In `greg.tex:230`, the inline example on Figure 1 states
  `gap(6) = (6)`. By Definition 2.9 (`greg.tex:227`), the path from root `1` to `6` in
  `figures/atree.tex` is `(1, 7, u, 6)`, and since `u` is unlabelled and `7 ≥ 6`, the longest
  suffix whose labelled vertices have labels `≥ 6` is `(7, u, 6)` (verified in
  `fig1RawGregTree_gap_six`).
-/

@[expose] public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Greg Vertex Carrier and the Euler Bound -/

section GregVertAndEuler

/-- Vertex type for a Greg tree with `n` labelled vertices `[1..n]` and `u` unlabelled
vertices `Fin u`. -/
abbrev GregVert (n u : ℕ) : Type := Sum (LabVert n) (Fin u)

/-- Predicate that a vertex of `GregVert n u` is labelled. -/
def isLabelled {n u : ℕ} : GregVert n u → Prop
  | .inl _ => True
  | .inr _ => False

/-- Predicate that a vertex of `GregVert n u` is unlabelled. -/
def isUnlabelled {n u : ℕ} : GregVert n u → Prop
  | .inl _ => False
  | .inr _ => True

@[simp] theorem isLabelled_inl {n u : ℕ} (i : LabVert n) :
    isLabelled (.inl i : GregVert n u) := trivial
@[simp] theorem isLabelled_inr {n u : ℕ} (k : Fin u) : ¬ isLabelled (.inr k : GregVert n u) := id
@[simp] theorem isUnlabelled_inl {n u : ℕ} (i : LabVert n) :
    ¬ isUnlabelled (.inl i : GregVert n u) := id
@[simp] theorem isUnlabelled_inr {n u : ℕ} (k : Fin u) :
    isUnlabelled (.inr k : GregVert n u) := trivial

theorem isLabelled_iff_exists {n u : ℕ} (v : GregVert n u) :
    isLabelled v ↔ ∃ i : LabVert n, v = .inl i := by
  cases v with
  | inl i => exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ trivial⟩
  | inr k => exact ⟨fun h ↦ False.elim h, fun ⟨_, h⟩ ↦ nomatch h⟩

theorem isUnlabelled_iff_exists {n u : ℕ} (v : GregVert n u) :
    isUnlabelled v ↔ ∃ k : Fin u, v = .inr k := by
  cases v with
  | inl i => exact ⟨fun h ↦ False.elim h, fun ⟨_, h⟩ ↦ nomatch h⟩
  | inr k => exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ trivial⟩

theorem not_isLabelled_iff {n u : ℕ} (v : GregVert n u) : ¬ isLabelled v ↔ isUnlabelled v := by
  cases v <;> simp

instance instDecidablePredIsLabelled (n u : ℕ) : DecidablePred (@isLabelled n u)
  | .inl _ => isTrue trivial | .inr _ => isFalse id

instance instDecidablePredIsUnlabelled (n u : ℕ) : DecidablePred (@isUnlabelled n u)
  | .inl _ => isFalse id | .inr _ => isTrue trivial

/-- Cardinality of `GregVert n u`. -/
theorem card_gregVert (n u : ℕ) : Fintype.card (GregVert n u) = n + u := by
  rw [Fintype.card_sum, card_labVert, Fintype.card_fin]

private theorem two_mul_le_of_isTree_deg_ge_three {n u : ℕ}
    {G : SimpleGraph (GregVert n u)} (hG : G.IsTree)
    (hdeg : ∀ k : Fin u, 3 ≤ (G.neighborSet (.inr k)).ncard) (hu : 1 ≤ u) :
    2 ≤ n + u ∧ 2 * u ≤ n + u - 2 := by
  have htwo : 2 ≤ n + u := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    have hu1 : u = 1 := by omega
    subst hn0 hu1
    let k₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have hpos : 0 < (G.neighborSet (.inr k₀)).ncard := by have := hdeg k₀; omega
    obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    rw [SimpleGraph.mem_neighborSet] at hy
    rcases y with i | k
    · exact absurd i.2.1 (by have := i.2.2; omega)
    · have hk : k = k₀ := Fin.ext (by omega)
      subst hk; exact G.ne_of_adj hy rfl
  have _ : Nontrivial (GregVert n u) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_gregVert]; omega)
  have hsum := hG.sum_ncard_neighborSet_sub_one
  rw [card_gregVert, Fintype.sum_sum_type] at hsum
  have hsum_inr : 2 * u ≤ ∑ k : Fin u, ((G.neighborSet (.inr k)).ncard - 1) := by
    calc 2 * u = ∑ _k : Fin u, 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ k : Fin u, ((G.neighborSet (.inr k)).ncard - 1) :=
          Finset.sum_le_sum fun k _ ↦ by have := hdeg k; omega
  omega

/-- Every Greg tree has at least one labelled vertex (`1 ≤ n`). -/
theorem gregTree_one_le {n u : ℕ} {G : SimpleGraph (GregVert n u)} (hG : G.IsTree)
    (hdeg : ∀ k : Fin u, 3 ≤ (G.neighborSet (.inr k)).ncard) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · obtain ⟨v⟩ := hG.connected.nonempty
    rcases v with i | k
    · exact le_trans i.2.1 i.2.2
    · exact Fin.elim0 k
  · have h := (two_mul_le_of_isTree_deg_ge_three hG hdeg hu).2; omega

/-- Euler bound for Greg trees: any tree on `GregVert n u` whose unlabelled vertices have degree
at least `3` satisfies `u ≤ n - 2`. -/
theorem gregTree_unlabelled_le {n u : ℕ} {G : SimpleGraph (GregVert n u)} (hG : G.IsTree)
    (hdeg : ∀ k : Fin u, 3 ≤ (G.neighborSet (.inr k)).ncard) : u ≤ n - 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact Nat.zero_le _
  · have h := two_mul_le_of_isTree_deg_ge_three hG hdeg hu; omega

/-- A Greg tree with at most `2` labelled vertices has no unlabelled vertices. -/
theorem gregTree_unlabelled_eq_zero_of_le_two {n u : ℕ} {G : SimpleGraph (GregVert n u)}
    (hG : G.IsTree) (hdeg : ∀ k : Fin u, 3 ≤ (G.neighborSet (.inr k)).ncard) (hn : n ≤ 2) :
    u = 0 := by
  have h := gregTree_unlabelled_le hG hdeg; omega

/-- Euler bound stated using `neighborFinset` when `G.Adj` is decidable. -/
theorem gregTree_unlabelled_le_of_neighborFinset {n u : ℕ} {G : SimpleGraph (GregVert n u)}
    [DecidableRel G.Adj] (hG : G.IsTree)
    (hdeg : ∀ k : Fin u, 3 ≤ (G.neighborFinset (.inr k)).card) : u ≤ n - 2 :=
  gregTree_unlabelled_le hG fun k ↦ by rw [G.ncard_neighborSet (.inr k)]; exact hdeg k

end GregVertAndEuler

/-! ### 2. `RawGregTree` Structure, Extensionality, and Finiteness -/

section RawGregTreeDef

/-- A vertex-indexed raw Greg tree of size `n` rooted at `1`: a tree on `n` labelled vertices
`[1..n]` and `unl ≤ n - 2` unlabelled vertices, each of degree at least `3`. -/
structure RawGregTree (n : ℕ) : Type where
  /-- Number of unlabelled vertices. -/
  unl : ℕ
  /-- Euler bound `unl ≤ n - 2`. -/
  unl_le : unl ≤ n - 2
  /-- Underlying simple graph on `GregVert n unl`. -/
  graph : SimpleGraph (GregVert n unl)
  /-- Witness that `graph` is a tree. -/
  isTree : graph.IsTree
  /-- Every unlabelled vertex has degree at least `3`. -/
  deg_ge_three : ∀ k : Fin unl, 3 ≤ (graph.neighborSet (.inr k)).ncard

namespace RawGregTree

/-- Construct a `RawGregTree n` without manually supplying the Euler bound `u ≤ n - 2`. -/
def ofUnbounded {n : ℕ} (u : ℕ) (graph : SimpleGraph (GregVert n u)) (isTree : graph.IsTree)
    (deg_ge_three : ∀ k : Fin u, 3 ≤ (graph.neighborSet (.inr k)).ncard) : RawGregTree n :=
  ⟨u, gregTree_unlabelled_le isTree deg_ge_three, graph, isTree, deg_ge_three⟩

/-- Construct a `RawGregTree n` from a decidable graph with `neighborFinset` degree bounds. -/
def ofNeighborFinset {n : ℕ} (u : ℕ) (graph : SimpleGraph (GregVert n u))
    [DecidableRel graph.Adj] (isTree : graph.IsTree)
    (deg_ge_three : ∀ k : Fin u, 3 ≤ (graph.neighborFinset (.inr k)).card) : RawGregTree n :=
  ofUnbounded u graph isTree fun k ↦ by rw [graph.ncard_neighborSet (.inr k)]; exact deg_ge_three k

@[simp] theorem ofUnbounded_unl {n : ℕ} (u : ℕ) (graph : SimpleGraph (GregVert n u))
    (isTree : graph.IsTree)
    (deg_ge_three : ∀ k : Fin u, 3 ≤ (graph.neighborSet (.inr k)).ncard) :
    (ofUnbounded u graph isTree deg_ge_three).unl = u := rfl

@[simp] theorem ofUnbounded_graph {n : ℕ} (u : ℕ) (graph : SimpleGraph (GregVert n u))
    (isTree : graph.IsTree)
    (deg_ge_three : ∀ k : Fin u, 3 ≤ (graph.neighborSet (.inr k)).ncard) :
    (ofUnbounded u graph isTree deg_ge_three).graph = graph := rfl

@[simp] theorem ofNeighborFinset_unl {n : ℕ} (u : ℕ) (graph : SimpleGraph (GregVert n u))
    [DecidableRel graph.Adj] (isTree : graph.IsTree)
    (deg_ge_three : ∀ k : Fin u, 3 ≤ (graph.neighborFinset (.inr k)).card) :
    (ofNeighborFinset u graph isTree deg_ge_three).unl = u := rfl

@[simp] theorem ofNeighborFinset_graph {n : ℕ} (u : ℕ) (graph : SimpleGraph (GregVert n u))
    [DecidableRel graph.Adj] (isTree : graph.IsTree)
    (deg_ge_three : ∀ k : Fin u, 3 ≤ (graph.neighborFinset (.inr k)).card) :
    (ofNeighborFinset u graph isTree deg_ge_three).graph = graph := rfl

/-- Extensionality for `RawGregTree n` using `HEq` on the underlying graph. -/
theorem ext {n : ℕ} {T₁ T₂ : RawGregTree n} (hunl : T₁.unl = T₂.unl)
    (hgraph : HEq T₁.graph T₂.graph) : T₁ = T₂ := by
  cases T₁; cases T₂; dsimp only at hunl hgraph; subst hunl; cases hgraph; rfl

/-- Extensionality for `RawGregTree n` via adjacency along `Sum.map id (Fin.cast hunl)`. -/
theorem ext_adj {n : ℕ} {T₁ T₂ : RawGregTree n} (hunl : T₁.unl = T₂.unl)
    (hadj : ∀ u v : GregVert n T₁.unl,
      T₁.graph.Adj u v ↔
        T₂.graph.Adj (Sum.map id (Fin.cast hunl) u) (Sum.map id (Fin.cast hunl) v)) :
    T₁ = T₂ := by
  cases T₁; cases T₂; dsimp only at hunl hadj; subst hunl
  refine ext rfl (heq_of_eq ?_)
  ext u v; simpa using hadj u v

/-- Equivalent sigma-type representation of `RawGregTree n`. -/
def rawGregTreeEquivSigma (n : ℕ) :
    RawGregTree n ≃
      Σ u : {u : ℕ // u ≤ n - 2},
        {G : SimpleGraph (GregVert n u.1) //
          G.IsTree ∧ ∀ k : Fin u.1, 3 ≤ (G.neighborSet (.inr k)).ncard} where
  toFun T := ⟨⟨T.unl, T.unl_le⟩, ⟨T.graph, T.isTree, T.deg_ge_three⟩⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeRawGregTree (n : ℕ) : Fintype (RawGregTree n) := by
  classical
  let _ : Finite {u : ℕ // u ≤ n - 2} :=
    Finite.of_injective
      (fun u : {u : ℕ // u ≤ n - 2} ↦ (⟨u.1, Nat.lt_succ_of_le u.2⟩ : Fin (n - 2 + 1)))
      fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)
  let _ : ∀ u : {u : ℕ // u ≤ n - 2},
      Finite {G : SimpleGraph (GregVert n u.1) //
        G.IsTree ∧ ∀ k : Fin u.1, 3 ≤ (G.neighborSet (.inr k)).ncard} := fun u ↦ by
    let _ : Finite (SimpleGraph (GregVert n u.1)) :=
      Finite.of_injective (fun G : SimpleGraph (GregVert n u.1) ↦ G.Adj)
        fun _ _ h ↦ SimpleGraph.ext h
    exact Subtype.finite
  let _ : Finite (RawGregTree n) := Finite.of_equiv _ (rawGregTreeEquivSigma n).symm
  exact Fintype.ofFinite (RawGregTree n)

theorem one_le {n : ℕ} (T : RawGregTree n) : 1 ≤ n :=
  gregTree_one_le T.isTree T.deg_ge_three

instance instIsEmptyRawGregTreeZero : IsEmpty (RawGregTree 0) :=
  ⟨fun T ↦ by have := T.one_le; omega⟩

theorem three_le_card_neighborFinset {n : ℕ} (T : RawGregTree n) [DecidableRel T.graph.Adj]
    (k : Fin T.unl) : 3 ≤ (T.graph.neighborFinset (.inr k)).card := by
  have h := T.deg_ge_three k
  rwa [T.graph.ncard_neighborSet] at h

/-- Canonical root `1` of a `RawGregTree n`. -/
def root {n : ℕ} (T : RawGregTree n) : GregVert n T.unl := .inl (rootVert T.one_le)

theorem root_eq_inl {n : ℕ} (T : RawGregTree n) : T.root = .inl (rootVert T.one_le) := rfl

@[simp] theorem isLabelled_root {n : ℕ} (T : RawGregTree n) : isLabelled T.root := trivial
@[simp] theorem root_ne_inr {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) :
    T.root ≠ .inr k := by intro h; cases h

end RawGregTree

end RawGregTreeDef

/-! ### 3. Tree Statistics and Operations on `RawGregTree n` -/

section RawGregTreeStats

namespace RawGregTree

/-- Parent of `v` in `T` rooted at `1`. -/
noncomputable def parent {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) : GregVert n T.unl :=
  T.isTree.treeParent T.root v

/-- Definitional characterization of `RawGregTree.parent`. -/
theorem parent_def {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    T.parent v = T.isTree.treeParent T.root v := rfl

@[simp, grind =] theorem parent_root {n : ℕ} (T : RawGregTree n) : T.parent T.root = T.root :=
  T.isTree.treeParent_root T.root

/-- Finset of direct children of `v` in `T`. -/
noncomputable def children {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    Finset (GregVert n T.unl) := by
  classical exact Finset.univ.filter fun w ↦ T.isTree.IsChild T.root v w

@[simp, grind =] theorem mem_children_iff {n : ℕ} (T : RawGregTree n) {v w : GregVert n T.unl} :
    w ∈ T.children v ↔ T.isTree.IsChild T.root v w := by classical simp [children]

/-- Finset of descendants of `v` in `T` (including `v` itself). -/
noncomputable def descendants {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    Finset (GregVert n T.unl) := by
  classical exact Finset.univ.filter fun w ↦ T.isTree.IsAncestor T.root v w

@[simp, grind =] theorem mem_descendants_iff {n : ℕ} (T : RawGregTree n) {v w : GregVert n T.unl} :
    w ∈ T.descendants v ↔ T.isTree.IsAncestor T.root v w := by classical simp [descendants]

theorem self_mem_descendants {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    v ∈ T.descendants v := (mem_descendants_iff T).mpr (T.isTree.isAncestor_refl T.root v)

@[simp] theorem descendants_root {n : ℕ} (T : RawGregTree n) :
    T.descendants T.root = Finset.univ := by ext w; simp

theorem descendants_subset_of_mem_descendants {n : ℕ} {T : RawGregTree n}
    {u v : GregVert n T.unl} (hv : v ∈ T.descendants u) :
    T.descendants v ⊆ T.descendants u := fun _ hw ↦
  (mem_descendants_iff T).mpr (T.isTree.isAncestor_trans ((mem_descendants_iff T).mp hv)
    ((mem_descendants_iff T).mp hw))

theorem descendants_subset_of_mem_children {n : ℕ} {T : RawGregTree n}
    {u v : GregVert n T.unl} (hv : v ∈ T.children u) :
    T.descendants v ⊆ T.descendants u := fun _ hw ↦
  (mem_descendants_iff T).mpr (T.isTree.isAncestor_trans ((mem_children_iff T).mp hv).isAncestor
    ((mem_descendants_iff T).mp hw))

theorem notMem_descendants_of_mem_children {n : ℕ} {T : RawGregTree n}
    {u v : GregVert n T.unl} (hv : v ∈ T.children u) : u ∉ T.descendants v := by
  rw [mem_descendants_iff]; exact T.isTree.notMem_sector_of_isChild ((mem_children_iff T).mp hv)

theorem disjoint_descendants_of_mem_children_ne {n : ℕ} {T : RawGregTree n}
    {u v₁ v₂ : GregVert n T.unl} (hv₁ : v₁ ∈ T.children u) (hv₂ : v₂ ∈ T.children u)
    (hne : v₁ ≠ v₂) : Disjoint (T.descendants v₁) (T.descendants v₂) := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂; rw [mem_descendants_iff] at hw₁ hw₂
  exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne
    ((mem_children_iff T).mp hv₁) ((mem_children_iff T).mp hv₂) hne) hw₁ hw₂

/-- Every unlabelled vertex has at least `2` children. -/
theorem two_le_card_children_inr {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) :
    2 ≤ (T.children (.inr k)).card := by
  classical
  have hsub : T.graph.neighborFinset (.inr k) ⊆
      insert (T.parent (.inr k)) (T.children (.inr k)) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rcases (T.isTree.adj_iff_isChild_or_isChild (o := T.root)).mp hu with hch | hpar
    · exact Finset.mem_insert_of_mem ((T.mem_children_iff).mpr hch)
    · rw [Finset.mem_insert]; exact Or.inl (T.isTree.isAncestor_treeParent_of_isChild hpar).symm
  have hcard := Finset.card_le_card hsub
  have hins := Finset.card_insert_le (T.parent (.inr k)) (T.children (.inr k))
  have hdeg := T.three_le_card_neighborFinset k
  omega

/-- Finset of labelled descendants of `v` in `T`. -/
noncomputable def labelledDescendants {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    Finset (LabVert n) := by
  classical exact Finset.univ.filter fun i : LabVert n ↦ .inl i ∈ T.descendants v

@[simp, grind =] theorem mem_labelledDescendants_iff {n : ℕ} (T : RawGregTree n)
    {v : GregVert n T.unl} {i : LabVert n} :
    i ∈ T.labelledDescendants v ↔ .inl i ∈ T.descendants v := by
  classical simp [labelledDescendants]

/-- Every vertex in a Greg tree has at least one labelled descendant. -/
theorem labelledDescendants_nonempty {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    (T.labelledDescendants v).Nonempty := by
  classical
  obtain ⟨w, hw_mem, hw_max⟩ :=
    (T.descendants v).exists_max_image (T.graph.vertexLength T.root) ⟨v, T.self_mem_descendants v⟩
  have hchildren_empty : T.children w = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hc_desc : c ∈ T.descendants v :=
      T.descendants_subset_of_mem_descendants hw_mem
        (T.descendants_subset_of_mem_children hc (T.self_mem_descendants c))
    have hlt := hw_max c hc_desc
    have hlen : T.graph.vertexLength T.root c = T.graph.vertexLength T.root w + 1 :=
      ((T.mem_children_iff).mp hc).vertexLength_eq
    omega
  rcases w with i | k
  · exact ⟨i, (T.mem_labelledDescendants_iff).mpr hw_mem⟩
  · exfalso
    have hsub : T.graph.neighborSet (.inr k) ⊆ {T.parent (.inr k)} := by
      intro u hu
      rw [SimpleGraph.mem_neighborSet] at hu
      rcases (T.isTree.adj_iff_isChild_or_isChild (o := T.root)).mp hu with hch | hpar
      · have hmem : u ∈ T.children (.inr k) := (T.mem_children_iff).mpr hch
        rw [hchildren_empty] at hmem; exact (Finset.notMem_empty u hmem).elim
      · rw [Set.mem_singleton_iff]; exact (T.isTree.isAncestor_treeParent_of_isChild hpar).symm
    have hle : (T.graph.neighborSet (.inr k)).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
    have hge := T.deg_ge_three k
    omega

/-- Labelled descendant vertex achieving `T.beta v`. -/
noncomputable def betaVert {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) : LabVert n :=
  (T.labelledDescendants v).min' (T.labelledDescendants_nonempty v)

/-- Minimum label among labelled descendants of `v` in `T`. -/
noncomputable def beta {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) : ℕ :=
  (T.betaVert v).1

/-- Definitional characterization of `RawGregTree.beta`. -/
theorem beta_def {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    T.beta v = (T.betaVert v).1 := rfl

theorem betaVert_mem_labelledDescendants {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    T.betaVert v ∈ T.labelledDescendants v := Finset.min'_mem _ _

theorem inl_betaVert_mem_descendants {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    .inl (T.betaVert v) ∈ T.descendants v :=
  (T.mem_labelledDescendants_iff).mp (T.betaVert_mem_labelledDescendants v)

theorem beta_le_of_mem_descendants {n : ℕ} {T : RawGregTree n} {v : GregVert n T.unl}
    {i : LabVert n} (hi : .inl i ∈ T.descendants v) : T.beta v ≤ i.1 :=
  Finset.min'_le (T.labelledDescendants v) i ((T.mem_labelledDescendants_iff).mpr hi)

/-- Characterization of `T.beta v = m` as the minimum labelled descendant label. -/
theorem beta_eq_iff {n : ℕ} {T : RawGregTree n} {v : GregVert n T.unl} {m : ℕ} :
    T.beta v = m ↔ (∃ i : LabVert n, .inl i ∈ T.descendants v ∧ i.1 = m) ∧
      ∀ i : LabVert n, .inl i ∈ T.descendants v → m ≤ i.1 := by
  constructor
  · rintro rfl
    exact ⟨⟨T.betaVert v, T.inl_betaVert_mem_descendants v, rfl⟩,
      fun _ hi ↦ T.beta_le_of_mem_descendants hi⟩
  · rintro ⟨⟨i, hi, rfl⟩, hle⟩
    exact le_antisymm (T.beta_le_of_mem_descendants hi)
      (hle (T.betaVert v) (T.inl_betaVert_mem_descendants v))

theorem beta_le_self {n : ℕ} (T : RawGregTree n) (i : LabVert n) : T.beta (.inl i) ≤ i.1 :=
  T.beta_le_of_mem_descendants (T.self_mem_descendants (.inl i))

@[simp, grind =] theorem beta_root {n : ℕ} (T : RawGregTree n) : T.beta T.root = 1 := by
  have hle : T.beta T.root ≤ (rootVert T.one_le).1 := T.beta_le_self (rootVert T.one_le)
  have hge : 1 ≤ (T.betaVert T.root).1 := (T.betaVert T.root).2.1
  change (T.betaVert T.root).1 = 1
  change (T.betaVert T.root).1 ≤ 1 at hle
  omega

theorem beta_le_of_mem_children {n : ℕ} {T : RawGregTree n} {u v : GregVert n T.unl}
    (hv : v ∈ T.children u) : T.beta u ≤ T.beta v :=
  T.beta_le_of_mem_descendants
    (T.descendants_subset_of_mem_children hv (T.inl_betaVert_mem_descendants v))

theorem beta_injOn_children {n : ℕ} (T : RawGregTree n) (u : GregVert n T.unl) :
    Set.InjOn T.beta (T.children u : Set (GregVert n T.unl)) := by
  intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
  exact Finset.disjoint_left.mp (T.disjoint_descendants_of_mem_children_ne hv₁ hv₂ hne)
    (T.inl_betaVert_mem_descendants v₁)
    ((congrArg Sum.inl (Subtype.ext heq : T.betaVert v₁ = T.betaVert v₂)) ▸
      T.inl_betaVert_mem_descendants v₂)

theorem exists_child_beta_eq_of_inr {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) :
    ∃ w ∈ T.children (.inr k), T.beta w = T.beta (.inr k) := by
  have hmem := T.inl_betaVert_mem_descendants (.inr k)
  have hne : (.inl (T.betaVert (.inr k)) : GregVert n T.unl) ≠ .inr k := by intro h; cases h
  obtain ⟨w, ⟨hw_ch, hw_desc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
    ⟨(T.mem_descendants_iff).mp hmem, hne⟩
  have hw_mem : w ∈ T.children (.inr k) := (T.mem_children_iff).mpr hw_ch
  refine ⟨w, hw_mem, le_antisymm ?_ (T.beta_le_of_mem_children hw_mem)⟩
  exact T.beta_le_of_mem_descendants ((T.mem_descendants_iff).mpr hw_desc)

/-- Predicate that `(u, v)` is an improper child edge of `T` (`u` is labelled and
`T.beta v < u_label`). -/
def isImproperEdge {n : ℕ} (T : RawGregTree n) (u v : GregVert n T.unl) : Prop :=
  T.isTree.IsChild T.root u v ∧ ∃ i : LabVert n, u = .inl i ∧ T.beta v < i.1

@[simp, grind =] theorem isImproperEdge_iff {n : ℕ} (T : RawGregTree n) (u v : GregVert n T.unl) :
    T.isImproperEdge u v ↔
      T.isTree.IsChild T.root u v ∧ ∃ i : LabVert n, u = .inl i ∧ T.beta v < i.1 := Iff.rfl

theorem isImproperEdge_inl_iff {n : ℕ} (T : RawGregTree n) (i : LabVert n)
    (v : GregVert n T.unl) :
    T.isImproperEdge (.inl i) v ↔ T.isTree.IsChild T.root (.inl i) v ∧ T.beta v < i.1 := by
  simp [isImproperEdge]

theorem not_isImproperEdge_inr {n : ℕ} (T : RawGregTree n) (k : Fin T.unl)
    (v : GregVert n T.unl) : ¬ T.isImproperEdge (.inr k) v := by
  rintro ⟨_, _, h, _⟩; cases h

/-- Total number of improper edges in `T`. -/
noncomputable def impe {n : ℕ} (T : RawGregTree n) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : GregVert n T.unl ↦
    v ≠ T.root ∧ ∃ i : LabVert n, T.parent v = .inl i ∧ T.beta v < i.1).card

/-- Characterization of `RawGregTree.impe` as the cardinality of non-root vertices whose parent
is labelled with label strictly exceeding the child's `beta`. -/
theorem impe_eq_ncard {n : ℕ} (T : RawGregTree n) :
    T.impe = {v : GregVert n T.unl |
      v ≠ T.root ∧ ∃ i : LabVert n, T.parent v = .inl i ∧ T.beta v < i.1}.ncard := by
  classical
  rw [impe, Set.ncard_eq_toFinset_card']
  congr 1; ext v; simp

/-- Characterization of `RawGregTree.impe` as the cardinality of improper directed child edges. -/
theorem impe_eq_ncard_pairs {n : ℕ} (T : RawGregTree n) :
    T.impe = {e : GregVert n T.unl × GregVert n T.unl | T.isImproperEdge e.1 e.2}.ncard := by
  classical
  have hset : {e : GregVert n T.unl × GregVert n T.unl | T.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : GregVert n T.unl × GregVert n T.unl ↦
        T.isImproperEdge e.1 e.2) := by ext e; simp
  rw [impe, hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun v _ ↦ (T.parent v, v)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨T.isTree.isChild_treeParent hv.1, hv.2⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨_, he_child, i, rfl, he_lt⟩ := Finset.mem_filter.mp he
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_child.ne_root, i, ?_, he_lt⟩,
      Prod.ext (T.isTree.isAncestor_treeParent_of_isChild he_child) rfl⟩
    dsimp only [parent]; exact T.isTree.isAncestor_treeParent_of_isChild he_child

/-- Predicate that vertex `v` is an improper parent in `T` (has at least one improper child). -/
def isImproperParent {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) : Prop :=
  ∃ w ∈ T.children v, T.isImproperEdge v w

/-- Definitional characterization of `RawGregTree.isImproperParent`. -/
theorem isImproperParent_def {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    T.isImproperParent v ↔ ∃ w ∈ T.children v, T.isImproperEdge v w := Iff.rfl

@[simp] theorem not_isImproperParent_inr {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) :
    ¬ T.isImproperParent (.inr k) := by
  rintro ⟨_, _, h⟩; exact T.not_isImproperEdge_inr k _ h

/-- Improper-parent characterization (Definition 2.4): `v` is an improper parent in `T` iff
`v` is a labelled vertex `.inl i` with `T.beta v ≠ i.1`. -/
theorem isImproperParent_iff {n : ℕ} (T : RawGregTree n) (v : GregVert n T.unl) :
    T.isImproperParent v ↔ ∃ i : LabVert n, v = .inl i ∧ T.beta v ≠ i.1 := by
  constructor
  · rintro ⟨w, hw, _, i, rfl, hlt⟩
    have hle := T.beta_le_of_mem_children hw; exact ⟨i, rfl, by omega⟩
  · rintro ⟨i, rfl, hne⟩
    have hlt : T.beta (.inl i) < i.1 := lt_of_le_of_ne (T.beta_le_self i) hne
    have hbv_ne : (.inl (T.betaVert (.inl i)) : GregVert n T.unl) ≠ .inl i := fun h ↦ by
      have hval : (T.betaVert (.inl i)).1 = i.1 := congrArg Subtype.val (Sum.inl.inj h)
      change T.beta (.inl i) = i.1 at hval; omega
    obtain ⟨w, ⟨hw_ch, hw_desc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
      ⟨(T.mem_descendants_iff).mp (T.inl_betaVert_mem_descendants (.inl i)), hbv_ne⟩
    refine ⟨w, (T.mem_children_iff).mpr hw_ch, hw_ch, i, rfl, ?_⟩
    have hle := T.beta_le_of_mem_descendants ((T.mem_descendants_iff).mpr hw_desc)
    change T.beta w ≤ T.beta (.inl i) at hle; omega

@[simp] theorem not_isImproperParent_root {n : ℕ} (T : RawGregTree n) :
    ¬ T.isImproperParent T.root := by
  rw [T.isImproperParent_iff]
  rintro ⟨i, hi, hne⟩
  rw [T.beta_root] at hne
  rw [T.root_eq_inl] at hi
  have h1 : i.1 = (rootVert T.one_le).1 := congrArg Subtype.val (Sum.inl.inj hi.symm)
  change i.1 = 1 at h1
  omega

/-- Total number of improper parents in `T`. -/
noncomputable def impp {n : ℕ} (T : RawGregTree n) : ℕ := by
  classical exact (Finset.univ.filter fun v : GregVert n T.unl ↦ T.isImproperParent v).card

/-- Characterization of `RawGregTree.impp` as the cardinality of improper parents. -/
theorem impp_eq_ncard {n : ℕ} (T : RawGregTree n) :
    T.impp = {v : GregVert n T.unl | T.isImproperParent v}.ncard := by
  classical
  rw [impp, Set.ncard_eq_toFinset_card']; congr 1; ext v; simp

/-- Characterization of `RawGregTree.impp` as the cardinality of improper labelled parents. -/
theorem impp_eq_ncard_labVert {n : ℕ} (T : RawGregTree n) :
    T.impp = {i : LabVert n | T.isImproperParent (.inl i)}.ncard := by
  classical
  rw [impp, Set.ncard_eq_toFinset_card']; symm
  refine Finset.card_bij (fun (i : LabVert n) _ ↦ Sum.inl i) ?_
    (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
  · intro i hi
    simpa only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
      true_and] using hi
  · rintro v hv; obtain ⟨_, himp⟩ := Finset.mem_filter.mp hv
    rcases v with i | k
    · exact ⟨i, by simpa using himp, rfl⟩
    · exact absurd himp (T.not_isImproperParent_inr k)

/-- Degree of the root `1` in `T`. -/
noncomputable def degRoot {n : ℕ} (T : RawGregTree n) : ℕ := (T.children T.root).card

/-- Definitional characterization of `RawGregTree.degRoot`. -/
theorem degRoot_def {n : ℕ} (T : RawGregTree n) : T.degRoot = (T.children T.root).card := rfl

theorem degRoot_eq_ncard_neighborSet {n : ℕ} (T : RawGregTree n) :
    T.degRoot = (T.graph.neighborSet T.root).ncard := by
  classical
  rw [degRoot_def, T.graph.ncard_neighborSet T.root]
  change (T.children T.root).card = (T.graph.neighborFinset T.root).card
  congr 1; ext v; rw [T.mem_children_iff, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h ↦ h.adj, fun h ↦ ⟨h, T.isTree.isAncestor_root T.root v⟩⟩

/-- Greater ancestors path `gap(i)` for a labelled vertex `i` in `T`. Unlabelled vertices along
the root-to-`i` geodesic satisfy the greater-ancestor condition vacuously. -/
noncomputable def gap {n : ℕ} (T : RawGregTree n) (i : LabVert n) : List (GregVert n T.unl) :=
  ((T.isTree.uniquePath T.root (.inl i)).support.reverse.takeWhile
    (Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true))).reverse

/-- Definitional characterization of `RawGregTree.gap`. -/
theorem gap_def {n : ℕ} (T : RawGregTree n) (i : LabVert n) :
    T.gap i = ((T.isTree.uniquePath T.root (.inl i)).support.reverse.takeWhile
      (Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true))).reverse := rfl

theorem gap_ne_nil {n : ℕ} (T : RawGregTree n) (i : LabVert n) : T.gap i ≠ [] := by
  rw [gap]
  have hrev_ne : (T.isTree.uniquePath T.root (.inl i)).support.reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hhead : (T.isTree.uniquePath T.root (.inl i)).support.reverse.head hrev_ne = .inl i := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support]
  cases hrev : (T.isTree.uniquePath T.root (.inl i)).support.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons a l => have ha : a = .inl i := by simpa [hrev] using hhead
                subst ha; simp

/-- Initial vertex `a_p` of `T.gap i`. -/
noncomputable def gapHead {n : ℕ} (T : RawGregTree n) (i : LabVert n) : GregVert n T.unl :=
  (T.gap i).head (T.gap_ne_nil i)

/-- Definitional characterization of `RawGregTree.gapHead`. -/
theorem gapHead_def {n : ℕ} (T : RawGregTree n) (i : LabVert n) :
    T.gapHead i = (T.gap i).head (T.gap_ne_nil i) := rfl

/-- A labelled vertex `i` is leading if `T.beta (T.gapHead i) = i.1`. -/
def isLeading {n : ℕ} (T : RawGregTree n) (i : LabVert n) : Prop := T.beta (T.gapHead i) = i.1

@[simp, grind =] theorem isLeading_iff {n : ℕ} (T : RawGregTree n) (i : LabVert n) :
    T.isLeading i ↔ T.beta (T.gapHead i) = i.1 := Iff.rfl

/-- Total number of leading vertices in `T`. -/
noncomputable def lead {n : ℕ} (T : RawGregTree n) : ℕ := by
  classical exact (Finset.univ.filter fun i : LabVert n ↦ T.isLeading i).card

/-- Characterization of `RawGregTree.lead` as the cardinality of leading vertices. -/
theorem lead_eq_ncard {n : ℕ} (T : RawGregTree n) :
    T.lead = {i : LabVert n | T.isLeading i}.ncard := by
  classical
  rw [lead, Set.ncard_eq_toFinset_card']
  congr 1; ext i; simp

@[simp] theorem gap_root {n : ℕ} (T : RawGregTree n) : T.gap (rootVert T.one_le) = [T.root] := by
  rw [gap, root_eq_inl, T.isTree.uniquePath_self]; simp

@[simp] theorem gapHead_root {n : ℕ} (T : RawGregTree n) :
    T.gapHead (rootVert T.one_le) = T.root := by simp [gapHead]

theorem isLeading_root {n : ℕ} (T : RawGregTree n) : T.isLeading (rootVert T.one_le) := by
  simp [isLeading]; rfl

private theorem mem_takeWhile_true {α : Type*} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ l.takeWhile p → p x = true
  | [], h => nomatch h
  | a :: l, h => by
    rw [List.takeWhile_cons] at h; split_ifs at h with ha
    · rcases List.mem_cons.mp h with rfl | hl; exacts [ha, mem_takeWhile_true hl]
    · exact nomatch h

private theorem head_dropWhile_false {α : Type*} {p : α → Bool} :
    ∀ {l : List α} (h : l.dropWhile p ≠ []), p ((l.dropWhile p).head h) = false
  | [], h => absurd rfl h
  | a :: l, h => by
    cases hpa : p a with
    | true =>
      have h' : l.dropWhile p ≠ [] := by simpa [List.dropWhile_cons, hpa] using h
      simpa [List.dropWhile_cons, hpa] using head_dropWhile_false (l := l) h'
    | false => simp [hpa]

private theorem support_uniquePath_eq_append_parent {n : ℕ} (T : RawGregTree n)
    {v : GregVert n T.unl} (hv : v ≠ T.root) :
    (T.isTree.uniquePath T.root v).support =
      (T.isTree.uniquePath T.root (T.parent v)).support ++ [v] := by
  have hc := T.isTree.isChild_treeParent hv
  let hadj : T.graph.Adj (T.parent v) v := hc.adj
  let hanc : T.isTree.IsAncestor T.root (T.parent v) v := hc.isAncestor
  have hpath : T.isTree.uniquePath T.root v =
      (T.isTree.uniquePath T.root (T.parent v)).concat hadj :=
    T.isTree.isAcyclic.path_concat (T.isTree.uniquePath_isPath T.root (T.parent v))
      (T.isTree.uniquePath_isPath T.root v) hadj hanc
  rw [hpath, SimpleGraph.Walk.support_concat]

private theorem list_append_eq_of_nodup_mid {α : Type*} {b : α} :
    ∀ {a₁ a₂ t₁ t₂ : List α}, (a₁ ++ b :: t₁).Nodup →
      a₁ ++ b :: t₁ = a₂ ++ b :: t₂ → a₁ = a₂ ∧ t₁ = t₂
  | [], [], _, _, _, h => by simpa using h
  | [], y :: ys, _, t₂, hnd, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    have hmem : b ∈ ys ++ b :: t₂ := by simp
    rw [← htail] at hmem; exact absurd hmem (List.nodup_cons.mp hnd).1
  | x :: xs, [], t₁, _, hnd, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    exact absurd (by simp : x ∈ xs ++ x :: t₁) (List.nodup_cons.mp hnd).1
  | x :: xs, y :: ys, t₁, t₂, hnd, h => by
    simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, htail⟩
    obtain ⟨h1, h2⟩ := list_append_eq_of_nodup_mid (List.nodup_cons.mp hnd).2 htail
    exact ⟨congrArg (x :: ·) h1, h2⟩

theorem gap_eq_support_uniquePath {n : ℕ} (T : RawGregTree n) (i : LabVert n) :
    T.gap i = (T.isTree.uniquePath (T.gapHead i) (.inl i)).support := by
  let p : GregVert n T.unl → Bool := Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true)
  let L := (T.isTree.uniquePath T.root (.inl i)).support
  let pref := L.reverse.takeWhile p; let rest := L.reverse.dropWhile p
  have hrev_nil : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hp_head : p (L.reverse.head hrev_nil) = true := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support]; exact decide_eq_true le_rfl
  have hsplit : pref ++ rest = L.reverse := List.takeWhile_append_dropWhile
  have hpref_ne : pref ≠ [] := by
    cases h : L.reverse with
    | nil => exact absurd h hrev_nil
    | cons x xs =>
      have hx : p x = true := by simpa [h] using hp_head
      rw [show pref = x :: xs.takeWhile p by simp [pref, h, hx]]; exact List.cons_ne_nil _ _
  let b := pref.getLast hpref_ne
  have hpref_rev_ne : pref.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hpref_ne
  have hb_eq : T.gapHead i = b := List.head_reverse hpref_rev_ne
  have hL_eq : L = rest.reverse ++ pref.reverse := by
    simpa [List.reverse_append] using (congrArg List.reverse hsplit).symm
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, pref.reverse = b :: t₁ := by
    cases hp : pref.reverse with
    | nil => exact absurd hp hpref_rev_ne
    | cons z zs =>
      have hz : z = b := by
        simpa [hp] using (List.head_reverse hpref_rev_ne : pref.reverse.head hpref_rev_ne = b)
      exact ⟨zs, hz ▸ rfl⟩
  have hb_mem : b ∈ L := by rw [hL_eq, ht₁]; simp
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, (T.isTree.uniquePath b (.inl i)).support = b :: t₂ := by
    have hne := SimpleGraph.Walk.support_ne_nil (T.isTree.uniquePath b (.inl i))
    have hhead := SimpleGraph.Walk.head_support (T.isTree.uniquePath b (.inl i))
    cases hs : (T.isTree.uniquePath b (.inl i)).support with
    | nil => exact absurd hs hne
    | cons z zs => exact ⟨zs, (by simpa [hs] using hhead : z = b) ▸ rfl⟩
  have hLb : L = (T.isTree.uniquePath T.root b).support.dropLast ++
      (T.isTree.uniquePath b (.inl i)).support := by
    have hsupp :=
      congrArg SimpleGraph.Walk.support (T.isTree.uniquePath_append_of_mem_support hb_mem)
    rw [SimpleGraph.Walk.support_append] at hsupp
    have hsplit_b : (T.isTree.uniquePath T.root b).support =
        (T.isTree.uniquePath T.root b).support.dropLast ++ [b] := by
      have hlast_b := SimpleGraph.Walk.getLast_support (T.isTree.uniquePath T.root b)
      have := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil
        (T.isTree.uniquePath T.root b))
      rw [hlast_b] at this; exact this.symm
    have hcons_tail : b :: (T.isTree.uniquePath b (.inl i)).support.tail =
        (T.isTree.uniquePath b (.inl i)).support := by rw [ht₂]; rfl
    rw [hsplit_b, List.append_assoc, List.cons_append, List.nil_append, hcons_tail] at hsupp
    exact hsupp.symm
  have hL_split1 : L = rest.reverse ++ b :: t₁ := by rwa [ht₁] at hL_eq
  have hL_split2 : L = (T.isTree.uniquePath T.root b).support.dropLast ++ b :: t₂ := by
    rwa [ht₂] at hLb
  have ht12 := (list_append_eq_of_nodup_mid
    (hL_split1 ▸ (T.isTree.uniquePath_isPath T.root (.inl i)).support_nodup)
    (hL_split1.symm.trans hL_split2)).2
  change pref.reverse = _; rw [ht₁, ht12, ← ht₂, hb_eq]

theorem gapHead_mem_gap {n : ℕ} (T : RawGregTree n) (i : LabVert n) : T.gapHead i ∈ T.gap i := by
  rw [gapHead_def]; exact List.head_mem _

theorem mem_descendants_of_mem_gap {n : ℕ} {T : RawGregTree n} {i : LabVert n}
    {v : GregVert n T.unl} (hv : v ∈ T.gap i) :
    v ∈ T.descendants (T.gapHead i) ∧ .inl i ∈ T.descendants v := by
  rw [T.gap_eq_support_uniquePath i] at hv
  have hb_anc : T.isTree.IsAncestor T.root (T.gapHead i) (.inl i) := by
    have hmem := T.gapHead_mem_gap i; rw [gap_def] at hmem
    exact List.mem_reverse.mp (List.takeWhile_subset _ (List.mem_reverse.mp hmem))
  have h1 := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hb_anc
  have h2 := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hv
  have h3 := T.isTree.connected.dist_triangle (u := T.root) (v := T.gapHead i) (w := v)
  have h4 := T.isTree.connected.dist_triangle (u := T.root) (v := v) (w := .inl i)
  have hv_anc_b : T.isTree.IsAncestor T.root (T.gapHead i) v :=
    T.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  have hbi : T.isTree.IsAncestor T.root v (.inl i) :=
    T.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by
      have := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hv_anc_b; omega)
  exact ⟨(T.mem_descendants_iff).mpr hv_anc_b, (T.mem_descendants_iff).mpr hbi⟩

theorem inl_mem_descendants_gapHead {n : ℕ} (T : RawGregTree n) (i : LabVert n) :
    .inl i ∈ T.descendants (T.gapHead i) :=
  (T.mem_descendants_of_mem_gap (v := .inl i) (by
    rw [T.gap_eq_support_uniquePath i]
    exact (T.isTree.uniquePath (T.gapHead i) (.inl i)).end_mem_support)).1

theorem gap_step_of_ne {n : ℕ} (T : RawGregTree n) {i : LabVert n}
    (hi : i ≠ rootVert T.one_le) :
    T.gapHead i ≠ T.root ∧ ∃ p : LabVert n, T.parent (T.gapHead i) = .inl p ∧ p.1 < i.1 := by
  let p : GregVert n T.unl → Bool := Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true)
  let L := (T.isTree.uniquePath T.root (.inl i)).support
  have hrev_nil : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hp_head : p (L.reverse.head hrev_nil) = true := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support]; exact decide_eq_true le_rfl
  have hlast : L.reverse.getLast hrev_nil = T.root := by
    rw [List.getLast_reverse, SimpleGraph.Walk.head_support]
  have hp_last : p (L.reverse.getLast hrev_nil) = false := by
    rw [hlast, T.root_eq_inl]
    change decide (i.1 ≤ (rootVert T.one_le).1) = false
    rw [decide_eq_false_iff_not, not_le]
    have hi1 : i.1 ≠ 1 := fun h ↦ hi (Subtype.ext h)
    have hge := i.2.1; change i.1 > 1; omega
  let pref := L.reverse.takeWhile p; let rest := L.reverse.dropWhile p
  have hsplit : pref ++ rest = L.reverse := List.takeWhile_append_dropWhile
  have hpref_ne : pref ≠ [] := by
    cases h : L.reverse with
    | nil => exact absurd h hrev_nil
    | cons x xs =>
      have hx : p x = true := by simpa [h] using hp_head
      rw [show pref = x :: xs.takeWhile p by simp [pref, h, hx]]; exact List.cons_ne_nil _ _
  have hrest_ne : rest ≠ [] := fun h0 ↦ by
    rw [h0, List.append_nil] at hsplit
    have hmem : L.reverse.getLast hrev_nil ∈ pref := by rw [hsplit]; exact List.getLast_mem hrev_nil
    have hbt := mem_takeWhile_true hmem
    rw [hp_last] at hbt; cases hbt
  let b := pref.getLast hpref_ne; let a := rest.head hrest_ne
  have ha_false : p a = false := head_dropWhile_false hrest_ne
  have hpref_rev_ne : pref.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hpref_ne
  have hb_eq : T.gapHead i = b := List.head_reverse hpref_rev_ne
  have hL_eq : L = rest.reverse ++ pref.reverse := by
    simpa [List.reverse_append] using (congrArg List.reverse hsplit).symm
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, pref.reverse = b :: t₁ := by
    cases hp : pref.reverse with
    | nil => exact absurd hp hpref_rev_ne
    | cons z zs =>
      have hz : z = b := by
        simpa [hp] using (List.head_reverse hpref_rev_ne : pref.reverse.head hpref_rev_ne = b)
      exact ⟨zs, hz ▸ rfl⟩
  have hb_mem : b ∈ L := by rw [hL_eq, ht₁]; simp
  have hb_ne : b ≠ T.root := fun hbr ↦ by
    have hbt : p b = true := mem_takeWhile_true (List.getLast_mem hpref_ne)
    rw [hbr, ← hlast, hp_last] at hbt; cases hbt
  have hLb : L = (T.isTree.uniquePath T.root (T.parent b)).support ++
      (b :: (T.isTree.uniquePath b (.inl i)).support.tail) := by
    have hsupp :=
      congrArg SimpleGraph.Walk.support (T.isTree.uniquePath_append_of_mem_support hb_mem)
    rw [SimpleGraph.Walk.support_append, support_uniquePath_eq_append_parent T hb_ne,
      List.append_assoc] at hsupp; simpa using hsupp.symm
  have hL_split1 : L = rest.reverse ++ b :: t₁ := by rwa [ht₁] at hL_eq
  have hrest_eq : rest.reverse = (T.isTree.uniquePath T.root (T.parent b)).support :=
    (list_append_eq_of_nodup_mid
      (hL_split1 ▸ (T.isTree.uniquePath_isPath T.root (.inl i)).support_nodup)
      (hL_split1.symm.trans hLb)).1
  have ha_parent : a = T.parent b := by
    have hrev_ne' : rest.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hrest_ne
    have hlast_r : rest.reverse.getLast hrev_ne' = a := List.getLast_reverse hrev_ne'
    rw [← hlast_r]; simp_rw [hrest_eq]; exact SimpleGraph.Walk.getLast_support _
  rw [hb_eq]; refine ⟨hb_ne, ?_⟩
  rcases ha_case : a with par | k
  · have hlt : par.1 < i.1 := by
      have ha' := ha_false; rw [ha_case] at ha'
      exact not_le.mp (decide_eq_false_iff_not.mp ha')
    exact ⟨par, ha_parent.symm.trans ha_case, hlt⟩
  · exfalso; have ha' := ha_false; rw [ha_case] at ha'; simp [p] at ha'

/-- Every vertex `2` (when `2 ≤ n`) is a leading vertex. -/
theorem isLeading_two {n : ℕ} (T : RawGregTree n) (hn : 2 ≤ n) :
    T.isLeading ⟨2, by omega, hn⟩ := by
  let two : LabVert n := ⟨2, by omega, hn⟩
  have hne : two ≠ rootVert T.one_le := fun h ↦ by
    have := congrArg Subtype.val h; change (2 : ℕ) = 1 at this; omega
  have hgap_ne := (T.gap_step_of_ne hne).1
  have hle : T.beta (T.gapHead two) ≤ two.1 :=
    T.beta_le_of_mem_descendants (T.inl_mem_descendants_gapHead two)
  have hge : two.1 ≤ T.beta (T.gapHead two) := by
    have hmem : .inl (T.betaVert (T.gapHead two)) ∈ T.descendants (T.gapHead two) :=
      T.inl_betaVert_mem_descendants (T.gapHead two)
    have hne1 : (T.betaVert (T.gapHead two)).1 ≠ 1 := fun h1 ↦ by
      have heq_root : (.inl (T.betaVert (T.gapHead two)) : GregVert n T.unl) = T.root := by
        rw [T.root_eq_inl]; exact congrArg Sum.inl (Subtype.ext h1)
      rw [heq_root, T.mem_descendants_iff, T.isTree.isAncestor_root_iff] at hmem
      exact hgap_ne hmem
    have hge1 := (T.betaVert (T.gapHead two)).2.1
    change 2 ≤ (T.betaVert (T.gapHead two)).1; omega
  rw [T.isLeading_iff]; exact le_antisymm hle hge

/-- For any leading vertex `i`, every vertex on `T.gap i` has `T.beta v = i.1`. -/
theorem beta_eq_of_mem_gap_of_isLeading {n : ℕ} {T : RawGregTree n} {i : LabVert n}
    (hi : T.isLeading i) {v : GregVert n T.unl} (hv : v ∈ T.gap i) : T.beta v = i.1 := by
  obtain ⟨hv_desc, hi_desc⟩ := T.mem_descendants_of_mem_gap hv
  have hle : T.beta v ≤ i.1 := T.beta_le_of_mem_descendants hi_desc
  have hge : i.1 ≤ T.beta v := by
    have hanc : T.beta (T.gapHead i) ≤ T.beta v := T.beta_le_of_mem_descendants
      (T.descendants_subset_of_mem_descendants hv_desc (T.inl_betaVert_mem_descendants v))
    rw [T.isLeading_iff] at hi; omega
  exact le_antisymm hle hge

/-- A leading vertex `i` has `T.beta (.inl i) = i.1`. -/
theorem beta_eq_of_isLeading {n : ℕ} {T : RawGregTree n} {i : LabVert n} (hi : T.isLeading i) :
    T.beta (.inl i) = i.1 :=
  T.beta_eq_of_mem_gap_of_isLeading hi (by
    rw [T.gap_eq_support_uniquePath i]
    exact (T.isTree.uniquePath (T.gapHead i) (.inl i)).end_mem_support)

/-- Every leading vertex is a proper parent. -/
theorem not_isImproperParent_of_isLeading {n : ℕ} {T : RawGregTree n} {i : LabVert n}
    (hi : T.isLeading i) : ¬ T.isImproperParent (.inl i) := by
  rw [T.isImproperParent_iff]
  rintro ⟨j, hj, hne⟩
  have hij : j = i := Sum.inl.inj hj.symm
  subst hij; exact hne (T.beta_eq_of_isLeading hi)

/-- Every raw Greg tree of size `n ≥ 2` has root degree at least `1`. -/
theorem one_le_degRoot {n : ℕ} (hn : 2 ≤ n) (T : RawGregTree n) : 1 ≤ T.degRoot := by
  let two : LabVert n := ⟨2, by omega, hn⟩
  have hne : (.inl two : GregVert n T.unl) ≠ T.root := fun h ↦ by
    have := congrArg Subtype.val (Sum.inl.inj h); change 2 = 1 at this; omega
  obtain ⟨c, ⟨hc, -⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
    ⟨T.isTree.mem_sector_iff.mpr (T.isTree.isAncestor_root T.root (.inl two)), hne⟩
  exact Finset.one_le_card.mpr ⟨c, (T.mem_children_iff).mpr hc⟩

/-- Every raw Greg tree satisfies `T.degRoot + 1 ≤ T.lead`. -/
theorem degRoot_add_one_le_lead {n : ℕ} (T : RawGregTree n) : T.degRoot + 1 ≤ T.lead := by
  classical
  have hne_root : ∀ c ∈ T.children T.root, T.betaVert c ≠ rootVert T.one_le := fun c hc h ↦
    T.notMem_descendants_of_mem_children hc
      (by rw [T.root_eq_inl, ← h]; exact T.inl_betaVert_mem_descendants c)
  have hlead_child : ∀ c ∈ T.children T.root, T.isLeading (T.betaVert c) := fun c hc ↦ by
    let i := T.betaVert c
    obtain ⟨c', ⟨hc'_ch, hg_sec⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
      ⟨T.isTree.mem_sector_iff.mpr (T.isTree.isAncestor_root T.root (T.gapHead i)),
        (T.gap_step_of_ne (hne_root c hc)).1⟩
    have hg_desc : T.gapHead i ∈ T.descendants c' :=
      (T.mem_descendants_iff).mpr (T.isTree.mem_sector_iff.mp hg_sec)
    have hcc' : c' = c := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (T.disjoint_descendants_of_mem_children_ne ((T.mem_children_iff).mpr hc'_ch) hc hne)
        (T.descendants_subset_of_mem_descendants hg_desc (T.inl_mem_descendants_gapHead i))
        (T.inl_betaVert_mem_descendants c)
    subst hcc'
    exact le_antisymm (T.beta_le_of_mem_descendants (T.inl_mem_descendants_gapHead i))
      (T.beta_le_of_mem_descendants
        (T.descendants_subset_of_mem_descendants hg_desc (T.inl_betaVert_mem_descendants _)))
  have hinj : Set.InjOn T.betaVert (T.children T.root : Set (GregVert n T.unl)) :=
    fun c₁ hc₁ c₂ hc₂ h ↦ T.beta_injOn_children T.root hc₁ hc₂ (congrArg Subtype.val h)
  have hsub : insert (rootVert T.one_le) ((T.children T.root).image T.betaVert) ⊆
      Finset.univ.filter (fun i : LabVert n ↦ T.isLeading i) := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_insert.mp hi).elim
      (fun h ↦ h ▸ T.isLeading_root) fun h ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h; exact hlead_child c hc⟩
  have hnotMem : rootVert T.one_le ∉ (T.children T.root).image T.betaVert := fun h ↦ by
    obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h; exact hne_root c hc hEq
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj] at hcard

end RawGregTree

end RawGregTreeStats

/-! ### 4. Bijection with `CayleyTree n` when `unl = 0` -/

section CayleyBijection

/-- Equivalence between `LabVert n` and `GregVert n 0`. -/
def labVertEquivGregVertZero (n : ℕ) : LabVert n ≃ GregVert n 0 where
  toFun i := .inl i
  invFun | .inl i => i | .inr k => Fin.elim0 k
  left_inv _ := rfl
  right_inv | .inl _ => rfl | .inr k => Fin.elim0 k

/-- Equivalence between `LabVert n` and `GregVert n u` when `u = 0`. -/
def labVertEquivGregVertOfEqZero {n u : ℕ} (h : u = 0) : LabVert n ≃ GregVert n u where
  toFun i := .inl i
  invFun | .inl i => i | .inr k => Fin.elim0 (h ▸ k)
  left_inv _ := rfl
  right_inv | .inl _ => rfl | .inr k => Fin.elim0 (h ▸ k)

/-- Graph isomorphism between a `CayleyTree n` and its image in `GregVert n 0`. -/
def cayleyToGregGraphIso {n : ℕ} (T : CayleyTree n) :
    T.graph ≃g T.graph.comap (labVertEquivGregVertZero n).symm where
  toEquiv := labVertEquivGregVertZero n
  map_rel_iff' := by intro a b; simp [SimpleGraph.comap_adj, labVertEquivGregVertZero]

/-- Map a `CayleyTree n` to a `RawGregTree n` with `unl = 0`. -/
def cayleyToRawGregTree {n : ℕ} (T : CayleyTree n) : {G : RawGregTree n // G.unl = 0} :=
  ⟨RawGregTree.ofUnbounded 0 (T.graph.comap (labVertEquivGregVertZero n).symm)
    ((cayleyToGregGraphIso T).isTree_iff.mp T.isTree) (fun k ↦ Fin.elim0 k), rfl⟩

/-- Map a `RawGregTree n` with `unl = 0` to a `CayleyTree n`. -/
def rawGregTreeZeroToCayley {n : ℕ} (G : {G : RawGregTree n // G.unl = 0}) : CayleyTree n :=
  let iso : G.1.graph.comap Sum.inl ≃g G.1.graph :=
    { toEquiv := labVertEquivGregVertOfEqZero G.2, map_rel_iff' := by intro a b; rfl }
  ⟨G.1.graph.comap Sum.inl, iso.isTree_iff.mpr G.1.isTree⟩

/-- Explicit bijection between `CayleyTree n` and `{G : RawGregTree n // G.unl = 0}`. -/
def cayleyTreeEquivRawGregTreeZero {n : ℕ} : CayleyTree n ≃ {G : RawGregTree n // G.unl = 0} where
  toFun := cayleyToRawGregTree
  invFun := rawGregTreeZeroToCayley
  left_inv T := by ext i j; rfl
  right_inv := by
    rintro ⟨G, h0⟩
    refine Subtype.ext (RawGregTree.ext_adj h0.symm fun u v ↦ ?_)
    match u, v with
    | .inl _, .inl _ => rfl
    | .inl _, .inr l => exact Fin.elim0 l
    | .inr k, _ => exact Fin.elim0 k

@[simp] theorem cayleyTreeEquivRawGregTreeZero_apply_unl {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivRawGregTreeZero T).1.unl = 0 := rfl

@[simp] theorem cayleyTreeEquivRawGregTreeZero_apply_adj {n : ℕ} (T : CayleyTree n)
    (i j : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.graph.Adj (.inl i) (.inl j) ↔ T.graph.Adj i j := Iff.rfl

@[simp] theorem cayleyTreeEquivRawGregTreeZero_symm_apply_adj {n : ℕ}
    (G : {G : RawGregTree n // G.unl = 0}) (i j : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero.symm G).graph.Adj i j ↔
      G.1.graph.Adj (.inl i) (.inl j) := Iff.rfl

private theorem iso_uniquePath {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (φ : G₁ ≃g G₂) (u v : V₁) :
    h₂.uniquePath (φ u) (φ v) = (h₁.uniquePath u v).map φ.toHom := by
  symm; exact h₂.uniquePath_eq_of_isPath ((h₁.uniquePath_isPath u v).map φ.injective)

private theorem iso_isAncestor_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (φ : G₁ ≃g G₂) (o u v : V₁) :
    h₂.IsAncestor (φ o) (φ u) (φ v) ↔ h₁.IsAncestor o u v := by
  rw [h₂.isAncestor_def, h₁.isAncestor_def, iso_uniquePath h₁ h₂ φ o v,
    SimpleGraph.Walk.support_map, List.mem_map]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ (φ.injective hfx) ▸ hx, fun hu ↦ ⟨u, hu, rfl⟩⟩

private theorem iso_isChild_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (φ : G₁ ≃g G₂) (o u v : V₁) :
    h₂.IsChild (φ o) (φ u) (φ v) ↔ h₁.IsChild o u v := by
  rw [h₂.isChild_def, h₁.isChild_def, φ.map_rel_iff, iso_isAncestor_iff h₁ h₂ φ o u v]

private theorem cayley_root_eq {n : ℕ} (T : CayleyTree n) :
    (cayleyToGregGraphIso T) T.root = (cayleyTreeEquivRawGregTreeZero T).1.root := by
  rw [RawGregTree.root_eq_inl]; exact congrArg Sum.inl (Subtype.ext T.root_val)

private theorem cayley_isAncestor_iff {n : ℕ} (T : CayleyTree n) (i j : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.isTree.IsAncestor
        (cayleyTreeEquivRawGregTreeZero T).1.root (.inl i) (.inl j) ↔
      T.isTree.IsAncestor T.root i j :=
  cayley_root_eq T ▸ iso_isAncestor_iff T.isTree (cayleyTreeEquivRawGregTreeZero T).1.isTree
    (cayleyToGregGraphIso T) T.root i j

private theorem cayley_isChild_iff {n : ℕ} (T : CayleyTree n) (i j : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.isTree.IsChild
        (cayleyTreeEquivRawGregTreeZero T).1.root (.inl i) (.inl j) ↔
      T.isTree.IsChild T.root i j :=
  cayley_root_eq T ▸ iso_isChild_iff T.isTree (cayleyTreeEquivRawGregTreeZero T).1.isTree
    (cayleyToGregGraphIso T) T.root i j

/-- `cayleyTreeEquivRawGregTreeZero` preserves `parent`. -/
theorem parent_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.parent (.inl i) = .inl (T.parent i) := by
  by_cases hi : i = T.root
  · subst hi
    have hr : (.inl T.root : GregVert n (cayleyTreeEquivRawGregTreeZero T).1.unl) =
        (cayleyTreeEquivRawGregTreeZero T).1.root := (cayley_root_eq T).symm
    rw [RawGregTree.parent_def, hr, (cayleyTreeEquivRawGregTreeZero T).1.isTree.treeParent_root,
      T.parent_root, ← hr]
  · have hi' : (.inl i : GregVert n (cayleyTreeEquivRawGregTreeZero T).1.unl) ≠
        (cayleyTreeEquivRawGregTreeZero T).1.root := fun h ↦ by
      rw [← cayley_root_eq T] at h; exact hi (Sum.inl.inj h)
    rw [RawGregTree.parent_def, (cayleyTreeEquivRawGregTreeZero T).1.isTree.treeParent_eq_iff hi',
      T.parent_def]
    exact (cayley_isChild_iff T (T.isTree.treeParent T.root i) i).mpr
      (T.isTree.isChild_treeParent hi)

/-- `cayleyTreeEquivRawGregTreeZero` preserves `children`. -/
theorem children_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.children (.inl i) =
      (T.children i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext v
  simp only [RawGregTree.mem_children_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
    CayleyTree.mem_children_iff]
  rcases v with j | k
  · exact ⟨fun h ↦ ⟨j, (cayley_isChild_iff T i j).mp h, rfl⟩,
      fun ⟨a, ha, hEq⟩ ↦ Sum.inl.inj hEq ▸ (cayley_isChild_iff T i a).mpr ha⟩
  · exact Fin.elim0 k

/-- `cayleyTreeEquivRawGregTreeZero` preserves `descendants`. -/
theorem descendants_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.descendants (.inl i) =
      (T.descendants i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext v
  simp only [RawGregTree.mem_descendants_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
    CayleyTree.mem_descendants_iff]
  rcases v with j | k
  · exact ⟨fun h ↦ ⟨j, (cayley_isAncestor_iff T i j).mp h, rfl⟩,
      fun ⟨a, ha, hEq⟩ ↦ Sum.inl.inj hEq ▸ (cayley_isAncestor_iff T i a).mpr ha⟩
  · exact Fin.elim0 k

/-- `cayleyTreeEquivRawGregTreeZero` preserves `beta`. -/
theorem beta_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.beta (.inl i) = T.beta i := by
  have h1 : (cayleyTreeEquivRawGregTreeZero T).1.beta (.inl i) ≤ T.beta i := by
    rw [T.beta_def]
    refine (cayleyTreeEquivRawGregTreeZero T).1.beta_le_of_mem_descendants ?_
    rw [descendants_cayleyTreeEquivRawGregTreeZero]
    exact Finset.mem_map.mpr ⟨T.betaVert i, T.betaVert_mem_descendants i, rfl⟩
  have h2 : T.beta i ≤ (cayleyTreeEquivRawGregTreeZero T).1.beta (.inl i) := by
    rw [RawGregTree.beta_def]
    refine T.beta_le_of_mem_descendants ?_
    have hmem := (cayleyTreeEquivRawGregTreeZero T).1.inl_betaVert_mem_descendants (.inl i)
    rw [descendants_cayleyTreeEquivRawGregTreeZero, Finset.mem_map] at hmem
    obtain ⟨j, hj, hEq⟩ := hmem
    exact Sum.inl.inj hEq ▸ hj
  exact le_antisymm h1 h2

/-- `cayleyTreeEquivRawGregTreeZero` preserves `isImproperEdge`. -/
theorem isImproperEdge_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n)
    (i j : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.isImproperEdge (.inl i) (.inl j) ↔
      T.isImproperEdge i j := by
  rw [RawGregTree.isImproperEdge_inl_iff, CayleyTree.isImproperEdge_iff,
    cayley_isChild_iff T i j, beta_cayleyTreeEquivRawGregTreeZero T j]

/-- `cayleyTreeEquivRawGregTreeZero` preserves `impe`. -/
theorem impe_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivRawGregTreeZero T).1.impe = T.impe := by
  rw [RawGregTree.impe_eq_ncard_pairs, T.impe_eq_ncard_pairs]
  classical
  have hG : {e : GregVert n 0 × GregVert n 0 |
      (cayleyTreeEquivRawGregTreeZero T).1.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : GregVert n 0 × GregVert n 0 ↦
        (cayleyTreeEquivRawGregTreeZero T).1.isImproperEdge e.1 e.2) := by ext e; simp
  have hT : {e : LabVert n × LabVert n | T.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : LabVert n × LabVert n ↦ T.isImproperEdge e.1 e.2) := by
    ext e; simp
  change {e : GregVert n 0 × GregVert n 0 | _}.ncard = _
  rw [hG, hT, Set.ncard_coe_finset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij (fun (e : LabVert n × LabVert n) _ ↦ (Sum.inl e.1, Sum.inl e.2)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)) ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (isImproperEdge_cayleyTreeEquivRawGregTreeZero T e.1 e.2).mpr he
  · rintro ⟨u, v⟩ huv
    obtain ⟨_, huv'⟩ := Finset.mem_filter.mp huv
    rcases u with i | k
    · rcases v with j | l
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isImproperEdge_cayleyTreeEquivRawGregTreeZero T i j).mp huv'⟩, rfl⟩
      · exact Fin.elim0 l
    · exact Fin.elim0 k

/-- `cayleyTreeEquivRawGregTreeZero` preserves `isImproperParent`. -/
theorem isImproperParent_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n)
    (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.isImproperParent (.inl i) ↔ T.isImproperParent i := by
  rw [(cayleyTreeEquivRawGregTreeZero T).1.isImproperParent_iff, T.isImproperParent_iff_beta_ne,
    beta_cayleyTreeEquivRawGregTreeZero T i]
  exact ⟨fun ⟨j, hj, hne⟩ ↦ (Sum.inl.inj hj.symm) ▸ hne, fun hne ↦ ⟨i, rfl, hne⟩⟩

/-- `cayleyTreeEquivRawGregTreeZero` preserves `impp`. -/
theorem impp_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivRawGregTreeZero T).1.impp = T.impp := by
  rw [RawGregTree.impp_eq_ncard_labVert, T.impp_eq_ncard]
  congr 1; ext i; exact isImproperParent_cayleyTreeEquivRawGregTreeZero T i

/-- `cayleyTreeEquivRawGregTreeZero` preserves `degRoot`. -/
theorem degRoot_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivRawGregTreeZero T).1.degRoot = T.degRoot := by
  rw [RawGregTree.degRoot_def, T.degRoot_def, ← cayley_root_eq T]
  change ((cayleyTreeEquivRawGregTreeZero T).1.children (.inl T.root)).card =
    (T.children T.root).card
  rw [children_cayleyTreeEquivRawGregTreeZero, Finset.card_map]

/-- `cayleyTreeEquivRawGregTreeZero` preserves `gap`. -/
theorem gap_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.gap i = (T.gap i).map Sum.inl := by
  let φ : T.graph ≃g (cayleyTreeEquivRawGregTreeZero T).1.graph :=
    { toEquiv := labVertEquivGregVertOfEqZero (cayleyTreeEquivRawGregTreeZero_apply_unl T)
      map_rel_iff' := by intro a b; exact cayleyTreeEquivRawGregTreeZero_apply_adj T a b }
  have hroot : φ T.root = (cayleyTreeEquivRawGregTreeZero T).1.root := by
    rw [RawGregTree.root_eq_inl]; exact congrArg Sum.inl (Subtype.ext T.root_val)
  have hi : (Sum.inl i : GregVert n (cayleyTreeEquivRawGregTreeZero T).1.unl) = φ i := rfl
  have hp := iso_uniquePath T.isTree (cayleyTreeEquivRawGregTreeZero T).1.isTree φ T.root i
  have htw : ∀ l : List (LabVert n),
      (l.map (Sum.inl :
        LabVert n → GregVert n (cayleyTreeEquivRawGregTreeZero T).1.unl)).takeWhile
        (Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true)) =
      (l.takeWhile (fun j ↦ decide (i.1 ≤ j.1))).map Sum.inl := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.takeWhile_cons, Sum.elim_inl]
      by_cases h : decide (i.1 ≤ a.1) = true
      · simp only [h, ↓reduceIte, List.map_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  rw [RawGregTree.gap_def, CayleyTree.gap_def, ← hroot, hi, hp, SimpleGraph.Walk.support_map,
    show (T.isTree.uniquePath T.root i).support.map φ.toHom =
      (T.isTree.uniquePath T.root i).support.map Sum.inl from
      List.map_congr_left fun _ _ ↦ rfl,
    ← List.map_reverse, htw, List.map_reverse]

/-- `cayleyTreeEquivRawGregTreeZero` preserves `gapHead`. -/
theorem gapHead_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.gapHead i = .inl (T.gapHead i) := by
  apply Option.some.inj
  rw [RawGregTree.gapHead_def, CayleyTree.gapHead_def,
    ← List.head?_eq_some_head ((cayleyTreeEquivRawGregTreeZero T).1.gap_ne_nil i),
    gap_cayleyTreeEquivRawGregTreeZero T i, List.head?_map,
    List.head?_eq_some_head (T.gap_ne_nil i)]
  rfl

/-- `cayleyTreeEquivRawGregTreeZero` preserves `isLeading`. -/
theorem isLeading_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivRawGregTreeZero T).1.isLeading i ↔ T.isLeading i := by
  rw [RawGregTree.isLeading_iff, CayleyTree.isLeading_iff,
    gapHead_cayleyTreeEquivRawGregTreeZero T i,
    beta_cayleyTreeEquivRawGregTreeZero T (T.gapHead i)]

/-- `cayleyTreeEquivRawGregTreeZero` preserves `lead`. -/
theorem lead_cayleyTreeEquivRawGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivRawGregTreeZero T).1.lead = T.lead := by
  rw [RawGregTree.lead_eq_ncard, T.lead_eq_ncard]
  congr 1; ext i; exact isLeading_cayleyTreeEquivRawGregTreeZero T i

end CayleyBijection

/-! ### 5. Concrete Figure 1 Witness (`figures/atree.tex`) -/

section Fig1Witness

/-- Root vertex `1` of the Figure 1 Greg tree. -/
def fig1Root : GregVert 9 1 := .inl ⟨1, by decide⟩

/-- Parent map defining the Figure 1 Greg tree (`figures/atree.tex`). -/
def fig1Parent : GregVert 9 1 → GregVert 9 1
  | .inr _ => .inl ⟨7, by decide⟩
  | .inl ⟨i, _⟩ =>
    match i with
    | 4 | 7 => .inl ⟨1, by decide⟩
    | 8 | 2 | 5 => .inl ⟨4, by decide⟩
    | 3 => .inl ⟨5, by decide⟩
    | 9 | 6 => .inr 0
    | _ => .inl ⟨1, by decide⟩

/-- Underlying `SimpleGraph` of the Figure 1 Greg tree. -/
def fig1Graph : SimpleGraph (GregVert 9 1) where
  Adj u v := (u ≠ fig1Root ∧ fig1Parent u = v) ∨ (v ≠ fig1Root ∧ fig1Parent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hp : ∀ x : GregVert 9 1, x ≠ fig1Root → fig1Parent x ≠ x := by decide
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hp u h1 h2⟩

instance instDecidableRelFig1Graph : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u ≠ fig1Root ∧ fig1Parent u = v) ∨ (v ≠ fig1Root ∧ fig1Parent v = u)))

private theorem fig1Parent_iter3 (v : GregVert 9 1) : fig1Parent^[3] v = fig1Root := by
  revert v; decide

private def fig1PathAux :
    (m : ℕ) → (v : GregVert 9 1) → fig1Parent^[m] v = fig1Root → fig1Graph.Walk fig1Root v
  | 0, v, h => by rw [Function.iterate_zero, id_eq] at h; subst h; exact .nil
  | m + 1, v, h =>
    if hv : v = fig1Root then hv ▸ .nil
    else (fig1PathAux m (fig1Parent v) (by simpa [Function.iterate_succ_apply] using h)).concat
      (Or.inr ⟨hv, rfl⟩)

private def fig1Path (v : GregVert 9 1) : fig1Graph.Walk fig1Root v :=
  fig1PathAux 3 v (fig1Parent_iter3 v)

private theorem fig1Path_isPath (v : GregVert 9 1) : (fig1Path v).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]; revert v; decide

private theorem fig1Graph_isTree : fig1Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ⟨(fig1Path u).reverse.append (fig1Path v)⟩⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
    card_gregVert]; decide

private theorem fig1Graph_deg_ge_three (k : Fin 1) :
    3 ≤ (fig1Graph.neighborFinset (.inr k)).card := by fin_cases k; decide

/-- Concrete Greg tree of size `9` with `1` unlabelled vertex from Figure 1
(`figures/atree.tex`). -/
@[reducible] def fig1RawGregTree : RawGregTree 9 :=
  ⟨1, by decide, fig1Graph, by exact fig1Graph_isTree, fun k ↦ by
    rw [fig1Graph.ncard_neighborSet (.inr k)]; exact fig1Graph_deg_ge_three k⟩

@[simp] theorem fig1RawGregTree_unl : fig1RawGregTree.unl = 1 := rfl

private theorem fig1RawGregTree_uniquePath_eq (v : GregVert 9 1) :
    fig1RawGregTree.isTree.uniquePath fig1RawGregTree.root v = fig1Path v := by
  symm; exact fig1RawGregTree.isTree.uniquePath_eq_of_isPath (fig1Path_isPath v)

private theorem fig1RawGregTree_mem_descendants_iff (u v : GregVert 9 1) :
    v ∈ fig1RawGregTree.descendants u ↔ u ∈ (fig1Path v).support := by
  rw [RawGregTree.mem_descendants_iff, fig1RawGregTree.isTree.isAncestor_def,
    fig1RawGregTree_uniquePath_eq v]; rfl

private theorem fig1RawGregTree_labelledDescendants_eq (u : GregVert 9 1) :
    fig1RawGregTree.labelledDescendants u =
      Finset.univ.filter fun i : LabVert 9 ↦ u ∈ (fig1Path (.inl i)).support := by
  ext i
  rw [RawGregTree.mem_labelledDescendants_iff, fig1RawGregTree_mem_descendants_iff,
    Finset.mem_filter]
  simp

private def fig1Beta (u : GregVert 9 1) : ℕ :=
  ((Finset.univ.filter fun i : LabVert 9 ↦ u ∈ (fig1Path (.inl i)).support).min'
    (by rw [← fig1RawGregTree_labelledDescendants_eq]
        exact fig1RawGregTree.labelledDescendants_nonempty u)).1

private theorem fig1RawGregTree_beta_eq (u : GregVert 9 1) :
    fig1RawGregTree.beta u = fig1Beta u := by
  rw [RawGregTree.beta_def, RawGregTree.betaVert]; congr 1; congr 1
  exact fig1RawGregTree_labelledDescendants_eq u

/-- In `fig1RawGregTree`, `β(4) = 2` (`greg.tex:141`). -/
theorem fig1RawGregTree_beta_four : fig1RawGregTree.beta (.inl ⟨4, by decide⟩) = 2 := by
  rw [fig1RawGregTree_beta_eq]; decide

/-- In `fig1RawGregTree`, `β(7) = 6` (`greg.tex:141`). -/
theorem fig1RawGregTree_beta_seven : fig1RawGregTree.beta (.inl ⟨7, by decide⟩) = 6 := by
  rw [fig1RawGregTree_beta_eq]; decide

/-- In `fig1RawGregTree`, `β(u) = 6` (`greg.tex:141`). -/
theorem fig1RawGregTree_beta_inr : fig1RawGregTree.beta (.inr 0) = 6 := by
  rw [fig1RawGregTree_beta_eq]; decide

/-- Root degree of `fig1RawGregTree` is `2` (children `4` and `7`). -/
theorem fig1RawGregTree_degRoot : fig1RawGregTree.degRoot = 2 := by
  rw [fig1RawGregTree.degRoot_eq_ncard_neighborSet, fig1RawGregTree.graph.ncard_neighborSet]
  change (fig1Graph.neighborFinset fig1Root).card = 2; decide

private theorem fig1RawGregTree_parent_eq {v : GregVert 9 1} (hv : v ≠ fig1Root) :
    fig1RawGregTree.parent v = fig1Parent v := by
  have hroot : fig1RawGregTree.root = fig1Root := rfl
  rw [RawGregTree.parent_def, hroot, fig1RawGregTree.isTree.treeParent_eq_iff hv,
    fig1RawGregTree.isTree.isChild_def, fig1RawGregTree.isTree.isAncestor_def,
    show fig1RawGregTree.isTree.uniquePath fig1Root v = fig1Path v from
      fig1RawGregTree_uniquePath_eq v]
  have h : fig1Graph.Adj (fig1Parent v) v ∧ fig1Parent v ∈ (fig1Path v).support := by
    revert v hv; decide
  exact h

/-- The improper edges of `fig1RawGregTree` are `(7, u)`, `(4, 2)`, `(4, 5)`, and `(5, 3)`
(`figures/atree.tex`). -/
theorem fig1RawGregTree_isImproperEdge_iff (u v : GregVert 9 1) :
    fig1RawGregTree.isImproperEdge u v ↔
      (u = .inl ⟨7, by decide⟩ ∧ v = .inr 0) ∨
      (u = .inl ⟨4, by decide⟩ ∧ v = .inl ⟨2, by decide⟩) ∨
      (u = .inl ⟨4, by decide⟩ ∧ v = .inl ⟨5, by decide⟩) ∨
      (u = .inl ⟨5, by decide⟩ ∧ v = .inl ⟨3, by decide⟩) := by
  rw [RawGregTree.isImproperEdge_iff, fig1RawGregTree.isTree.isChild_def,
    fig1RawGregTree.isTree.isAncestor_def, fig1RawGregTree_uniquePath_eq v]
  simp_rw [fig1RawGregTree_beta_eq]
  rcases u with i | k
  · have hex : (∃ j : LabVert 9, (.inl i : GregVert 9 1) = .inl j ∧ fig1Beta v < j.1) ↔
        fig1Beta v < i.1 :=
      ⟨fun ⟨j, hj, hlt⟩ ↦ Sum.inl.inj hj ▸ hlt, fun hlt ↦ ⟨i, rfl, hlt⟩⟩
    have hrhs : ∀ (a : ℕ) (ha : 1 ≤ a ∧ a ≤ 9),
        ((.inl i : GregVert 9 1) = .inl ⟨a, ha⟩) ↔ i.1 = a := fun a ha ↦ by
      simp [Subtype.ext_iff]
    change (fig1Graph.Adj (.inl i) v ∧ (.inl i : GregVert 9 1) ∈ (fig1Path v).support) ∧
      (∃ j : LabVert 9, (.inl i : GregVert 9 1) = .inl j ∧ fig1Beta v < j.1) ↔ _
    rw [hex, hrhs 7 (by decide), hrhs 4 (by decide), hrhs 5 (by decide)]
    clear hex hrhs; revert i v; decide
  · simp

/-- Number of improper edges in `fig1RawGregTree` is `4`: `(7, u)`, `(4, 2)`, `(4, 5)`, `(5, 3)`
(`figures/atree.tex`). -/
theorem fig1RawGregTree_impe : fig1RawGregTree.impe = 4 := by
  rw [fig1RawGregTree.impe_eq_ncard]; classical
  have hset : {v : GregVert 9 1 | v ≠ fig1RawGregTree.root ∧
      ∃ i : LabVert 9, fig1RawGregTree.parent v = .inl i ∧ fig1RawGregTree.beta v < i.1} =
      ↑(Finset.univ.filter fun v : GregVert 9 1 ↦
        v ≠ fig1Root ∧ ∃ i : LabVert 9, fig1Parent v = .inl i ∧ fig1Beta v < i.1) := by
    ext v; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hv, i, hpar, hlt⟩ ↦
        ⟨hv, i, by rwa [← fig1RawGregTree_parent_eq hv], by rwa [← fig1RawGregTree_beta_eq v]⟩,
      fun ⟨hv, i, hpar, hlt⟩ ↦
        ⟨hv, i, by rwa [fig1RawGregTree_parent_eq hv], by rwa [fig1RawGregTree_beta_eq v]⟩⟩
  rw [hset, Set.ncard_coe_finset]; decide

/-- Number of improper parents in `fig1RawGregTree` is `3` (vertices `4`, `5`, `7`). -/
theorem fig1RawGregTree_impp : fig1RawGregTree.impp = 3 := by
  rw [fig1RawGregTree.impp_eq_ncard_labVert]; classical
  have hset : {i : LabVert 9 | fig1RawGregTree.isImproperParent (.inl i)} =
      ↑(Finset.univ.filter fun i : LabVert 9 ↦ fig1Beta (.inl i) ≠ i.1) := by
    ext i; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [fig1RawGregTree.isImproperParent_iff]
    exact ⟨fun ⟨j, hj, hne⟩ ↦ by
        rw [← fig1RawGregTree_beta_eq (.inl i)]; exact (Sum.inl.inj hj.symm) ▸ hne,
      fun hne ↦ by rw [← fig1RawGregTree_beta_eq (.inl i)] at hne; exact ⟨i, rfl, hne⟩⟩
  rw [hset, Set.ncard_coe_finset]; decide

/-- Greater ancestors path of `3` in `fig1RawGregTree`: `(4, 5, 3)` (`greg.tex:230`). -/
theorem fig1RawGregTree_gap_three :
    fig1RawGregTree.gap ⟨3, by decide⟩ =
      [.inl ⟨4, by decide⟩, .inl ⟨5, by decide⟩, .inl ⟨3, by decide⟩] := by
  rw [RawGregTree.gap_def, fig1RawGregTree_uniquePath_eq]; decide

/-- Greater ancestors path of `2` in `fig1RawGregTree`: `(4, 2)` (`greg.tex:230`). -/
theorem fig1RawGregTree_gap_two :
    fig1RawGregTree.gap ⟨2, by decide⟩ = [.inl ⟨4, by decide⟩, .inl ⟨2, by decide⟩] := by
  rw [RawGregTree.gap_def, fig1RawGregTree_uniquePath_eq]; decide

/-- Greater ancestors path of `6` in `fig1RawGregTree`: `(7, u, 6)` (since `u` is unlabelled and
`7 ≥ 6`, contrasting with the inline remark `(6)` in `greg.tex:230`). -/
theorem fig1RawGregTree_gap_six :
    fig1RawGregTree.gap ⟨6, by decide⟩ = [.inl ⟨7, by decide⟩, .inr 0, .inl ⟨6, by decide⟩] := by
  rw [RawGregTree.gap_def, fig1RawGregTree_uniquePath_eq]; decide

/-- Number of leading vertices in `fig1RawGregTree` is `4` (`1, 2, 6, 8`). -/
theorem fig1RawGregTree_lead : fig1RawGregTree.lead = 4 := by
  rw [fig1RawGregTree.lead_eq_ncard]; classical
  let computableGapHead (i : LabVert 9) : GregVert 9 1 :=
    (((fig1Path (.inl i)).support.reverse.takeWhile
      (Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true))).reverse).head
      (by revert i; decide)
  have hgh : ∀ i : LabVert 9, fig1RawGregTree.gapHead i = computableGapHead i := fun i ↦ by
    apply Option.some.inj
    rw [RawGregTree.gapHead_def, ← List.head?_eq_some_head (fig1RawGregTree.gap_ne_nil i),
      RawGregTree.gap_def, fig1RawGregTree_uniquePath_eq, List.head?_eq_some_head]
    rfl
  have hset : {i : LabVert 9 | fig1RawGregTree.isLeading i} =
      ↑(Finset.univ.filter fun i : LabVert 9 ↦ fig1Beta (computableGapHead i) = i.1) := by
    ext i; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [RawGregTree.isLeading_iff, hgh i, ← fig1RawGregTree_beta_eq (computableGapHead i)]
  rw [hset, Set.ncard_coe_finset]; decide

end Fig1Witness

end Papers.arxiv_1905_02083

end
