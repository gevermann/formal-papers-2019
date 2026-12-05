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

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_1905_02083.GregTrees

/-!
# Label-Preserving Isomorphism Quotient of Greg Trees

This module constructs the true isomorphism-class carrier `GregTree n` of Greg trees of size `n`
by quotienting vertex-indexed raw Greg trees (`RawGregTree n`) modulo graph isomorphisms that fix
every labelled vertex `.inl i` (`i ∈ [1..n]`).

Because every unlabelled vertex `k` in a Greg tree is uniquely determined by its lexicographic
pair `(beta (.inr k), dist root (.inr k))` (`RawGregTree.unlKey_injective`), label-fixing graph
isomorphisms between raw Greg trees are unique when they exist (`RawGregTree.iso_unique`), and
every raw Greg tree has trivial label-fixing automorphism group (`RawGregTree.iso_eq_refl`).
Sorting unlabelled vertices by `unlKey` yields a canonical representative `RawGregTree.canonize`
for each isomorphism class, giving an explicit equivalence `gregTreeEquivCanonRaw` and a free
`Equiv.Perm (Fin u)` orbit decomposition `gregTreeProdPermEquivRawGregTree`.

## Main declarations

- `RawGregTree.Iso`, `RawGregTree.instSetoid`, `RawGregTree.isoUnlEquiv`
- `RawGregTree.unlKey`, `RawGregTree.unlKey_injective`, `RawGregTree.iso_unique`,
  `RawGregTree.iso_eq_refl`
- `RawGregTree.permUnl`, `RawGregTree.canonize`, `RawGregTree.iso_iff_canonize_eq`
- `GregTree`, `GregTree.mk`, `gregTreeEquivCanonRaw`, `gregTreeProdPermEquivRawGregTree`,
  `instFintypeGregTree`, `instUniqueGregTreeOne`, `instUniqueGregTreeTwo`
- `GregTree.unl`, `GregTree.degRoot`, `GregTree.impe`, `GregTree.impp`, `GregTree.lead`,
  `GregTree.betaLabelled`, `GregTree.isImproperParentLabelled`, `GregTree.isLeading`,
  `GregTree.labelledDegree`
- `GregTree.one_le_degRoot`, `GregTree.degRoot_add_one_le_lead`
- `cayleyTreeEquivGregTreeZero`, `fig1GregTree`

## Source correspondence

- `greg.tex` (Section 2, Preliminaries):
  - Unlabelled vertex indistinguishability in Greg trees (Definition 2.1, `greg.tex:117-123`):
    `RawGregTree.Iso`, `GregTree`, `gregTreeEquivCanonRaw`, `gregTreeProdPermEquivRawGregTree`.
  - Figure 1 (`figures/atree.tex`): `fig1GregTree`.
  - Rooted tree statistics (Definitions 2.2, 2.4, 2.9–2.10, `greg.tex:137-141, 168-171, 226-236`):
    `GregTree.betaLabelled`, `GregTree.impe`, `GregTree.impp`, `GregTree.degRoot`,
    `GregTree.isLeading`, `GregTree.lead`, `GregTree.isImproperParentLabelled_iff`,
    `GregTree.not_isImproperParentLabelled_of_isLeading`.

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Label-Fixing Graph Isomorphisms and Statistic Invariance -/

section RawGregTreeIso

namespace RawGregTree

/-- Label-preserving graph isomorphism between two raw Greg trees of size `n`. -/
def Iso {n : ℕ} (T₁ T₂ : RawGregTree n) : Prop :=
  ∃ e : T₁.graph ≃g T₂.graph, ∀ i : LabVert n, e (.inl i) = .inl i

/-- Characterization of `RawGregTree.Iso`. -/
theorem iso_iff {n : ℕ} (T₁ T₂ : RawGregTree n) :
    T₁.Iso T₂ ↔ ∃ e : T₁.graph ≃g T₂.graph, ∀ i : LabVert n, e (.inl i) = .inl i := by rfl

/-- Reflexivity of `RawGregTree.Iso`. -/
theorem Iso.refl {n : ℕ} (T : RawGregTree n) : T.Iso T :=
  ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩

/-- Symmetry of `RawGregTree.Iso`. -/
theorem Iso.symm {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) : T₂.Iso T₁ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i ↦ e.symm_apply_eq.mpr (he i).symm⟩

/-- Transitivity of `RawGregTree.Iso`. -/
theorem Iso.trans {n : ℕ} {T₁ T₂ T₃ : RawGregTree n} (h₁₂ : T₁.Iso T₂) (h₂₃ : T₂.Iso T₃) :
    T₁.Iso T₃ := by
  obtain ⟨e₁, he₁⟩ := h₁₂
  obtain ⟨e₂, he₂⟩ := h₂₃
  exact ⟨e₁.trans e₂, fun i ↦ by simp [he₁ i, he₂ i]⟩

/-- `RawGregTree.Iso` is an equivalence relation on `RawGregTree n`. -/
theorem iso_equivalence (n : ℕ) : Equivalence (@RawGregTree.Iso n) :=
  ⟨Iso.refl, Iso.symm, Iso.trans⟩

/-- Canonical setoid on `RawGregTree n` modulo label-preserving graph isomorphism. -/
instance instSetoid (n : ℕ) : Setoid (RawGregTree n) where
  r := Iso
  iseqv := iso_equivalence n

private def unlMapOfEquiv {n u₁ u₂ : ℕ} (e : GregVert n u₁ ≃ GregVert n u₂)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (k : Fin u₁) : Fin u₂ :=
  match h : e (.inr k) with
  | .inr k' => k'
  | .inl i => False.elim (Sum.inr_ne_inl (e.injective (h.trans (he i).symm)))

private theorem map_inr_eq_unlMapOfEquiv {n u₁ u₂ : ℕ} (e : GregVert n u₁ ≃ GregVert n u₂)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (k : Fin u₁) :
    e (.inr k) = .inr (unlMapOfEquiv e he k) := by
  dsimp only [unlMapOfEquiv]
  split
  · rename_i k' h; exact h
  · rename_i i h; exact False.elim (Sum.inr_ne_inl (e.injective (h.trans (he i).symm)))

/-- Bijection between unlabelled vertex index sets induced by a label-fixing isomorphism. -/
def isoUnlEquiv {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) : Fin T₁.unl ≃ Fin T₂.unl where
  toFun := unlMapOfEquiv e.toEquiv he
  invFun := unlMapOfEquiv e.symm.toEquiv (fun i ↦ e.symm_apply_eq.mpr (he i).symm)
  left_inv k := Sum.inr.inj <| by
    rw [← map_inr_eq_unlMapOfEquiv, ← map_inr_eq_unlMapOfEquiv]
    exact e.symm_apply_apply (.inr k)
  right_inv k := Sum.inr.inj <| by
    rw [← map_inr_eq_unlMapOfEquiv, ← map_inr_eq_unlMapOfEquiv]
    exact e.apply_symm_apply (.inr k)

@[simp] theorem map_inr_eq_inr_isoUnlEquiv {n : ℕ} {T₁ T₂ : RawGregTree n}
    (e : T₁.graph ≃g T₂.graph) (he : ∀ i : LabVert n, e (.inl i) = .inl i) (k : Fin T₁.unl) :
    e (.inr k) = .inr (T₁.isoUnlEquiv e he k) :=
  map_inr_eq_unlMapOfEquiv e.toEquiv he k

/-- Any label-fixing isomorphism preserves the unlabelled vertex count `unl`. -/
theorem iso_unl_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) : T₁.unl = T₂.unl := by
  simpa using Fintype.card_congr (T₁.isoUnlEquiv e he)

/-- Isomorphic raw Greg trees have equal unlabelled vertex counts. -/
theorem Iso.unl_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) : T₁.unl = T₂.unl := by
  obtain ⟨e, he⟩ := h; exact iso_unl_eq e he

/-- A label-fixing isomorphism maps the root of `T₁` to the root of `T₂`. -/
theorem iso_root_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) : e T₁.root = T₂.root := by
  rw [T₁.root_eq_inl, T₂.root_eq_inl, he]

/-- A graph isomorphism between raw Greg trees commutes with `uniquePath`. -/
theorem iso_uniquePath {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (u v : GregVert n T₁.unl) :
    T₂.isTree.uniquePath (e u) (e v) = (T₁.isTree.uniquePath u v).map e.toHom := by
  symm
  exact T₂.isTree.uniquePath_eq_of_isPath ((T₁.isTree.uniquePath_isPath u v).map e.injective)

/-- A label-fixing isomorphism maps root-to-`v` geodesic supports by `List.map e`. -/
theorem iso_support_uniquePath_root {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    (T₂.isTree.uniquePath T₂.root (e v)).support =
      (T₁.isTree.uniquePath T₁.root v).support.map e := by
  rw [← iso_root_eq e he, iso_uniquePath e T₁.root v, SimpleGraph.Walk.support_map]
  rfl

/-- A label-fixing isomorphism preserves `IsAncestor` relative to `root`. -/
theorem iso_isAncestor_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (u v : GregVert n T₁.unl) :
    T₂.isTree.IsAncestor T₂.root (e u) (e v) ↔ T₁.isTree.IsAncestor T₁.root u v := by
  rw [T₂.isTree.isAncestor_def, T₁.isTree.isAncestor_def, iso_support_uniquePath_root e he v,
    List.mem_map_of_injective e.injective]

/-- A label-fixing isomorphism preserves `IsChild` relative to `root`. -/
theorem iso_isChild_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (u v : GregVert n T₁.unl) :
    T₂.isTree.IsChild T₂.root (e u) (e v) ↔ T₁.isTree.IsChild T₁.root u v := by
  rw [T₂.isTree.isChild_def, T₁.isTree.isChild_def, e.map_rel_iff, iso_isAncestor_iff e he u v]

/-- A label-fixing isomorphism commutes with `parent`. -/
theorem iso_parent_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.parent (e v) = e (T₁.parent v) := by
  by_cases hv : v = T₁.root
  · subst hv; rw [iso_root_eq e he, T₁.parent_root, T₂.parent_root, iso_root_eq e he]
  · have hev : e v ≠ T₂.root := fun h ↦ hv (e.injective (h.trans (iso_root_eq e he).symm))
    rw [T₂.parent_def, T₂.isTree.treeParent_eq_iff hev, iso_isChild_iff e he, T₁.parent_def]
    exact T₁.isTree.isChild_treeParent hv

/-- A label-fixing isomorphism maps `children` finsets by `e`. -/
theorem iso_children_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.children (e v) = (T₁.children v).map e.toEquiv.toEmbedding := by
  ext w
  rw [mem_children_iff, Finset.mem_map]
  refine ⟨fun hw ↦ ⟨e.symm w, (mem_children_iff T₁).mpr
      ((iso_isChild_iff e he v (e.symm w)).mp (by simpa using hw)), e.apply_symm_apply w⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact (iso_isChild_iff e he v u).mpr ((mem_children_iff T₁).mp hu)

/-- A label-fixing isomorphism maps `descendants` finsets by `e`. -/
theorem iso_descendants_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.descendants (e v) = (T₁.descendants v).map e.toEquiv.toEmbedding := by
  ext w
  rw [mem_descendants_iff, Finset.mem_map]
  refine ⟨fun hw ↦ ⟨e.symm w, (mem_descendants_iff T₁).mpr
      ((iso_isAncestor_iff e he v (e.symm w)).mp (by simpa using hw)), e.apply_symm_apply w⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact (iso_isAncestor_iff e he v u).mpr ((mem_descendants_iff T₁).mp hu)

/-- A label-fixing isomorphism preserves `labelledDescendants` identically. -/
theorem iso_labelledDescendants_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.labelledDescendants (e v) = T₁.labelledDescendants v := by
  ext i
  rw [mem_labelledDescendants_iff, mem_labelledDescendants_iff, mem_descendants_iff,
    mem_descendants_iff, ← he i, iso_isAncestor_iff e he]

/-- A label-fixing isomorphism preserves `beta`. -/
theorem iso_beta_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.beta (e v) = T₁.beta v := by
  refine le_antisymm ?_ ?_
  · refine T₂.beta_le_of_mem_descendants ((T₂.mem_labelledDescendants_iff).mp ?_)
    rw [iso_labelledDescendants_eq e he v]
    exact T₁.betaVert_mem_labelledDescendants v
  · refine T₁.beta_le_of_mem_descendants ((T₁.mem_labelledDescendants_iff).mp ?_)
    rw [← iso_labelledDescendants_eq e he v]
    exact T₂.betaVert_mem_labelledDescendants (e v)

/-- A label-fixing isomorphism preserves `betaVert`. -/
theorem iso_betaVert_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.betaVert (e v) = T₁.betaVert v :=
  Subtype.ext (by rw [← T₂.beta_def, ← T₁.beta_def, iso_beta_eq e he v])

/-- A label-fixing isomorphism preserves root distance `graph.dist root`. -/
theorem iso_dist_root_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.graph.dist T₂.root (e v) = T₁.graph.dist T₁.root v := by
  rw [← iso_root_eq e he, e.dist_eq]

/-- A label-fixing isomorphism preserves `isImproperEdge`. -/
theorem iso_isImproperEdge_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (u v : GregVert n T₁.unl) :
    T₂.isImproperEdge (e u) (e v) ↔ T₁.isImproperEdge u v := by
  rw [isImproperEdge_iff, isImproperEdge_iff, iso_isChild_iff e he u v, iso_beta_eq e he v]
  refine and_congr_right fun _ ↦ ⟨fun ⟨i, hi, hlt⟩ ↦ ⟨i, ?_, hlt⟩, fun ⟨i, hi, hlt⟩ ↦ ⟨i, ?_, hlt⟩⟩
  · exact e.injective (hi.trans (he i).symm)
  · rw [hi, he i]

/-- A label-fixing isomorphism preserves `isImproperParent`. -/
theorem iso_isImproperParent_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (v : GregVert n T₁.unl) :
    T₂.isImproperParent (e v) ↔ T₁.isImproperParent v := by
  rw [isImproperParent_iff, isImproperParent_iff, iso_beta_eq e he v]
  refine ⟨fun ⟨i, hi, hne⟩ ↦ ⟨i, e.injective (hi.trans (he i).symm), hne⟩,
    fun ⟨i, hi, hne⟩ ↦ ⟨i, by rw [hi, he i], hne⟩⟩

private theorem takeWhile_map_congr {α β : Type*} (f : α → β) (p₁ : α → Bool) (p₂ : β → Bool)
    (hp : ∀ x, p₂ (f x) = p₁ x) :
    ∀ l : List α, (l.map f).takeWhile p₂ = (l.takeWhile p₁).map f
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.takeWhile_cons, hp a]
    cases p₁ a <;> simp [takeWhile_map_congr f p₁ p₂ hp l]

/-- A label-fixing isomorphism maps `gap i` by `List.map e`. -/
theorem iso_gap_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (i : LabVert n) :
    T₂.gap i = (T₁.gap i).map e := by
  have hp : ∀ v : GregVert n T₁.unl,
      Sum.elim (fun j : LabVert n ↦ decide (i.1 ≤ j.1)) (fun _ : Fin T₂.unl ↦ true) (e v) =
        Sum.elim (fun j : LabVert n ↦ decide (i.1 ≤ j.1)) (fun _ : Fin T₁.unl ↦ true) v := by
    rintro (j | k)
    · rw [he j]; rfl
    · rw [map_inr_eq_inr_isoUnlEquiv e he k]; rfl
  rw [T₂.gap_def, T₁.gap_def, ← he i, iso_support_uniquePath_root e he (.inl i),
    ← List.map_reverse, takeWhile_map_congr e _ _ hp, List.map_reverse]

/-- A label-fixing isomorphism commutes with `gapHead`. -/
theorem iso_gapHead_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (i : LabVert n) :
    T₂.gapHead i = e (T₁.gapHead i) := by
  apply Option.some.inj
  rw [gapHead_def, gapHead_def, ← List.head?_eq_some_head (T₂.gap_ne_nil i), iso_gap_eq e he i,
    List.head?_map, List.head?_eq_some_head (T₁.gap_ne_nil i)]
  rfl

/-- A label-fixing isomorphism preserves `isLeading`. -/
theorem iso_isLeading_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (i : LabVert n) :
    T₂.isLeading i ↔ T₁.isLeading i := by
  rw [isLeading_iff, isLeading_iff, iso_gapHead_eq e he i, iso_beta_eq e he (T₁.gapHead i)]

/-- Any graph isomorphism preserves neighbor-set cardinalities. -/
theorem iso_ncard_neighborSet_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (v : GregVert n T₁.unl) :
    (T₂.graph.neighborSet (e v)).ncard = (T₁.graph.neighborSet v).ncard := by
  have hset : T₂.graph.neighborSet (e v) = e '' T₁.graph.neighborSet v := by
    ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    exact ⟨fun h ↦ ⟨e.symm w, e.map_rel_iff.mp (by rwa [e.apply_symm_apply]), e.apply_symm_apply w⟩,
      by rintro ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr hu⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective]

/-- Isomorphic raw Greg trees have equal `degRoot`. -/
theorem Iso.degRoot_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) :
    T₁.degRoot = T₂.degRoot := by
  obtain ⟨e, he⟩ := h
  rw [T₁.degRoot_def, T₂.degRoot_def, ← iso_root_eq e he, iso_children_eq e he T₁.root,
    Finset.card_map]

/-- Isomorphic raw Greg trees have equal `impe`. -/
theorem Iso.impe_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) : T₁.impe = T₂.impe := by
  obtain ⟨e, he⟩ := h
  classical
  rw [T₁.impe_eq_ncard_pairs, T₂.impe_eq_ncard_pairs]
  have hset : {p : GregVert n T₂.unl × GregVert n T₂.unl | T₂.isImproperEdge p.1 p.2} =
      Prod.map e e '' {p : GregVert n T₁.unl × GregVert n T₁.unl | T₁.isImproperEdge p.1 p.2} := by
    ext ⟨u₂, v₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    refine ⟨fun huv ↦ ⟨e.symm u₂, e.symm v₂, ?_, e.apply_symm_apply u₂, e.apply_symm_apply v₂⟩,
      by rintro ⟨u₁, v₁, huv, rfl, rfl⟩; exact (iso_isImproperEdge_iff e he u₁ v₁).mpr huv⟩
    exact (iso_isImproperEdge_iff e he (e.symm u₂) (e.symm v₂)).mp (by simpa using huv)
  rw [hset, Set.ncard_image_of_injective _ (e.injective.prodMap e.injective)]

/-- Isomorphic raw Greg trees have equal `impp`. -/
theorem Iso.impp_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) : T₁.impp = T₂.impp := by
  obtain ⟨e, he⟩ := h
  rw [T₁.impp_eq_ncard_labVert, T₂.impp_eq_ncard_labVert]
  congr 1; ext i
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← iso_isImproperParent_iff e he (.inl i), he i]

/-- Isomorphic raw Greg trees have equal `lead`. -/
theorem Iso.lead_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) : T₁.lead = T₂.lead := by
  obtain ⟨e, he⟩ := h
  rw [T₁.lead_eq_ncard, T₂.lead_eq_ncard]
  congr 1; ext i; exact (iso_isLeading_iff e he i).symm

/-- Isomorphic raw Greg trees have equal `beta` on every labelled vertex. -/
theorem Iso.beta_inl_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) (i : LabVert n) :
    T₁.beta (.inl i) = T₂.beta (.inl i) := by
  obtain ⟨e, he⟩ := h; rw [← iso_beta_eq e he (.inl i), he i]

/-- Isomorphic raw Greg trees agree on `isImproperParent` at every labelled vertex. -/
theorem Iso.isImproperParent_inl_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂)
    (i : LabVert n) : T₁.isImproperParent (.inl i) ↔ T₂.isImproperParent (.inl i) := by
  obtain ⟨e, he⟩ := h; rw [← iso_isImproperParent_iff e he (.inl i), he i]

/-- Isomorphic raw Greg trees agree on `isLeading` at every labelled vertex. -/
theorem Iso.isLeading_iff {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂) (i : LabVert n) :
    T₁.isLeading i ↔ T₂.isLeading i := by
  obtain ⟨e, he⟩ := h; exact (iso_isLeading_iff e he i).symm

/-- Isomorphic raw Greg trees agree on labelled vertex degrees. -/
theorem Iso.ncard_neighborSet_inl_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂)
    (i : LabVert n) :
    (T₁.graph.neighborSet (.inl i)).ncard = (T₂.graph.neighborSet (.inl i)).ncard := by
  obtain ⟨e, he⟩ := h; rw [← iso_ncard_neighborSet_eq e (.inl i), he i]

end RawGregTree

/-- Definitional characterization of `RawGregTree.Iso`. -/
theorem rawGregTree_iso_def {n : ℕ} (T₁ T₂ : RawGregTree n) :
    T₁.Iso T₂ ↔ ∃ e : T₁.graph ≃g T₂.graph, ∀ i : LabVert n, e (.inl i) = .inl i := by rfl

end RawGregTreeIso

/-! ### 2. Canonical `(beta, dist)` Key, Rigidity, and Canonicalization -/

section Canonicalization

namespace RawGregTree

/-- Lexicographic `(beta, dist)` key uniquely identifying unlabelled vertices of `T`. -/
noncomputable def unlKey {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) : ℕ ×ₗ ℕ :=
  toLex (T.beta (.inr k), T.graph.dist T.root (.inr k))

/-- Definitional characterization of `RawGregTree.unlKey`. -/
theorem unlKey_def {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) :
    T.unlKey k = toLex (T.beta (.inr k), T.graph.dist T.root (.inr k)) := by rfl

@[simp, grind =] theorem ofLex_unlKey {n : ℕ} (T : RawGregTree n) (k : Fin T.unl) :
    ofLex (T.unlKey k) = (T.beta (.inr k), T.graph.dist T.root (.inr k)) := by rfl

/-- Unlabelled vertices of a raw Greg tree have pairwise distinct `(beta, dist)` keys. -/
theorem unlKey_injective {n : ℕ} (T : RawGregTree n) : Function.Injective T.unlKey := by
  intro k₁ k₂ hkey
  have hpair : (T.beta (.inr k₁), T.graph.dist T.root (.inr k₁)) =
      (T.beta (.inr k₂), T.graph.dist T.root (.inr k₂)) := congrArg ofLex hkey
  obtain ⟨hbeta, hdist⟩ := Prod.mk.inj hpair
  have hbv : T.betaVert (.inr k₁) = T.betaVert (.inr k₂) := Subtype.ext hbeta
  let x : GregVert n T.unl := .inl (T.betaVert (.inr k₁))
  have hk₁ : (.inr k₁ : GregVert n T.unl) ∈ (T.isTree.uniquePath T.root x).support :=
    (T.isTree.isAncestor_def _ _ _).mp
      ((T.mem_descendants_iff).mp (T.inl_betaVert_mem_descendants (.inr k₁)))
  have hk₂ : (.inr k₂ : GregVert n T.unl) ∈ (T.isTree.uniquePath T.root x).support := by
    have hmem := (T.mem_descendants_iff).mp (T.inl_betaVert_mem_descendants (.inr k₂))
    rw [← hbv] at hmem
    exact (T.isTree.isAncestor_def _ _ _).mp hmem
  have happ := congrArg SimpleGraph.Walk.support (T.isTree.uniquePath_append_of_mem_support hk₁)
  rw [SimpleGraph.Walk.support_append] at happ
  have hk₂_split : (.inr k₂ : GregVert n T.unl) ∈ (T.isTree.uniquePath T.root (.inr k₁)).support ∨
      (.inr k₂ : GregVert n T.unl) ∈ (T.isTree.uniquePath (.inr k₁) x).support.tail :=
    List.mem_append.mp (happ.symm ▸ hk₂)
  by_contra hne
  have hne' : (.inr k₁ : GregVert n T.unl) ≠ .inr k₂ := fun h ↦ hne (Sum.inr.inj h)
  rcases hk₂_split with hanc₂ | htail
  · have hlt := T.isTree.vertexLength_lt_of_isAncestor_ne
      ((T.isTree.isAncestor_def _ _ _).mpr hanc₂) hne'.symm
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
    omega
  · have hd₁ := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hk₁
    have hd₂ := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hk₂
    have hd₁₂ := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support (List.mem_of_mem_tail htail)
    have hanc₁ : T.isTree.IsAncestor T.root (.inr k₁) (.inr k₂) :=
      T.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    have hlt := T.isTree.vertexLength_lt_of_isAncestor_ne hanc₁ hne'
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
    omega

/-- A label-fixing isomorphism transports `unlKey` along `isoUnlEquiv`. -/
theorem iso_unlKey_eq {n : ℕ} {T₁ T₂ : RawGregTree n} (e : T₁.graph ≃g T₂.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) (k : Fin T₁.unl) :
    T₂.unlKey (T₁.isoUnlEquiv e he k) = T₁.unlKey k := by
  apply ofLex.injective
  simp only [ofLex_unlKey, Prod.mk.injEq]
  rw [← map_inr_eq_inr_isoUnlEquiv e he k, iso_beta_eq e he (.inr k),
    iso_dist_root_eq e he (.inr k)]
  exact ⟨rfl, rfl⟩

/-- Label-fixing graph isomorphisms between raw Greg trees are unique when they exist. -/
theorem iso_unique {n : ℕ} {T₁ T₂ : RawGregTree n} (e₁ e₂ : T₁.graph ≃g T₂.graph)
    (he₁ : ∀ i : LabVert n, e₁ (.inl i) = .inl i)
    (he₂ : ∀ i : LabVert n, e₂ (.inl i) = .inl i) : e₁ = e₂ := by
  ext v
  rcases v with i | k
  · rw [he₁ i, he₂ i]
  · rw [map_inr_eq_inr_isoUnlEquiv e₁ he₁ k, map_inr_eq_inr_isoUnlEquiv e₂ he₂ k]
    congr 1
    exact T₂.unlKey_injective ((iso_unlKey_eq e₁ he₁ k).trans (iso_unlKey_eq e₂ he₂ k).symm)

/-- Rigidity of Greg trees: every label-fixing graph automorphism of `T` is
`SimpleGraph.Iso.refl`. -/
theorem iso_eq_refl {n : ℕ} (T : RawGregTree n) (e : T.graph ≃g T.graph)
    (he : ∀ i : LabVert n, e (.inl i) = .inl i) : e = SimpleGraph.Iso.refl :=
  iso_unique e SimpleGraph.Iso.refl he (fun _ ↦ rfl)

/-- Reindex the unlabelled vertices of `T` along `σ : Equiv.Perm (Fin T.unl)` via `comap`. -/
@[expose] def permUnl {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl)) : RawGregTree n where
  unl := T.unl
  unl_le := T.unl_le
  graph := T.graph.comap (Equiv.sumCongr (Equiv.refl (LabVert n)) σ)
  isTree := (SimpleGraph.Iso.comap (Equiv.sumCongr (Equiv.refl (LabVert n)) σ)
    T.graph).isTree_iff.mpr T.isTree
  deg_ge_three k := by
    let φ := Equiv.sumCongr (Equiv.refl (LabVert n)) σ
    let e := SimpleGraph.Iso.comap φ T.graph
    have hset : T.graph.neighborSet (.inr (σ k)) =
        e '' (T.graph.comap φ).neighborSet (.inr k) := by
      ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_image, SimpleGraph.comap_adj]
      exact ⟨fun h ↦ ⟨φ.symm w, by simpa [φ] using h, φ.apply_symm_apply w⟩,
        by rintro ⟨u, hu, rfl⟩; exact hu⟩
    have hcard : ((T.graph.comap φ).neighborSet (.inr k)).ncard =
        (T.graph.neighborSet (.inr (σ k))).ncard := by
      rw [hset, Set.ncard_image_of_injective _ e.injective]
    rw [hcard]; exact T.deg_ge_three (σ k)

@[simp] theorem permUnl_unl {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl)) :
    (T.permUnl σ).unl = T.unl := by rfl

@[simp] theorem permUnl_graph {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl)) :
    (T.permUnl σ).graph = T.graph.comap (Equiv.sumCongr (Equiv.refl (LabVert n)) σ) := by rfl

/-- Canonical label-fixing graph isomorphism from `T.permUnl σ` to `T`. -/
def permUnlIso {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl)) :
    (T.permUnl σ).graph ≃g T.graph :=
  SimpleGraph.Iso.comap (Equiv.sumCongr (Equiv.refl (LabVert n)) σ) T.graph

@[simp] theorem permUnlIso_inl {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl))
    (i : LabVert n) : T.permUnlIso σ (.inl i) = .inl i := by rfl

@[simp] theorem permUnlIso_inr {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl))
    (k : Fin T.unl) : T.permUnlIso σ (.inr k) = .inr (σ k) := by rfl

/-- Every `T.permUnl σ` is label-preservingly isomorphic to `T`. -/
theorem iso_permUnl {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl)) :
    T.Iso (T.permUnl σ) :=
  Iso.symm ⟨T.permUnlIso σ, T.permUnlIso_inl σ⟩

@[simp] theorem permUnl_one {n : ℕ} (T : RawGregTree n) : T.permUnl 1 = T := by
  refine ext rfl (heq_of_eq ?_)
  ext u v
  rcases u with i | k <;> rcases v with j | l <;> rfl

theorem permUnl_mul {n : ℕ} (T : RawGregTree n) (σ τ : Equiv.Perm (Fin T.unl)) :
    (T.permUnl σ).permUnl τ = T.permUnl (σ * τ) := by
  refine ext rfl (heq_of_eq ?_)
  ext u v
  rcases u with i | k <;> rcases v with j | l <;> rfl

@[simp] theorem unlKey_permUnl {n : ℕ} (T : RawGregTree n) (σ : Equiv.Perm (Fin T.unl))
    (k : Fin T.unl) : (T.permUnl σ).unlKey k = T.unlKey (σ k) := by
  have heq : (T.permUnl σ).isoUnlEquiv (T.permUnlIso σ) (T.permUnlIso_inl σ) k = σ k :=
    Sum.inr.inj ((map_inr_eq_inr_isoUnlEquiv (T.permUnlIso σ) (T.permUnlIso_inl σ) k).symm.trans
      (T.permUnlIso_inr σ k))
  rw [← iso_unlKey_eq (T.permUnlIso σ) (T.permUnlIso_inl σ) k, heq]

/-- Canonical representative of `T` obtained by sorting unlabelled vertices by `unlKey`. -/
@[expose] noncomputable def canonize {n : ℕ} (T : RawGregTree n) : RawGregTree n :=
  T.permUnl (Tuple.sort T.unlKey)

/-- Definitional characterization of `RawGregTree.canonize`. -/
theorem canonize_def {n : ℕ} (T : RawGregTree n) :
    T.canonize = T.permUnl (Tuple.sort T.unlKey) := by rfl

@[simp, grind =] theorem canonize_unl {n : ℕ} (T : RawGregTree n) :
    T.canonize.unl = T.unl := by rfl

/-- Every raw Greg tree is label-preservingly isomorphic to its canonicalization. -/
theorem iso_canonize {n : ℕ} (T : RawGregTree n) : T.Iso T.canonize :=
  T.iso_permUnl (Tuple.sort T.unlKey)

/-- The canonicalization `T.canonize` has strictly increasing `unlKey`. -/
theorem strictMono_canonize_unlKey {n : ℕ} (T : RawGregTree n) : StrictMono T.canonize.unlKey := by
  have hcomp : T.canonize.unlKey = T.unlKey ∘ Tuple.sort T.unlKey := by
    ext k; exact T.unlKey_permUnl (Tuple.sort T.unlKey) k
  rw [hcomp]
  exact (Tuple.monotone_sort T.unlKey).strictMono_of_injective
    (T.unlKey_injective.comp (Tuple.sort T.unlKey).injective)

/-- A raw Greg tree whose `unlKey` is already strictly increasing equals its canonicalization. -/
theorem canonize_eq_self {n : ℕ} {T : RawGregTree n} (h : StrictMono T.unlKey) :
    T.canonize = T := by
  rw [canonize_def, Tuple.sort_eq_refl_iff_monotone.mpr h.monotone]
  exact T.permUnl_one

/-- Two label-preservingly isomorphic raw Greg trees with strictly increasing `unlKey` are equal. -/
theorem eq_of_iso_of_strictMono {n : ℕ} {T₁ T₂ : RawGregTree n} (h : T₁.Iso T₂)
    (h₁ : StrictMono T₁.unlKey) (h₂ : StrictMono T₂.unlKey) : T₁ = T₂ := by
  obtain ⟨e, he⟩ := h
  have hunl : T₁.unl = T₂.unl := iso_unl_eq e he
  let τ : Equiv.Perm (Fin T₁.unl) :=
    (T₁.isoUnlEquiv e he).trans (Fin.castOrderIso hunl.symm).toEquiv
  have hmono : Monotone τ := fun a b hab ↦ by
    change Fin.cast hunl.symm (T₁.isoUnlEquiv e he a) ≤
      Fin.cast hunl.symm (T₁.isoUnlEquiv e he b)
    rw [Fin.cast_le_cast]
    exact h₂.le_iff_le.mp
      (by rw [iso_unlKey_eq e he a, iso_unlKey_eq e he b]; exact h₁.monotone hab)
  have hτ : τ = 1 := (Equiv.Perm.monotone_iff τ).mp hmono
  have he_eq : ∀ u : GregVert n T₁.unl, e u = Sum.map id (Fin.cast hunl) u := by
    rintro (i | k)
    · exact he i
    · rw [map_inr_eq_inr_isoUnlEquiv e he k]
      congr 1
      have hk : Fin.cast hunl.symm (T₁.isoUnlEquiv e he k) = k :=
        congrFun (congrArg DFunLike.coe hτ) k
      simpa using congrArg (Fin.cast hunl) hk
  refine ext_adj hunl fun u v ↦ ?_
  rw [← he_eq u, ← he_eq v, e.map_rel_iff]

/-- Two raw Greg trees are label-preservingly isomorphic iff they have equal canonicalizations. -/
theorem iso_iff_canonize_eq {n : ℕ} {T₁ T₂ : RawGregTree n} :
    T₁.Iso T₂ ↔ T₁.canonize = T₂.canonize :=
  ⟨fun h ↦ eq_of_iso_of_strictMono (T₁.iso_canonize.symm.trans (h.trans T₂.iso_canonize))
      T₁.strictMono_canonize_unlKey T₂.strictMono_canonize_unlKey,
    fun h ↦ T₁.iso_canonize.trans (h ▸ T₂.iso_canonize.symm)⟩

@[simp] theorem canonize_idem {n : ℕ} (T : RawGregTree n) :
    T.canonize.canonize = T.canonize :=
  canonize_eq_self T.strictMono_canonize_unlKey

end RawGregTree

end Canonicalization

/-! ### 3. Isomorphism Quotient `GregTree n`, Canonical Representatives, and Statistics -/

section GregTreeQuotient

/-- A Greg tree of size `n` rooted at `1`: isomorphism class of raw Greg trees modulo
label-preserving graph isomorphisms. -/
@[expose] def GregTree (n : ℕ) : Type := Quotient (RawGregTree.instSetoid n)

namespace GregTree

/-- Quotient projection from `RawGregTree n` to `GregTree n`. -/
def mk {n : ℕ} (T : RawGregTree n) : GregTree n := Quotient.mk (RawGregTree.instSetoid n) T

/-- Definitional characterization of `GregTree.mk`. -/
theorem mk_def {n : ℕ} (T : RawGregTree n) :
    mk T = Quotient.mk (RawGregTree.instSetoid n) T := by rfl

@[simp, grind =] theorem mk_eq_mk_iff {n : ℕ} {T₁ T₂ : RawGregTree n} :
    mk T₁ = mk T₂ ↔ T₁.Iso T₂ := Quotient.eq

/-- Quotient induction principle for `GregTree n`. -/
@[elab_as_elim] theorem ind {n : ℕ} {motive : GregTree n → Prop}
    (h : ∀ R : RawGregTree n, motive (mk R)) (T : GregTree n) : motive T :=
  Quotient.ind h T

/-- Every `GregTree n` has a raw representative. -/
theorem exists_rep {n : ℕ} (T : GregTree n) : ∃ R : RawGregTree n, mk R = T :=
  Quotient.exists_rep T

/-- Canonical sorted raw representative of a `GregTree n`. -/
noncomputable def toCanonRaw {n : ℕ} (T : GregTree n) :
    {R : RawGregTree n // StrictMono R.unlKey} :=
  Quotient.lift (fun R : RawGregTree n ↦ ⟨R.canonize, R.strictMono_canonize_unlKey⟩)
    (fun _ _ h ↦ Subtype.ext (RawGregTree.iso_iff_canonize_eq.mp h)) T

/-- Definitional characterization of `GregTree.toCanonRaw`. -/
theorem toCanonRaw_def {n : ℕ} (T : GregTree n) :
    T.toCanonRaw =
      Quotient.lift (fun R : RawGregTree n ↦ ⟨R.canonize, R.strictMono_canonize_unlKey⟩)
        (fun _ _ h ↦ Subtype.ext (RawGregTree.iso_iff_canonize_eq.mp h)) T := by rfl

@[simp, grind =] theorem toCanonRaw_mk {n : ℕ} (R : RawGregTree n) :
    (mk R).toCanonRaw = ⟨R.canonize, R.strictMono_canonize_unlKey⟩ := by rfl

@[simp] theorem mk_toCanonRaw {n : ℕ} (T : GregTree n) : mk (T.toCanonRaw).1 = T := by
  induction T using ind with | h R => exact mk_eq_mk_iff.mpr R.iso_canonize.symm

end GregTree

/-- Explicit bijection between `GregTree n` and canonical raw Greg trees with strictly increasing
`unlKey`. -/
noncomputable def gregTreeEquivCanonRaw (n : ℕ) :
    GregTree n ≃ {T : RawGregTree n // StrictMono T.unlKey} where
  toFun := GregTree.toCanonRaw
  invFun R := GregTree.mk R.1
  left_inv := GregTree.mk_toCanonRaw
  right_inv R := Subtype.ext (RawGregTree.canonize_eq_self R.2)

@[simp] theorem gregTreeEquivCanonRaw_apply {n : ℕ} (T : GregTree n) :
    gregTreeEquivCanonRaw n T = T.toCanonRaw := by rfl

@[simp] theorem gregTreeEquivCanonRaw_symm_apply {n : ℕ}
    (R : {T : RawGregTree n // StrictMono T.unlKey}) :
    (gregTreeEquivCanonRaw n).symm R = GregTree.mk R.1 := by rfl

/-- Finite-type instance on `GregTree n` via canonical `(beta, dist)` representatives. -/
noncomputable instance instFintypeGregTree (n : ℕ) : Fintype (GregTree n) := by
  classical
  exact Fintype.ofEquiv {T : RawGregTree n // StrictMono T.unlKey} (gregTreeEquivCanonRaw n).symm

/-- Empty-type instance on `GregTree 0`. -/
instance instIsEmptyGregTreeZero : IsEmpty (GregTree 0) :=
  ⟨GregTree.ind fun R ↦ isEmptyElim R⟩

namespace GregTree

/-- Number of unlabelled vertices of a Greg tree `T`. -/
def unl {n : ℕ} (T : GregTree n) : ℕ :=
  Quotient.lift RawGregTree.unl (fun _ _ h ↦ RawGregTree.Iso.unl_eq h) T

/-- Definitional characterization of `GregTree.unl`. -/
theorem unl_def {n : ℕ} (T : GregTree n) :
    T.unl = Quotient.lift RawGregTree.unl (fun _ _ h ↦ RawGregTree.Iso.unl_eq h) T := by rfl

@[simp, grind =] theorem unl_mk {n : ℕ} (R : RawGregTree n) : (mk R).unl = R.unl := by rfl

/-- Euler bound `T.unl ≤ n - 2` on `GregTree n`. -/
theorem unl_le {n : ℕ} (T : GregTree n) : T.unl ≤ n - 2 := by
  induction T using ind with | h R => exact R.unl_le

/-- Every Greg tree of size `n ≤ 2` has zero unlabelled vertices. -/
theorem unl_eq_zero_of_le_two {n : ℕ} {T : GregTree n} (hn : n ≤ 2) : T.unl = 0 := by
  have h := T.unl_le; omega

/-- Every Greg tree of size `n` satisfies `1 ≤ n`. -/
theorem one_le {n : ℕ} (T : GregTree n) : 1 ≤ n := by
  induction T using ind with | h R => exact R.one_le

/-- Degree of the root `1` in `T`. -/
noncomputable def degRoot {n : ℕ} (T : GregTree n) : ℕ :=
  Quotient.lift RawGregTree.degRoot (fun _ _ h ↦ RawGregTree.Iso.degRoot_eq h) T

/-- Definitional characterization of `GregTree.degRoot`. -/
theorem degRoot_def {n : ℕ} (T : GregTree n) :
    T.degRoot = Quotient.lift RawGregTree.degRoot (fun _ _ h ↦ RawGregTree.Iso.degRoot_eq h) T :=
  by rfl

@[simp, grind =] theorem degRoot_mk {n : ℕ} (R : RawGregTree n) :
    (mk R).degRoot = R.degRoot := by rfl

/-- Number of improper edges in `T`. -/
noncomputable def impe {n : ℕ} (T : GregTree n) : ℕ :=
  Quotient.lift RawGregTree.impe (fun _ _ h ↦ RawGregTree.Iso.impe_eq h) T

/-- Definitional characterization of `GregTree.impe`. -/
theorem impe_def {n : ℕ} (T : GregTree n) :
    T.impe = Quotient.lift RawGregTree.impe (fun _ _ h ↦ RawGregTree.Iso.impe_eq h) T := by rfl

@[simp, grind =] theorem impe_mk {n : ℕ} (R : RawGregTree n) : (mk R).impe = R.impe := by rfl

/-- Number of improper parents in `T`. -/
noncomputable def impp {n : ℕ} (T : GregTree n) : ℕ :=
  Quotient.lift RawGregTree.impp (fun _ _ h ↦ RawGregTree.Iso.impp_eq h) T

/-- Definitional characterization of `GregTree.impp`. -/
theorem impp_def {n : ℕ} (T : GregTree n) :
    T.impp = Quotient.lift RawGregTree.impp (fun _ _ h ↦ RawGregTree.Iso.impp_eq h) T := by rfl

@[simp, grind =] theorem impp_mk {n : ℕ} (R : RawGregTree n) : (mk R).impp = R.impp := by rfl

/-- Number of leading vertices in `T`. -/
noncomputable def lead {n : ℕ} (T : GregTree n) : ℕ :=
  Quotient.lift RawGregTree.lead (fun _ _ h ↦ RawGregTree.Iso.lead_eq h) T

/-- Definitional characterization of `GregTree.lead`. -/
theorem lead_def {n : ℕ} (T : GregTree n) :
    T.lead = Quotient.lift RawGregTree.lead (fun _ _ h ↦ RawGregTree.Iso.lead_eq h) T := by rfl

@[simp, grind =] theorem lead_mk {n : ℕ} (R : RawGregTree n) : (mk R).lead = R.lead := by rfl

/-- Minimum descendant label `β_T(i)` of a labelled vertex `i` in `T`. -/
noncomputable def betaLabelled {n : ℕ} (T : GregTree n) (i : LabVert n) : ℕ :=
  Quotient.lift (fun R : RawGregTree n ↦ R.beta (.inl i))
    (fun _ _ h ↦ RawGregTree.Iso.beta_inl_eq h i) T

/-- Definitional characterization of `GregTree.betaLabelled`. -/
theorem betaLabelled_def {n : ℕ} (T : GregTree n) (i : LabVert n) :
    T.betaLabelled i =
      Quotient.lift (fun R : RawGregTree n ↦ R.beta (.inl i))
        (fun _ _ h ↦ RawGregTree.Iso.beta_inl_eq h i) T := by rfl

@[simp, grind =] theorem betaLabelled_mk {n : ℕ} (R : RawGregTree n) (i : LabVert n) :
    (mk R).betaLabelled i = R.beta (.inl i) := by rfl

theorem betaLabelled_le_self {n : ℕ} (T : GregTree n) (i : LabVert n) :
    T.betaLabelled i ≤ i.1 := by
  induction T using ind with | h R => exact R.beta_le_self i

@[simp, grind =] theorem betaLabelled_root {n : ℕ} (T : GregTree n) :
    T.betaLabelled (rootVert T.one_le) = 1 := by
  induction T using ind with | h R => exact R.beta_root

/-- Predicate that a labelled vertex `i` is an improper parent in `T`. -/
def isImproperParentLabelled {n : ℕ} (T : GregTree n) (i : LabVert n) : Prop :=
  Quotient.lift (fun R : RawGregTree n ↦ R.isImproperParent (.inl i))
    (fun _ _ h ↦ propext (RawGregTree.Iso.isImproperParent_inl_iff h i)) T

/-- Definitional characterization of `GregTree.isImproperParentLabelled`. -/
theorem isImproperParentLabelled_def {n : ℕ} (T : GregTree n) (i : LabVert n) :
    T.isImproperParentLabelled i ↔
      Quotient.lift (fun R : RawGregTree n ↦ R.isImproperParent (.inl i))
        (fun _ _ h ↦ propext (RawGregTree.Iso.isImproperParent_inl_iff h i)) T := by rfl

@[simp, grind =] theorem isImproperParentLabelled_mk {n : ℕ} (R : RawGregTree n) (i : LabVert n) :
    (mk R).isImproperParentLabelled i ↔ R.isImproperParent (.inl i) := by rfl

/-- Improper-parent characterization on `GregTree n`: `i` is an improper parent iff
`T.betaLabelled i ≠ i.1`. -/
theorem isImproperParentLabelled_iff {n : ℕ} (T : GregTree n) (i : LabVert n) :
    T.isImproperParentLabelled i ↔ T.betaLabelled i ≠ i.1 := by
  induction T using ind with | h R =>
    rw [isImproperParentLabelled_mk, betaLabelled_mk, R.isImproperParent_iff]
    exact ⟨fun ⟨j, hj, hne⟩ ↦ Sum.inl.inj hj.symm ▸ hne, fun hne ↦ ⟨i, rfl, hne⟩⟩

/-- `GregTree.impp` equals the number of labelled vertices satisfying `isImproperParentLabelled`. -/
theorem impp_eq_ncard_labVert {n : ℕ} (T : GregTree n) :
    T.impp = {i : LabVert n | T.isImproperParentLabelled i}.ncard := by
  induction T using ind with | h R => exact R.impp_eq_ncard_labVert

/-- Predicate that a labelled vertex `i` is leading in `T`. -/
def isLeading {n : ℕ} (T : GregTree n) (i : LabVert n) : Prop :=
  Quotient.lift (fun R : RawGregTree n ↦ R.isLeading i)
    (fun _ _ h ↦ propext (RawGregTree.Iso.isLeading_iff h i)) T

/-- Definitional characterization of `GregTree.isLeading`. -/
theorem isLeading_def {n : ℕ} (T : GregTree n) (i : LabVert n) :
    T.isLeading i ↔
      Quotient.lift (fun R : RawGregTree n ↦ R.isLeading i)
        (fun _ _ h ↦ propext (RawGregTree.Iso.isLeading_iff h i)) T := by rfl

@[simp, grind =] theorem isLeading_mk {n : ℕ} (R : RawGregTree n) (i : LabVert n) :
    (mk R).isLeading i ↔ R.isLeading i := by rfl

/-- `GregTree.lead` equals the number of leading vertices in `T`. -/
theorem lead_eq_ncard {n : ℕ} (T : GregTree n) :
    T.lead = {i : LabVert n | T.isLeading i}.ncard := by
  induction T using ind with | h R => exact R.lead_eq_ncard

/-- The root vertex `1` is leading in every `GregTree n`. -/
theorem isLeading_root {n : ℕ} (T : GregTree n) : T.isLeading (rootVert T.one_le) := by
  induction T using ind with | h R => exact R.isLeading_root

/-- Vertex `2` (when `2 ≤ n`) is leading in every `GregTree n`. -/
theorem isLeading_two {n : ℕ} (T : GregTree n) (hn : 2 ≤ n) :
    T.isLeading ⟨2, by omega, hn⟩ := by
  induction T using ind with | h R => exact R.isLeading_two hn

/-- Every leading vertex `i` in `T` has `T.betaLabelled i = i.1`. -/
theorem betaLabelled_eq_of_isLeading {n : ℕ} {T : GregTree n} {i : LabVert n}
    (hi : T.isLeading i) : T.betaLabelled i = i.1 := by
  induction T using ind with | h R => exact R.beta_eq_of_isLeading hi

/-- Every leading vertex in `T` is a proper parent. -/
theorem not_isImproperParentLabelled_of_isLeading {n : ℕ} {T : GregTree n} {i : LabVert n}
    (hi : T.isLeading i) : ¬ T.isImproperParentLabelled i := by
  rw [T.isImproperParentLabelled_iff]
  exact fun hne ↦ hne (T.betaLabelled_eq_of_isLeading hi)

/-- Graph degree of a labelled vertex `i` in `T`. -/
noncomputable def labelledDegree {n : ℕ} (T : GregTree n) (i : LabVert n) : ℕ :=
  Quotient.lift (fun R : RawGregTree n ↦ (R.graph.neighborSet (.inl i)).ncard)
    (fun _ _ h ↦ RawGregTree.Iso.ncard_neighborSet_inl_eq h i) T

/-- Definitional characterization of `GregTree.labelledDegree`. -/
theorem labelledDegree_def {n : ℕ} (T : GregTree n) (i : LabVert n) :
    T.labelledDegree i =
      Quotient.lift (fun R : RawGregTree n ↦ (R.graph.neighborSet (.inl i)).ncard)
        (fun _ _ h ↦ RawGregTree.Iso.ncard_neighborSet_inl_eq h i) T := by rfl

@[simp, grind =] theorem labelledDegree_mk {n : ℕ} (R : RawGregTree n) (i : LabVert n) :
    (mk R).labelledDegree i = (R.graph.neighborSet (.inl i)).ncard := by rfl

/-- The degree of root vertex `1` equals `T.degRoot`. -/
theorem labelledDegree_root {n : ℕ} (T : GregTree n) :
    T.labelledDegree (rootVert T.one_le) = T.degRoot := by
  induction T using ind with | h R => exact R.degRoot_eq_ncard_neighborSet.symm

/-- Non-underflow root-degree bound: every Greg tree of size `n ≥ 2` has `1 ≤ T.degRoot`. -/
theorem one_le_degRoot {n : ℕ} (hn : 2 ≤ n) (T : GregTree n) : 1 ≤ T.degRoot := by
  induction T using ind with | h R => exact R.one_le_degRoot hn

/-- Non-underflow leading-vertex bound: every Greg tree satisfies `T.degRoot + 1 ≤ T.lead`. -/
theorem degRoot_add_one_le_lead {n : ℕ} (T : GregTree n) : T.degRoot + 1 ≤ T.lead := by
  induction T using ind with | h R => exact R.degRoot_add_one_le_lead

end GregTree

private def castPerm {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  (Fin.castOrderIso h).toEquiv.symm.trans (σ.trans (Fin.castOrderIso h).toEquiv)

private theorem castPerm_apply {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) (k : Fin b) :
    castPerm h σ k = Fin.cast h (σ (Fin.cast h.symm k)) := rfl

private theorem sort_unlKey_permUnl_of_strictMono {n : ℕ} {C : RawGregTree n}
    (hC : StrictMono C.unlKey) (σ : Equiv.Perm (Fin C.unl)) :
    Tuple.sort (C.permUnl σ).unlKey = σ⁻¹ := by
  let f : Fin C.unl → ℕ ×ₗ ℕ := (C.permUnl σ).unlKey
  have hkey : ∀ k, f k = C.unlKey (σ k) := C.unlKey_permUnl σ
  suffices h : σ⁻¹ = Tuple.sort f from h.symm
  rw [Tuple.eq_sort_iff]
  refine ⟨fun a b hab ↦ ?_, (Tuple.isStable_iff _ _).mpr fun a b hab ↦ ?_⟩
  · simp only [Function.comp_apply, hkey]
    change C.unlKey (σ (σ.symm a)) ≤ C.unlKey (σ (σ.symm b))
    rw [σ.apply_symm_apply, σ.apply_symm_apply]
    exact hC.monotone hab
  · rw [(C.permUnl σ).unlKey_injective hab]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private noncomputable def canonRawProdPermEquivRawGregTree (n u : ℕ) :
    {C : RawGregTree n // StrictMono C.unlKey ∧ C.unl = u} × Equiv.Perm (Fin u) ≃
      {R : RawGregTree n // R.unl = u} where
  toFun p := ⟨p.1.1.permUnl (castPerm p.1.2.2.symm p.2), (p.1.1.permUnl_unl _).trans p.1.2.2⟩
  invFun R := ⟨⟨R.1.canonize, R.1.strictMono_canonize_unlKey, R.1.canonize_unl.trans R.2⟩,
    castPerm R.2 (Tuple.sort R.1.unlKey)⁻¹⟩
  left_inv := by
    rintro ⟨⟨C, hC_mono, rfl⟩, σ⟩
    let σ' : Equiv.Perm (Fin C.unl) := castPerm rfl σ
    have hsort : Tuple.sort (C.permUnl σ').unlKey = σ'⁻¹ :=
      sort_unlKey_permUnl_of_strictMono hC_mono σ'
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (RawGregTree.iso_iff_canonize_eq.mp (C.iso_permUnl σ').symm).trans
        (RawGregTree.canonize_eq_self hC_mono)
    · ext k
      exact congrArg (fun τ : Equiv.Perm (Fin C.unl) ↦ (τ k).1) (inv_eq_iff_eq_inv.mpr hsort)
  right_inv := by
    rintro ⟨R, rfl⟩
    have hm := (Tuple.sort R.unlKey).apply_symm_apply
    refine Subtype.ext (RawGregTree.ext rfl (heq_of_eq ?_))
    ext u v
    match u, v with
    | .inl _, .inl _ => rfl
    | .inl i, .inr l =>
      change R.graph.Adj (.inl i)
        (.inr ((Tuple.sort R.unlKey) ((Tuple.sort R.unlKey).symm ⟨l.1, l.2⟩))) ↔ _
      rw [hm]; rfl
    | .inr k, .inl j =>
      change R.graph.Adj
        (.inr ((Tuple.sort R.unlKey) ((Tuple.sort R.unlKey).symm ⟨k.1, k.2⟩))) (.inl j) ↔ _
      rw [hm]; rfl
    | .inr k, .inr l =>
      change R.graph.Adj
        (.inr ((Tuple.sort R.unlKey) ((Tuple.sort R.unlKey).symm ⟨k.1, k.2⟩)))
        (.inr ((Tuple.sort R.unlKey) ((Tuple.sort R.unlKey).symm ⟨l.1, l.2⟩))) ↔ _
      rw [hm, hm]; rfl

private theorem mk_canonRawProdPermEquivRawGregTree_apply {n u : ℕ}
    (q : {C : RawGregTree n // StrictMono C.unlKey ∧ C.unl = u} × Equiv.Perm (Fin u)) :
    GregTree.mk (canonRawProdPermEquivRawGregTree n u q).1 = GregTree.mk q.1.1 :=
  GregTree.mk_eq_mk_iff.mpr (q.1.1.iso_permUnl _).symm

private noncomputable def gregTreeSubUnlEquivCanonRawSubUnl (n u : ℕ) :
    {T : GregTree n // T.unl = u} ≃ {C : RawGregTree n // StrictMono C.unlKey ∧ C.unl = u} where
  toFun T := ⟨(T.1.toCanonRaw).1, (T.1.toCanonRaw).2, by
    have h := T.2; rw [← T.1.mk_toCanonRaw, GregTree.unl_mk] at h; exact h⟩
  invFun C := ⟨GregTree.mk C.1, by rw [GregTree.unl_mk, C.2.2]⟩
  left_inv T := Subtype.ext T.1.mk_toCanonRaw
  right_inv C := Subtype.ext (RawGregTree.canonize_eq_self C.2.1)

/-- Free `Equiv.Perm (Fin u)` orbit decomposition of raw Greg trees with `u` unlabelled vertices
over isomorphism classes `{T : GregTree n // T.unl = u}`. -/
noncomputable def gregTreeProdPermEquivRawGregTree (n u : ℕ) :
    {T : GregTree n // T.unl = u} × Equiv.Perm (Fin u) ≃ {R : RawGregTree n // R.unl = u} :=
  ((gregTreeSubUnlEquivCanonRawSubUnl n u).prodCongr (Equiv.refl _)).trans
    (canonRawProdPermEquivRawGregTree n u)

@[simp] theorem mk_gregTreeProdPermEquivRawGregTree_apply {n u : ℕ}
    (p : {T : GregTree n // T.unl = u} × Equiv.Perm (Fin u)) :
    GregTree.mk (gregTreeProdPermEquivRawGregTree n u p).1 = p.1.1 := by
  exact (mk_canonRawProdPermEquivRawGregTree_apply _).trans p.1.1.mk_toCanonRaw

end GregTreeQuotient

/-! ### 4. Cayley Embedding, Small-Size Uniqueness, and Figure 1 -/

section CayleyAndFig1

/-- Equivalence between raw Greg trees with `unl = 0` and Greg trees with `unl = 0`. -/
noncomputable def rawGregTreeZeroEquivGregTreeZero {n : ℕ} :
    {R : RawGregTree n // R.unl = 0} ≃ {T : GregTree n // T.unl = 0} where
  toFun R := ⟨GregTree.mk R.1, R.2⟩
  invFun T := ⟨(T.1.toCanonRaw).1, by
    have h := T.2; rw [← T.1.mk_toCanonRaw, GregTree.unl_mk] at h; exact h⟩
  left_inv := by
    rintro ⟨R, hR⟩
    refine Subtype.ext (RawGregTree.canonize_eq_self fun a ↦ Fin.elim0 (hR ▸ a))
  right_inv T := Subtype.ext T.1.mk_toCanonRaw

/-- Explicit bijection between `CayleyTree n` and `{T : GregTree n // T.unl = 0}`. -/
noncomputable def cayleyTreeEquivGregTreeZero {n : ℕ} :
    CayleyTree n ≃ {T : GregTree n // T.unl = 0} :=
  cayleyTreeEquivRawGregTreeZero.trans rawGregTreeZeroEquivGregTreeZero

@[simp] theorem cayleyTreeEquivGregTreeZero_apply_val {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivGregTreeZero T).1 =
      GregTree.mk (cayleyTreeEquivRawGregTreeZero T).1 := by rfl

/-- Every Greg tree in the image of `cayleyTreeEquivGregTreeZero` has `unl = 0`. -/
theorem cayleyTreeEquivGregTreeZero_apply_unl {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivGregTreeZero T).1.unl = 0 := by simp

/-- `cayleyTreeEquivGregTreeZero` preserves `degRoot`. -/
theorem degRoot_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivGregTreeZero T).1.degRoot = T.degRoot := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.degRoot_mk]
  exact degRoot_cayleyTreeEquivRawGregTreeZero T

/-- `cayleyTreeEquivGregTreeZero` preserves `impe`. -/
theorem impe_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivGregTreeZero T).1.impe = T.impe := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.impe_mk]
  exact impe_cayleyTreeEquivRawGregTreeZero T

/-- `cayleyTreeEquivGregTreeZero` preserves `impp`. -/
theorem impp_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivGregTreeZero T).1.impp = T.impp := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.impp_mk]
  exact impp_cayleyTreeEquivRawGregTreeZero T

/-- `cayleyTreeEquivGregTreeZero` preserves `lead`. -/
theorem lead_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivGregTreeZero T).1.lead = T.lead := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.lead_mk]
  exact lead_cayleyTreeEquivRawGregTreeZero T

/-- `cayleyTreeEquivGregTreeZero` preserves `betaLabelled`. -/
theorem betaLabelled_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivGregTreeZero T).1.betaLabelled i = T.beta i := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.betaLabelled_mk]
  exact beta_cayleyTreeEquivRawGregTreeZero T i

/-- `cayleyTreeEquivGregTreeZero` preserves `isImproperParentLabelled`. -/
theorem isImproperParentLabelled_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n)
    (i : LabVert n) :
    (cayleyTreeEquivGregTreeZero T).1.isImproperParentLabelled i ↔ T.isImproperParent i := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.isImproperParentLabelled_mk]
  exact isImproperParent_cayleyTreeEquivRawGregTreeZero T i

/-- `cayleyTreeEquivGregTreeZero` preserves `isLeading`. -/
theorem isLeading_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivGregTreeZero T).1.isLeading i ↔ T.isLeading i := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.isLeading_mk]
  exact isLeading_cayleyTreeEquivRawGregTreeZero T i

/-- `cayleyTreeEquivGregTreeZero` preserves `labelledDegree`. -/
theorem labelledDegree_cayleyTreeEquivGregTreeZero {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    (cayleyTreeEquivGregTreeZero T).1.labelledDegree i = (T.graph.neighborSet i).ncard := by
  rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.labelledDegree_mk]
  have hset : (cayleyTreeEquivRawGregTreeZero T).1.graph.neighborSet (.inl i) =
      Sum.inl '' T.graph.neighborSet i := by
    ext v
    rcases v with j | k
    · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        cayleyTreeEquivRawGregTreeZero_apply_adj]
    · exact Fin.elim0 k
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- For `n ≤ 2`, `CayleyTree n` is bijective with `GregTree n` since `unl = 0` holds universally. -/
noncomputable def cayleyTreeEquivGregTreeOfLeTwo {n : ℕ} (hn : n ≤ 2) :
    CayleyTree n ≃ GregTree n :=
  cayleyTreeEquivGregTreeZero.trans
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, T.unl_eq_zero_of_le_two hn⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of `GregTree 0` is `0`. -/
theorem card_gregTree_zero : Fintype.card (GregTree 0) = 0 := Fintype.card_eq_zero

/-- Cardinality of `GregTree 1` is `1`. -/
theorem card_gregTree_one : Fintype.card (GregTree 1) = 1 := by
  rw [← Fintype.card_congr (cayleyTreeEquivGregTreeOfLeTwo (by decide : 1 ≤ 2)),
    card_cayleyTree 1 le_rfl]
  rfl

/-- Cardinality of `GregTree 2` is `1`. -/
theorem card_gregTree_two : Fintype.card (GregTree 2) = 1 := by
  rw [← Fintype.card_congr (cayleyTreeEquivGregTreeOfLeTwo le_rfl),
    card_cayleyTree 2 (by decide)]
  rfl

/-- `GregTree 1` has a unique inhabitant. -/
noncomputable instance instUniqueGregTreeOne : Unique (GregTree 1) :=
  have hne : Nonempty (GregTree 1) := Fintype.card_pos_iff.mp (by rw [card_gregTree_one]; decide)
  have hsub : Subsingleton (GregTree 1) :=
    Fintype.card_le_one_iff_subsingleton.mp card_gregTree_one.le
  @uniqueOfSubsingleton _ hsub (Classical.choice hne)

/-- `GregTree 2` has a unique inhabitant. -/
noncomputable instance instUniqueGregTreeTwo : Unique (GregTree 2) :=
  have hne : Nonempty (GregTree 2) := Fintype.card_pos_iff.mp (by rw [card_gregTree_two]; decide)
  have hsub : Subsingleton (GregTree 2) :=
    Fintype.card_le_one_iff_subsingleton.mp card_gregTree_two.le
  @uniqueOfSubsingleton _ hsub (Classical.choice hne)

/-- Concrete Greg tree of size `9` with `1` unlabelled vertex from Figure 1 (`figures/atree.tex`),
realized inside the isomorphism quotient `GregTree 9`. -/
def fig1GregTree : GregTree 9 := GregTree.mk fig1RawGregTree

/-- Definitional characterization of `fig1GregTree`. -/
theorem fig1GregTree_def : fig1GregTree = GregTree.mk fig1RawGregTree := by rfl

@[simp] theorem fig1GregTree_unl : fig1GregTree.unl = 1 := by rfl

/-- Root degree of `fig1GregTree` is `2`. -/
theorem fig1GregTree_degRoot : fig1GregTree.degRoot = 2 := by
  rw [fig1GregTree_def, GregTree.degRoot_mk]; exact fig1RawGregTree_degRoot

/-- Number of improper edges in `fig1GregTree` is `4`. -/
theorem fig1GregTree_impe : fig1GregTree.impe = 4 := by
  rw [fig1GregTree_def, GregTree.impe_mk]; exact fig1RawGregTree_impe

/-- Number of improper parents in `fig1GregTree` is `3`. -/
theorem fig1GregTree_impp : fig1GregTree.impp = 3 := by
  rw [fig1GregTree_def, GregTree.impp_mk]; exact fig1RawGregTree_impp

/-- Number of leading vertices in `fig1GregTree` is `4`. -/
theorem fig1GregTree_lead : fig1GregTree.lead = 4 := by
  rw [fig1GregTree_def, GregTree.lead_mk]; exact fig1RawGregTree_lead

/-- Minimum descendant label of `4` in `fig1GregTree` is `2`. -/
theorem fig1GregTree_betaLabelled_four :
    fig1GregTree.betaLabelled ⟨4, by decide⟩ = 2 := by
  rw [fig1GregTree_def, GregTree.betaLabelled_mk]; exact fig1RawGregTree_beta_four

/-- Minimum descendant label of `7` in `fig1GregTree` is `6`. -/
theorem fig1GregTree_betaLabelled_seven :
    fig1GregTree.betaLabelled ⟨7, by decide⟩ = 6 := by
  rw [fig1GregTree_def, GregTree.betaLabelled_mk]; exact fig1RawGregTree_beta_seven

end CayleyAndFig1

end Papers.arxiv_1905_02083

end
