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
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import Mathlib.Data.Finset.Sort

/-!
# Canonical Planar Tree Representation of Cayley Trees

This module constructs the canonical planar tree representation `R(T)` of a Cayley tree `T`,
ordering the children of each vertex in strictly increasing order of `T.beta` (so that every
vertex has zero elder siblings), and proves that this defines a bijection between `CayleyTree n`
and `{t : PlanarTree n // eld t.1 = 0}` preserving root degree (`degRoot = youngRoot`),
improper edges (`impe`), and improper parents (`impp`).

## Main declarations

- `orderedParent`, `planarToCayley`, `cayleyToOrderedTree`
- `cayleyTreeEquivCanonPlanar`: explicit bijection
  `CayleyTree n ≃ {t : PlanarTree n // eld t.1 = 0}`
- `youngRoot_cayleyTreeEquivCanonPlanar`, `impe_cayleyTreeEquivCanonPlanar`,
  `impp_cayleyTreeEquivCanonPlanar`

## Source correspondence

- `greg.tex` (Section 2 and Section 5, Definition 5.3, canonical planar representation of
  Cayley trees `R(T)` and preservation of `deg_1`, `impe`, and `impp`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1905_02083

section CanonicalPlanar

mutual
  /-- Parent lookup inside an `OrderedTree V` (sending the root label to itself). -/
  def orderedParent {V : Type*} [DecidableEq V] : OrderedTree V → V → V
    | .node l cs, x => if x = l then l else orderedParentList l cs x

  /-- Auxiliary parent lookup across a list of child subtrees of `p`. -/
  def orderedParentList {V : Type*} [DecidableEq V] (p : V) : List (OrderedTree V) → V → V
    | [], x => x
    | c :: cs, x => if x = c.label then p
      else if x ∈ c.preOrderLabels then orderedParent c x else orderedParentList p cs x
end

@[simp] theorem orderedParent_node {V : Type*} [DecidableEq V] (l : V) (cs : List (OrderedTree V))
    (x : V) : orderedParent (.node l cs) x = if x = l then l else orderedParentList l cs x := rfl
@[simp] theorem orderedParentList_nil {V : Type*} [DecidableEq V] (p x : V) :
    orderedParentList p [] x = x := rfl
@[simp] theorem orderedParentList_cons {V : Type*} [DecidableEq V] (p : V)
    (c : OrderedTree V) (cs : List (OrderedTree V)) (x : V) :
    orderedParentList p (c :: cs) x = if x = c.label then p
      else if x ∈ c.preOrderLabels then orderedParent c x else orderedParentList p cs x := rfl
@[simp] theorem orderedParent_label {V : Type*} [DecidableEq V] (t : OrderedTree V) :
    orderedParent t t.label = t.label := by cases t; simp

/-- Any source label of a directed edge in `t` belongs to `t.preOrderLabels`. -/
theorem fst_mem_preOrderLabels {V : Type*} :
    ∀ {t : OrderedTree V} {x y : V}, (x, y) ∈ t.directedEdges → x ∈ t.preOrderLabels
  | .node l cs, x, y, he => by
    rcases OrderedTree.mem_directedEdges_iff.mp he with ⟨c, hc, hEq | hec⟩
    · rw [(Prod.mk.inj hEq).1]; exact OrderedTree.label_mem_preOrderLabels_of_mem_children hc
    · exact OrderedTree.mem_preOrderLabels_of_mem_children hc (fst_mem_preOrderLabels hec)

/-- Any target label of a directed edge in `t` belongs to `t.preOrderLabels`. -/
theorem snd_mem_preOrderLabels {V : Type*} :
    ∀ {t : OrderedTree V} {x y : V}, (x, y) ∈ t.directedEdges → y ∈ t.preOrderLabels
  | .node l cs, x, y, he => by
    rcases OrderedTree.mem_directedEdges_iff.mp he with ⟨c, hc, hEq | hec⟩
    · rw [(Prod.mk.inj hEq).2]; exact OrderedTree.label_mem_preOrderLabels _
    · exact OrderedTree.mem_preOrderLabels_of_mem_children hc (snd_mem_preOrderLabels hec)

/-- Distinct-label trees have no self-loops in `directedEdges`. -/
theorem ne_of_mem_directedEdges {V : Type*} :
    ∀ {t : OrderedTree V} (_ : t.IsDistinctLabels) {x y : V}, (x, y) ∈ t.directedEdges → x ≠ y
  | .node l cs, hd, x, y, he => by
    rintro rfl; obtain ⟨hr_not, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rcases OrderedTree.mem_directedEdges_iff.mp he with ⟨c, hc, hEq | hec⟩
    · have hcl : c.label = l := (Prod.mk.inj hEq).1.symm.trans (Prod.mk.inj hEq).2
      exact hr_not c hc (hcl ▸ c.label_mem_preOrderLabels)
    · exact ne_of_mem_directedEdges (hcs_d c hc) hec rfl

/-- Lookup characterization of `orderedParentList` on disjoint child subtrees. -/
theorem orderedParentList_of_mem {V : Type*} [DecidableEq V] {p : V}
    {cs : List (OrderedTree V)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
    {c : OrderedTree V} (hc : c ∈ cs) {x : V} (hx : x ∈ c.preOrderLabels) :
    orderedParentList p cs x = if x = c.label then p else orderedParent c x := by
  induction cs with
  | nil => exact nomatch hc
  | cons d ds ih =>
    rw [orderedParentList_cons]
    rcases List.mem_cons.mp hc with rfl | hds
    · by_cases h1 : x = c.label <;> simp only [h1, hx, ↓reduceIte]
    · have hnot : x ∉ d.preOrderLabels := fun hxd ↦ (List.pairwise_cons.mp hpw).1 c hds hxd hx
      have hne : x ≠ d.label := fun h ↦ hnot (h ▸ d.label_mem_preOrderLabels)
      simp only [hne, hnot, ↓reduceIte]; exact ih (List.pairwise_cons.mp hpw).2 hds

/-- For every non-root vertex `x` in a distinct-label tree `t`, `(x, orderedParent t x)` is a
directed edge of `t`. -/
theorem mem_directedEdges_orderedParent {V : Type*} [DecidableEq V] :
    ∀ {t : OrderedTree V} (_ : t.IsDistinctLabels) {x : V} (_ : x ∈ t.preOrderLabels)
      (_ : x ≠ t.label), (x, orderedParent t x) ∈ t.directedEdges
  | .node l cs, hd, x, hx, hne => by
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rcases OrderedTree.mem_preOrderLabels_node_iff.mp hx with rfl | ⟨c, hc, hxc⟩
    · exact absurd rfl hne
    · have hxl : x ≠ l := hne; rw [orderedParent_node]
      simp only [hxl, ↓reduceIte, orderedParentList_of_mem hpw hc hxc]
      rw [OrderedTree.mem_directedEdges_iff]
      split_ifs with hcl
      · exact ⟨c, hc, Or.inl (Prod.ext hcl rfl)⟩
      · exact ⟨c, hc, Or.inr (mem_directedEdges_orderedParent (hcs_d c hc) hxc hcl)⟩

/-- In a distinct-label tree `t`, every directed edge `(x, y)` satisfies `orderedParent t x = y`. -/
theorem orderedParent_eq_of_mem_directedEdges {V : Type*} [DecidableEq V] :
    ∀ {t : OrderedTree V} (_ : t.IsDistinctLabels) {x y : V} (_ : (x, y) ∈ t.directedEdges),
      orderedParent t x = y
  | .node l cs, hd, x, y, he => by
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rcases OrderedTree.mem_directedEdges_iff.mp he with ⟨c, hc, hxy | hec⟩
    · simp only [OrderedTree.label_node, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      have hne : c.label ≠ y := fun h ↦ hr_not c hc (h ▸ c.label_mem_preOrderLabels)
      rw [orderedParent_node]
      simp only [hne, ↓reduceIte, orderedParentList_of_mem hpw hc c.label_mem_preOrderLabels]
    · have hxc := fst_mem_preOrderLabels hec; have hxl : x ≠ l := fun h ↦ hr_not c hc (h ▸ hxc)
      have hxc_ne : x ≠ c.label := fun h ↦ by
        subst h; rcases c with ⟨r, ds⟩
        have hnr := (OrderedTree.isDistinctLabels_node_iff.mp (hcs_d (.node r ds) hc)).1
        rcases OrderedTree.mem_directedEdges_iff.mp hec with ⟨d, hd', hEq | hed⟩
        · have hrd : r = d.label := (Prod.mk.inj hEq).1
          exact hnr d hd' (hrd ▸ d.label_mem_preOrderLabels)
        · exact hnr d hd' (fst_mem_preOrderLabels hed)
      rw [orderedParent_node]
      simp only [hxl, ↓reduceIte, orderedParentList_of_mem hpw hc hxc, hxc_ne]
      exact orderedParent_eq_of_mem_directedEdges (hcs_d c hc) hec

/-- Iterating `orderedParent t` from any vertex in `t.preOrderLabels` eventually reaches the root
label `t.label`. -/
theorem exists_iterate_orderedParent {V : Type*} [DecidableEq V] :
    ∀ {t : OrderedTree V} (_ : t.IsDistinctLabels) {x : V} (_ : x ∈ t.preOrderLabels),
      ∃ k, (orderedParent t)^[k] x = t.label
  | .node l cs, hd, x, hx => by
    by_cases hxl : x = l
    · exact ⟨0, hxl⟩
    · obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
      rcases OrderedTree.mem_preOrderLabels_node_iff.mp hx with rfl | ⟨c, hc, hxc⟩
      · exact absurd rfl hxl
      · obtain ⟨k, hk⟩ := exists_iterate_orderedParent (hcs_d c hc) hxc
        have hlift : ∀ m z, z ∈ c.preOrderLabels → (orderedParent c)^[m] z = c.label →
            ∃ m', (orderedParent (.node l cs))^[m'] z = c.label := by
          intro m; induction m with
          | zero => intro z _ hz; exact ⟨0, hz⟩
          | succ m ih =>
            intro z hz hm; by_cases hzc : z = c.label
            · exact ⟨0, hzc⟩
            · have hzl : z ≠ l := fun h ↦ hr_not c hc (h ▸ hz)
              have hstep : orderedParent (.node l cs) z = orderedParent c z := by
                rw [orderedParent_node]
                simp only [hzl, ↓reduceIte, orderedParentList_of_mem hpw hc hz, hzc]
              have hz' :=
                snd_mem_preOrderLabels (mem_directedEdges_orderedParent (hcs_d c hc) hz hzc)
              rw [Function.iterate_succ_apply] at hm
              obtain ⟨m', hm'⟩ := ih (orderedParent c z) hz' hm
              exact ⟨m' + 1, by rw [Function.iterate_succ_apply, hstep, hm']⟩
        obtain ⟨m', hm'⟩ := hlift k x hxc hk
        have hcl : c.label ≠ l := fun h ↦ hr_not c hc (h ▸ c.label_mem_preOrderLabels)
        have hcstep : orderedParent (.node l cs) c.label = l := by
          rw [orderedParent_node]
          simp only [hcl, ↓reduceIte, orderedParentList_of_mem hpw hc c.label_mem_preOrderLabels]
        exact ⟨m' + 1, by rw [Function.iterate_succ_apply', hm', hcstep]; rfl⟩

/-- Key-first lexicographic tie-breaker order on `V` for sorting children by `key : V → ℕ`. -/
def keyLe {V : Type*} [LinearOrder V] (key : V → ℕ) (u v : V) : Prop :=
  key u < key v ∨ (key u = key v ∧ u ≤ v)

@[simp, grind =] theorem keyLe_iff {V : Type*} [LinearOrder V] (key : V → ℕ) (u v : V) :
    keyLe key u v ↔ key u < key v ∨ (key u = key v ∧ u ≤ v) := Iff.rfl

instance instDecidableRelKeyLe {V : Type*} [LinearOrder V] (key : V → ℕ) :
    DecidableRel (keyLe key) := fun u v ↦
  inferInstanceAs (Decidable (key u < key v ∨ (key u = key v ∧ u ≤ v)))

instance instTotalKeyLe {V : Type*} [LinearOrder V] (key : V → ℕ) : Std.Total (keyLe key) where
  total u v := by
    rcases lt_trichotomy (key u) (key v) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total u v with huv | hvu
      exacts [Or.inl (Or.inr ⟨h, huv⟩), Or.inr (Or.inr ⟨h.symm, hvu⟩)]
    · exact Or.inr (Or.inl h)

instance instAntisymmKeyLe {V : Type*} [LinearOrder V] (key : V → ℕ) :
    Std.Antisymm (keyLe key) where
  antisymm u v h1 h2 := by
    rcases h1 with h1 | ⟨_, u1⟩ <;> rcases h2 with h2 | ⟨_, u2⟩
    exacts [absurd (lt_trans h1 h2) (lt_irrefl _), by omega, by omega, le_antisymm u1 u2]

instance instIsTransKeyLe {V : Type*} [LinearOrder V] (key : V → ℕ) : IsTrans V (keyLe key) where
  trans u v w h1 h2 := by
    rcases h1 with h1 | ⟨e1, u1⟩ <;> rcases h2 with h2 | ⟨e2, u2⟩
    exacts [Or.inl (lt_trans h1 h2), Or.inl (e2 ▸ h1), Or.inl (e1 ▸ h2),
      Or.inr ⟨e1.trans e2, le_trans u1 u2⟩]

private theorem rootParent_eq_treeParent {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r v : V) : hG.rootParent r v = hG.treeParent r v := by
  rcases eq_or_ne v r with rfl | hne
  · simp
  · rw [hG.rootParent_eq_iff]; refine Or.inr ⟨hne, (hG.adj_treeParent hne).symm, ?_⟩
    have := hG.vertexLength_treeParent_add_one hne
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
    rw [SimpleGraph.dist_comm (u := hG.treeParent r v) (v := r),
      SimpleGraph.dist_comm (u := v) (v := r)]
    omega

/-- Every `PlanarTree n` has `1 ≤ n`. -/
theorem planar_one_le {n : ℕ} (t : PlanarTree n) : 1 ≤ n := by
  rcases t with ⟨t0, hl, _, hv⟩
  have hm : 1 ∈ t0.vertexFinset := hl ▸ t0.label_mem_vertexFinset
  rw [hv, Finset.mem_Icc] at hm; exact hm.2

/-- Parent map induced by a `PlanarTree n`, with proofs that it fixes `1` and reaches `1` from
every vertex in `LabVert n`. -/
noncomputable def planarParentMap {n : ℕ} (t : PlanarTree n) :
    {p : LabVert n → LabVert n //
      p (rootVert (planar_one_le t)) = rootVert (planar_one_le t) ∧
        ∀ v, ∃ k, p^[k] v = rootVert (planar_one_le t)} := by
  rcases t with ⟨t0, hl, hd, hv⟩
  have hmem : ∀ v : LabVert n, v.1 ∈ t0.preOrderLabels := fun v ↦
    OrderedTree.mem_vertexFinset_iff.mp (hv ▸ Finset.mem_Icc.mpr v.2)
  have hp_mem : ∀ v : LabVert n, orderedParent t0 v.1 ∈ Finset.Icc 1 n := fun v ↦ by
    by_cases hvl : v.1 = t0.label
    · rw [hvl, orderedParent_label, ← hv]; exact t0.label_mem_vertexFinset
    · rw [← hv, OrderedTree.mem_vertexFinset_iff]
      exact snd_mem_preOrderLabels (mem_directedEdges_orderedParent hd (hmem v) hvl)
  let p : LabVert n → LabVert n := fun v ↦ ⟨orderedParent t0 v.1, Finset.mem_Icc.mp (hp_mem v)⟩
  refine ⟨p, Subtype.ext (by change orderedParent t0 1 = 1; rw [← hl, orderedParent_label]), ?_⟩
  intro v; obtain ⟨k, hk⟩ := exists_iterate_orderedParent hd (hmem v)
  refine ⟨k, Subtype.ext ?_⟩
  have hiter : ∀ m (u : LabVert n), (p^[m] u).1 = (orderedParent t0)^[m] u.1 := fun m u ↦ by
    induction m generalizing u with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  change (p^[k] v).1 = 1; rw [hiter k v, hk, hl]

/-- Convert a `PlanarTree n` to its underlying `CayleyTree n`. -/
noncomputable def planarToCayley {n : ℕ} (t : PlanarTree n) : CayleyTree n :=
  let pm := planarParentMap t
  ⟨SimpleGraph.graphOfParentMap pm.1, SimpleGraph.isTree_graphOfParentMap pm.2.1 pm.2.2⟩

private theorem planarToCayley_adj_iff {n : ℕ} (t : PlanarTree n) (u v : LabVert n) :
    (planarToCayley t).graph.Adj u v ↔
      (u.1, v.1) ∈ t.1.directedEdges ∨ (v.1, u.1) ∈ t.1.directedEdges := by
  dsimp only [planarToCayley]; rw [SimpleGraph.graphOfParentMap_adj]
  rcases t with ⟨t0, hl, hd, hv⟩
  have hmem : ∀ x : LabVert n, x.1 ∈ t0.preOrderLabels := fun x ↦
    OrderedTree.mem_vertexFinset_iff.mp (hv ▸ Finset.mem_Icc.mpr x.2)
  dsimp only [planarParentMap]
  constructor
  · rintro ⟨hne, h | h⟩
    · have hxu : u.1 ≠ t0.label := fun heq ↦ hne (Subtype.ext <| by
        have h1 := congrArg Subtype.val h
        change orderedParent t0 u.1 = v.1 at h1; rw [heq, orderedParent_label] at h1
        exact h1 ▸ heq)
      exact Or.inl ((congrArg Subtype.val h) ▸ mem_directedEdges_orderedParent hd (hmem u) hxu)
    · have hxv : v.1 ≠ t0.label := fun heq ↦ hne (Subtype.ext <| by
        have h1 := congrArg Subtype.val h
        change orderedParent t0 v.1 = u.1 at h1; rw [heq, orderedParent_label] at h1
        exact (h1 ▸ heq).symm)
      exact Or.inr ((congrArg Subtype.val h) ▸ mem_directedEdges_orderedParent hd (hmem v) hxv)
  · rintro (h | h)
    · exact ⟨fun heq ↦ ne_of_mem_directedEdges hd h (congrArg Subtype.val heq),
        Or.inl (Subtype.ext (orderedParent_eq_of_mem_directedEdges hd h))⟩
    · exact ⟨fun heq ↦ ne_of_mem_directedEdges hd h (congrArg Subtype.val heq).symm,
        Or.inr (Subtype.ext (orderedParent_eq_of_mem_directedEdges hd h))⟩

private theorem planarToCayley_isChild_iff {n : ℕ} (t : PlanarTree n) (u v : LabVert n) :
    (planarToCayley t).isTree.IsChild (planarToCayley t).root u v ↔
      (v.1, u.1) ∈ t.1.directedEdges := by
  let T := planarToCayley t; let pm := planarParentMap t
  have heq : T.isTree.rootParent T.root = pm.1 :=
    congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap T.root).right_inv pm)
  have hpar : ∀ w : LabVert n, (T.parent w).1 = orderedParent t.1 w.1 := fun w ↦ by
    change (T.isTree.treeParent T.root w).1 = orderedParent t.1 w.1
    rw [← rootParent_eq_treeParent T.isTree T.root w]
    have h1 := congrArg (fun f : LabVert n → LabVert n ↦ (f w).1) heq
    dsimp only [pm, planarParentMap] at h1; exact h1
  rcases t with ⟨t0, hl, hd, hv⟩
  have hmem : ∀ w : LabVert n, w.1 ∈ t0.preOrderLabels := fun w ↦
    OrderedTree.mem_vertexFinset_iff.mp (hv ▸ Finset.mem_Icc.mpr w.2)
  constructor
  · intro hc
    have hv_ne : v.1 ≠ t0.label := fun h ↦ hc.ne_root (Subtype.ext (by change v.1 = 1; rw [h, hl]))
    have hval : (T.parent v).1 = u.1 := congrArg Subtype.val
      (T.isTree.isAncestor_treeParent_of_isChild hc)
    rw [hpar v] at hval; exact hval ▸ mem_directedEdges_orderedParent hd (hmem v) hv_ne
  · intro he
    have hv_ne : v ≠ T.root := fun h ↦ by
      have hvl : v.1 = t0.label := by rw [hl]; exact congrArg Subtype.val h
      rcases t0 with ⟨r, cs⟩; have h1 := (OrderedTree.isDistinctLabels_node_iff.mp hd).1
      rcases OrderedTree.mem_directedEdges_iff.mp (hvl ▸ he) with ⟨c, hc, hEq | hec⟩
      · rw [OrderedTree.label_node] at hEq
        exact h1 c hc ((Prod.mk.inj hEq).1 ▸ c.label_mem_preOrderLabels)
      · exact h1 c hc (fst_mem_preOrderLabels hec)
    have hp : T.parent v = u :=
      Subtype.ext (by rw [hpar v]; exact orderedParent_eq_of_mem_directedEdges hd he)
    exact hp ▸ T.isTree.isChild_treeParent hv_ne

/-- Fuel-based canonical `OrderedTree ℕ` conversion from `CayleyTree n`. -/
noncomputable def cayleyToOrderedFuel {n : ℕ} (T : CayleyTree n) :
    ℕ → LabVert n → OrderedTree ℕ
  | 0, v => .node v.1 []
  | k + 1, v => .node v.1 (((T.children v).sort (keyLe T.beta)).map (cayleyToOrderedFuel T k))

/-- Canonical planar tree `R(T)` associated to a Cayley tree `T`. -/
noncomputable def cayleyToOrderedTree {n : ℕ} (T : CayleyTree n) : OrderedTree ℕ :=
  cayleyToOrderedFuel T n T.root

private theorem card_descendants_child_lt {n : ℕ} {T : CayleyTree n} {v c : LabVert n}
    (hc : c ∈ T.children v) : (T.descendants c).card < (T.descendants v).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨T.descendants_subset_of_mem_children hc,
    fun heq ↦ T.notMem_descendants_of_mem_children hc (heq ▸ T.self_mem_descendants v)⟩)

private theorem elderListCount_eq_zero_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ minDesc c₁ < minDesc c₂) : elderListCount cs = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [elderListCount_cons]
    have hnone : ¬ ∃ d ∈ cs, minDesc d < minDesc c := fun ⟨d, hd, hdc⟩ ↦
      lt_asymm ((List.pairwise_cons.mp hpw).1 d hd) hdc
    simp only [hnone, ↓reduceIte, zero_add]; exact ih (List.pairwise_cons.mp hpw).2

private theorem impeListCount_eq_countP_of_pairwise {l : ℕ} {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ minDesc c₁ < minDesc c₂) :
    impeListCount l cs = cs.countP fun c ↦ decide (minDesc c < l) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [impeListCount_cons, List.countP_cons]
    have hall : ∀ d ∈ cs, minDesc c ≤ minDesc d := fun d hd ↦
      le_of_lt ((List.pairwise_cons.mp hpw).1 d hd)
    have hih := ih (List.pairwise_cons.mp hpw).2
    by_cases hcl : minDesc c < l
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hall, hcl⟩ h, hih]; simp [hcl, Nat.add_comm]
    · simp [hcl, hih]

private theorem youngListCount_eq_length_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ minDesc c₁ < minDesc c₂) : youngListCount cs = cs.length := by
  have h1 := youngListCount_add_elderListCount cs
  rw [elderListCount_eq_zero_of_pairwise hpw] at h1; omega

/-- Structural invariants for `cayleyToOrderedFuel`: labels, distinctness, vertices, `minDesc`,
`eld = 0`, directed edges, `impe`, and `impp`. -/
theorem cayleyToOrderedFuel_invariants {n : ℕ} (T : CayleyTree n) :
    ∀ (k : ℕ) (v : LabVert n), (T.descendants v).card ≤ k + 1 →
      let t := cayleyToOrderedFuel T k v
      t.label = v.1 ∧ t.IsDistinctLabels ∧ t.vertexFinset = (T.descendants v).image Subtype.val ∧
      minDesc t = T.beta v ∧ eld t = 0 ∧
      (∀ x y : ℕ, (x, y) ∈ t.directedEdges ↔
        ∃ a b : LabVert n, a.1 = x ∧ b.1 = y ∧ b ∈ T.descendants v ∧
          T.isTree.IsChild T.root b a) ∧
      impe t = ∑ w ∈ T.descendants v,
        ({c ∈ T.children w | T.beta c < w.1} : Finset (LabVert n)).card ∧
      impp t = ({w : LabVert n | w ∈ T.descendants v ∧ T.isImproperParent w}).ncard := by
  intro k; induction k with
  | zero =>
    intro v hk
    have hno_c : T.children v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
      have := card_descendants_child_lt hc
      have := Finset.card_pos.mpr ⟨c, T.self_mem_descendants c⟩; omega
    have hdesc : T.descendants v = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨T.self_mem_descendants v, fun w hw ↦ by
        by_contra hne
        obtain ⟨c, ⟨hc, _⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
          ⟨(T.mem_descendants_iff).mp hw, hne⟩
        have hc' : c ∈ T.children v := (T.mem_children_iff).mpr hc
        rw [hno_c] at hc'; exact Finset.notMem_empty c hc'⟩
    have hbeta : T.beta v = v.1 := by
      have h1 : T.betaVert v ∈ ({v} : Finset (LabVert n)) := hdesc ▸ T.betaVert_mem_descendants v
      rw [Finset.mem_singleton] at h1; exact congrArg Subtype.val h1
    have hnot_ip : ¬ T.isImproperParent v := fun ⟨c, hc, _⟩ ↦ by
      rw [hno_c] at hc; exact Finset.notMem_empty c hc
    have hset0 : {w : LabVert n | w ∈ T.descendants v ∧ T.isImproperParent w} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hip; rw [hdesc, Finset.mem_singleton] at hw; exact hnot_ip (hw ▸ hip)
    dsimp only [cayleyToOrderedFuel]
    refine ⟨rfl, by simp, by simp [hdesc], by simp [hbeta], by simp [eld_node], fun x y ↦ ?_,
      by simp [hdesc, hno_c, impe_node], by rw [hset0, Set.ncard_empty]; simp [impp_node,
        isImproperParent_iff]⟩
    simp only [OrderedTree.directedEdges_node, List.flatMap_nil, List.not_mem_nil, false_iff,
      not_exists, not_and]
    intro a b _ _ hb hchild; rw [hdesc, Finset.mem_singleton] at hb; subst hb
    have hc : a ∈ T.children b := (T.mem_children_iff).mpr hchild
    rw [hno_c] at hc; exact Finset.notMem_empty a hc
  | succ k ih =>
    intro v hk
    let cs := (T.children v).sort (keyLe T.beta); let sub := cs.map (cayleyToOrderedFuel T k)
    have hcs_mem : ∀ c, c ∈ cs ↔ c ∈ T.children v := fun c ↦ Finset.mem_sort _
    have hih : ∀ c ∈ cs, _ := fun c hc ↦ ih c (by
      have := card_descendants_child_lt ((hcs_mem c).mp hc); omega)
    have hvfin : (OrderedTree.node v.1 sub).vertexFinset = (T.descendants v).image Subtype.val := by
      ext x
      simp only [OrderedTree.vertexFinset_node, Finset.mem_insert, Finset.mem_biUnion,
        List.mem_toFinset, Finset.mem_image, CayleyTree.mem_descendants_iff]
      constructor
      · rintro (rfl | ⟨s, hs, hx⟩)
        · exact ⟨v, T.isTree.isAncestor_refl T.root v, rfl⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
          rw [(hih c hc).2.2.1, Finset.mem_image] at hx; obtain ⟨w, hw, rfl⟩ := hx
          exact ⟨w, T.isTree.isAncestor_trans
            ((T.mem_children_iff).mp ((hcs_mem c).mp hc)).isAncestor
            ((T.mem_descendants_iff).mp hw), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        by_cases hwv : w = v
        · exact Or.inl (congrArg Subtype.val hwv)
        · obtain ⟨c, ⟨hc_ch, hw_c⟩, -⟩ :=
            (T.isTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hw, hwv⟩
          have hc : c ∈ cs := (hcs_mem c).mpr ((T.mem_children_iff).mpr hc_ch)
          refine Or.inr ⟨cayleyToOrderedFuel T k c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
          rw [(hih c hc).2.2.1, Finset.mem_image]; exact ⟨w, (T.mem_descendants_iff).mpr hw_c, rfl⟩
    have hnodup : (OrderedTree.node v.1 sub).IsDistinctLabels := by
      rw [OrderedTree.isDistinctLabels_node_iff]
      refine ⟨fun s hs hvs ↦ ?_, fun s hs ↦ ?_, ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
        have hmem := OrderedTree.mem_vertexFinset_iff.mpr hvs
        rw [(hih c hc).2.2.1, Finset.mem_image] at hmem; obtain ⟨w, hw, hwe⟩ := hmem
        exact T.notMem_descendants_of_mem_children ((hcs_mem c).mp hc) ((Subtype.ext hwe) ▸ hw)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs; exact (hih c hc).2.1
      · rw [List.pairwise_map]
        refine ((T.children v).sort_nodup _).pairwise_of_forall_ne
          fun c₁ hc₁ c₂ hc₂ hne x hx₁ hx₂ ↦ ?_
        have hx₁' := OrderedTree.mem_vertexFinset_iff.mpr hx₁
        have hx₂' := OrderedTree.mem_vertexFinset_iff.mpr hx₂
        rw [(hih c₁ hc₁).2.2.1, Finset.mem_image] at hx₁'
        rw [(hih c₂ hc₂).2.2.1, Finset.mem_image] at hx₂'
        obtain ⟨w₁, hw₁, rfl⟩ := hx₁'; obtain ⟨w₂, hw₂, hw12⟩ := hx₂'
        exact Finset.disjoint_left.mp (T.disjoint_descendants_of_mem_children_ne
          ((hcs_mem c₁).mp hc₁) ((hcs_mem c₂).mp hc₂) hne) hw₁ ((Subtype.ext hw12.symm) ▸ hw₂)
    have hmin : minDesc (OrderedTree.node v.1 sub) = T.beta v := by
      rw [minDesc_eq_iff]
      refine ⟨OrderedTree.mem_vertexFinset_iff.mp (hvfin ▸ Finset.mem_image.mpr
        ⟨T.betaVert v, T.betaVert_mem_descendants v, rfl⟩), fun x hx ↦ ?_⟩
      have hmem := OrderedTree.mem_vertexFinset_iff.mpr hx
      rw [hvfin, Finset.mem_image] at hmem; obtain ⟨w, hw, rfl⟩ := hmem
      exact T.beta_le_of_mem_descendants hw
    have hpw_sub : sub.Pairwise fun s₁ s₂ ↦ minDesc s₁ < minDesc s₂ := by
      rw [List.pairwise_map]
      have hpw_cs := ((T.children v).pairwise_sort (keyLe T.beta)).and ((T.children v).sort_nodup _)
      refine hpw_cs.imp_of_mem fun {c₁ c₂} hc₁ hc₂ ⟨hle, hne⟩ ↦ ?_
      rw [(hih c₁ hc₁).2.2.2.1, (hih c₂ hc₂).2.2.2.1]
      rcases hle with hlt | ⟨heq, _⟩
      · exact hlt
      · exact absurd
          (T.beta_injOn_children v ((hcs_mem c₁).mp hc₁) ((hcs_mem c₂).mp hc₂) heq) hne
    have held : eld (OrderedTree.node v.1 sub) = 0 := by
      rw [eld_node, elderListCount_eq_zero_of_pairwise hpw_sub, zero_add]
      exact List.sum_eq_zero fun x hx ↦ by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
        exact (hih c hc).2.2.2.2.1
    have hdesc_split : T.descendants v = insert v ((T.children v).biUnion T.descendants) := by
      ext w; simp only [CayleyTree.mem_descendants_iff, Finset.mem_insert, Finset.mem_biUnion,
        CayleyTree.mem_children_iff]
      simpa [Set.ext_iff, SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.mem_children_iff]
        using congrArg (w ∈ ·) (T.isTree.sector_eq_insert_biUnion_children T.root v)
    have hv_not : v ∉ (T.children v).biUnion T.descendants := fun h ↦ by
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp h
      exact T.notMem_descendants_of_mem_children hc hvc
    have hpw_disj : (T.children v : Set (LabVert n)).PairwiseDisjoint T.descendants :=
      fun _ h₁ _ h₂ hne ↦ T.disjoint_descendants_of_mem_children_ne h₁ h₂ hne
    have hlist_sum : ∀ (g : LabVert n → ℕ),
        (cs.map fun c ↦ ∑ w ∈ T.descendants c, g w).sum =
          ∑ c ∈ T.children v, ∑ w ∈ T.descendants c, g w := fun g ↦ by
      rw [← List.sum_toFinset _ ((T.children v).sort_nodup _)]; congr 1; ext c; simp
    refine ⟨rfl, hnodup, hvfin, hmin, held, fun x y ↦ ?_, ?_, ?_⟩
    · dsimp only [cayleyToOrderedFuel]
      rw [OrderedTree.mem_directedEdges_iff, OrderedTree.label_node, OrderedTree.children_node]
      constructor
      · rintro ⟨s, hs, hEq | hes⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨c, v, (hih c hc).1.symm, rfl, T.self_mem_descendants v,
            (T.mem_children_iff).mp ((hcs_mem c).mp hc)⟩
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
          obtain ⟨a, b, rfl, rfl, hb, hch⟩ := ((hih c hc).2.2.2.2.2.1 x y).mp hes
          exact ⟨a, b, rfl, rfl, T.descendants_subset_of_mem_children ((hcs_mem c).mp hc) hb, hch⟩
      · rintro ⟨a, b, rfl, rfl, hb, hch⟩; by_cases hbv : b = v
        · subst hbv; have ha := (hcs_mem a).mpr ((T.mem_children_iff).mpr hch)
          exact ⟨cayleyToOrderedFuel T k a, List.mem_map.mpr ⟨a, ha, rfl⟩,
            Or.inl (Prod.ext (hih a ha).1.symm rfl)⟩
        · obtain ⟨c, ⟨hc_ch, hbc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
            ⟨(T.mem_descendants_iff).mp hb, hbv⟩
          have hc := (hcs_mem c).mpr ((T.mem_children_iff).mpr hc_ch)
          exact ⟨cayleyToOrderedFuel T k c, List.mem_map.mpr ⟨c, hc, rfl⟩,
            Or.inr (((hih c hc).2.2.2.2.2.1 a.1 b.1).mpr ⟨a, b, rfl, rfl,
              (T.mem_descendants_iff).mpr hbc, hch⟩)⟩
    · dsimp only [cayleyToOrderedFuel]
      rw [impe_node, impeListCount_eq_countP_of_pairwise hpw_sub, hdesc_split,
        Finset.sum_insert hv_not, Finset.sum_biUnion hpw_disj]
      congr 1
      · rw [List.countP_map, List.countP_eq_length_filter]
        have hperm :
            (cs.filter (fun c ↦ decide (minDesc (cayleyToOrderedFuel T k c) < v.1))).toFinset =
              (T.children v).filter fun c ↦ T.beta c < v.1 := by
          ext c; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, hcs_mem,
            decide_eq_true_eq]
          exact and_congr_right fun hc ↦ by rw [(hih c ((hcs_mem c).mpr hc)).2.2.2.1]
        rw [← hperm, List.toFinset_card_of_nodup (((T.children v).sort_nodup _).filter _)]
        rfl
      · rw [List.map_map]
        have hmap : (cs.map (impe ∘ cayleyToOrderedFuel T k)).sum =
            (cs.map fun c ↦ ∑ w ∈ T.descendants c,
              ((T.children w).filter fun d ↦ T.beta d < w.1).card).sum :=
          congrArg List.sum (List.map_congr_left fun c hc ↦ (hih c hc).2.2.2.2.2.2.1)
        rw [hmap, hlist_sum]
    · classical
      have hnc : ∀ S : Finset (LabVert n),
          ({w : LabVert n | w ∈ S ∧ T.isImproperParent w}).ncard =
            (S.filter fun w ↦ T.isImproperParent w).card := fun S ↦ by
        have hset : {w : LabVert n | w ∈ S ∧ T.isImproperParent w} =
            ↑(S.filter fun w ↦ T.isImproperParent w) := by ext w; simp
        rw [hset, Set.ncard_coe_finset]
      change impp (.node v.1 sub) = _
      simp only [impp_node, isImproperParent_iff, OrderedTree.label_node, hmin,
        ← T.isImproperParent_iff_beta_ne v]
      rw [hnc, hdesc_split, Finset.filter_insert]
      have hv_not_f : v ∉ ((T.children v).biUnion T.descendants).filter
          (fun w ↦ T.isImproperParent w) := fun h ↦ hv_not (Finset.mem_filter.mp h).1
      have hbi : (((T.children v).biUnion T.descendants).filter fun w ↦ T.isImproperParent w) =
          (T.children v).biUnion fun c ↦ (T.descendants c).filter fun w ↦ T.isImproperParent w := by
        ext w; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
      have hdisj_f : (T.children v : Set (LabVert n)).PairwiseDisjoint
          fun c ↦ (T.descendants c).filter fun w ↦ T.isImproperParent w := fun _ h₁ _ h₂ hne ↦
        (T.disjoint_descendants_of_mem_children_ne h₁ h₂ hne).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)
      have hsum_impp : (sub.map impp).sum =
          ∑ c ∈ T.children v, ((T.descendants c).filter fun w ↦ T.isImproperParent w).card := by
        rw [List.map_map]
        have hmap : (cs.map (impp ∘ cayleyToOrderedFuel T k)).sum =
            (cs.map fun c ↦ ((T.descendants c).filter fun w ↦ T.isImproperParent w).card).sum :=
          congrArg List.sum (List.map_congr_left fun c hc ↦ by
            dsimp only [Function.comp_def]; rw [(hih c hc).2.2.2.2.2.2.2, hnc])
        rw [hmap, ← List.sum_toFinset _ ((T.children v).sort_nodup _)]; congr 1; ext c; simp
      by_cases hip : T.isImproperParent v
      · simp only [hip, ↓reduceIte, hsum_impp]
        rw [Finset.card_insert_of_notMem hv_not_f, hbi, Finset.card_biUnion hdisj_f, Nat.add_comm]
      · simp only [hip, ↓reduceIte, zero_add, hbi, Finset.card_biUnion hdisj_f, hsum_impp]

private theorem pairwise_eq_of_mem_iff_lt {α : Type*} (f : α → ℕ) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (fun a b ↦ f a < f b) →
      l₂.Pairwise (fun a b ↦ f a < f b) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, hmem => by
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with hba | hb
      · exact hba.symm
      · rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with hab' | ha
        exacts [hab', absurd (lt_trans ((List.pairwise_cons.mp h₁).1 b hb)
          ((List.pairwise_cons.mp h₂).1 a ha)) (lt_irrefl _)]
    subst hab; congr 1
    refine pairwise_eq_of_mem_iff_lt f (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
      fun x ↦ ?_
    have ha1 : a ∉ l₁ := fun h ↦ lt_irrefl _ ((List.pairwise_cons.mp h₁).1 a h)
    have ha2 : a ∉ l₂ := fun h ↦ lt_irrefl _ ((List.pairwise_cons.mp h₂).1 a h)
    have hx := hmem x; simp only [List.mem_cons] at hx
    exact ⟨fun hx1 ↦ (hx.mp (Or.inr hx1)).resolve_left fun h ↦ ha1 (h ▸ hx1),
      fun hx2 ↦ (hx.mpr (Or.inr hx2)).resolve_left fun h ↦ ha2 (h ▸ hx2)⟩

private theorem elderListCount_eq_zero_iff_pairwise_le {cs : List (OrderedTree ℕ)} :
    elderListCount cs = 0 ↔ cs.Pairwise fun c₁ c₂ ↦ minDesc c₁ ≤ minDesc c₂ := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [elderListCount_cons, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false,
      not_exists, ih, List.pairwise_cons, not_and, not_lt]

private theorem pairwise_minDesc_lt_of_eld_eq_zero {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (he : eld t = 0) :
    t.children.Pairwise (fun c₁ c₂ ↦ minDesc c₁ < minDesc c₂) ∧ ∀ c ∈ t.children, eld c = 0 := by
  cases t with | node l cs =>
    rw [eld_node, Nat.add_eq_zero_iff, elderListCount_eq_zero_iff_pairwise_le,
      List.sum_eq_zero_iff] at he
    obtain ⟨_, _, hpw_disj⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    refine ⟨(he.1.and hpw_disj).imp fun {c₁ c₂} ⟨hle, hdisj⟩ ↦ lt_of_le_of_ne hle fun hEq ↦
        hdisj (minDesc_mem_preOrderLabels c₁) (hEq ▸ minDesc_mem_preOrderLabels c₂),
      fun c hc ↦ he.2 (eld c) (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

private theorem mem_edgeFinset_root_iff {r x : ℕ} {cs : List (OrderedTree ℕ)}
    (hd : (OrderedTree.node r cs).IsDistinctLabels) :
    (x, r) ∈ (OrderedTree.node r cs).edgeFinset ↔ x ∈ cs.map OrderedTree.label := by
  rw [OrderedTree.mem_edgeFinset_iff, OrderedTree.mem_directedEdges_iff,
    OrderedTree.children_node, OrderedTree.label_node, List.mem_map]
  obtain ⟨hr_not, _, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  exact ⟨by rintro ⟨c, hc, hEq | hec⟩; exacts [⟨c, hc, (Prod.mk.inj hEq).1.symm⟩,
      absurd (snd_mem_preOrderLabels hec) (hr_not c hc)],
    by rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, Or.inl rfl⟩⟩

private theorem mem_edgeFinset_child_iff {r u v : ℕ} {cs : List (OrderedTree ℕ)}
    {c : OrderedTree ℕ} (hd : (OrderedTree.node r cs).IsDistinctLabels) (hc : c ∈ cs) :
    (u, v) ∈ c.edgeFinset ↔ (u, v) ∈ (OrderedTree.node r cs).edgeFinset ∧
      Relation.ReflTransGen
        (fun a b ↦ (b, a) ∈ (OrderedTree.node r cs).edgeFinset ∧ a ≠ r) c.label v := by
  obtain ⟨hr_not, _, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have refl_reach : ∀ (s : OrderedTree ℕ) {y : ℕ}, y ∈ s.preOrderLabels →
      Relation.ReflTransGen (fun a b ↦ (b, a) ∈ s.directedEdges) s.label y := fun s ↦ by
    induction s with | node l ds ih =>
      intro y hy; rcases OrderedTree.mem_preOrderLabels_node_iff.mp hy with rfl | ⟨d, hd', hyd⟩
      · exact .refl
      · exact .head (OrderedTree.mem_directedEdges_iff.mpr ⟨d, hd', Or.inl rfl⟩)
          (Relation.ReflTransGen.mono (fun _ _ h ↦
            OrderedTree.mem_directedEdges_iff.mpr ⟨d, by simpa using hd', Or.inr h⟩)
            d.label y (ih d hd' hyd))
  refine ⟨fun huv ↦ ⟨OrderedTree.mem_edgeFinset_iff.mpr
      (OrderedTree.mem_directedEdges_iff.mpr
        ⟨c, hc, Or.inr (OrderedTree.mem_edgeFinset_iff.mp huv)⟩),
      Relation.ReflTransGen.mono (fun _ _ hab ↦ ⟨OrderedTree.mem_edgeFinset_iff.mpr
          (OrderedTree.mem_directedEdges_iff.mpr ⟨c, hc, Or.inr hab⟩),
         fun ha ↦ hr_not c hc (ha ▸ snd_mem_preOrderLabels hab)⟩)
        c.label v (refl_reach c (snd_mem_preOrderLabels (OrderedTree.mem_edgeFinset_iff.mp huv)))⟩,
    ?_⟩
  rintro ⟨huv_t, hreach⟩
  have hv_c : v ∈ c.preOrderLabels := by
    clear huv_t; induction hreach with
    | refl => exact c.label_mem_preOrderLabels
    | @tail a b _ hab ih_a =>
      rcases OrderedTree.mem_directedEdges_iff.mp (OrderedTree.mem_edgeFinset_iff.mp hab.1) with
        ⟨d, hd_m, hEq | hbd⟩
      · exact absurd (Prod.mk.inj hEq).2 hab.2
      · have hdc : d = c := by_contra fun hne ↦
          hpw.forall hc hd_m (Ne.symm hne) ih_a (snd_mem_preOrderLabels hbd)
        subst hdc; exact fst_mem_preOrderLabels hbd
  rcases OrderedTree.mem_directedEdges_iff.mp (OrderedTree.mem_edgeFinset_iff.mp huv_t) with
    ⟨d, hd_m, hEq | huv_d⟩
  · exact absurd (Prod.mk.inj hEq).2 fun hEq' ↦ by
      rw [OrderedTree.label_node] at hEq'; exact hr_not c hc (hEq' ▸ hv_c)
  · have hdc : d = c := by_contra fun hne ↦
      hpw.forall hc hd_m (Ne.symm hne) hv_c (snd_mem_preOrderLabels huv_d)
    subst hdc; exact OrderedTree.mem_edgeFinset_iff.mpr huv_d

private theorem ext_of_eld_eq_zero {t₁ t₂ : OrderedTree ℕ}
    (hd₁ : t₁.IsDistinctLabels) (hd₂ : t₂.IsDistinctLabels)
    (he₁ : eld t₁ = 0) (he₂ : eld t₂ = 0)
    (hl : t₁.label = t₂.label) (he : t₁.edgeFinset = t₂.edgeFinset) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with | node r cs₁ ih =>
    cases t₂ with | node r₂ cs₂ =>
      simp only [OrderedTree.label_node] at hl; subst hl
      obtain ⟨hpw₁, he₁_cs⟩ := pairwise_minDesc_lt_of_eld_eq_zero hd₁ he₁
      obtain ⟨hpw₂, he₂_cs⟩ := pairwise_minDesc_lt_of_eld_eq_zero hd₂ he₂
      have hmem_cs : ∀ c, c ∈ cs₁ ↔ c ∈ cs₂ := fun c ↦ by
        constructor
        · intro hc₁
          have hlab : c.label ∈ cs₂.map OrderedTree.label := by
            rw [← mem_edgeFinset_root_iff hd₂, ← he, mem_edgeFinset_root_iff hd₁]
            exact List.mem_map_of_mem hc₁
          obtain ⟨c₂, hc₂, hc₁₂⟩ := List.mem_map.mp hlab
          have hec : c.edgeFinset = c₂.edgeFinset := by
            ext ⟨u, v⟩; rw [mem_edgeFinset_child_iff hd₁ hc₁, mem_edgeFinset_child_iff hd₂ hc₂,
              he, hc₁₂]
          exact (ih c hc₁ (hd₁.of_mem_children hc₁) (hd₂.of_mem_children hc₂)
            (he₁_cs c hc₁) (he₂_cs c₂ hc₂) hc₁₂.symm hec) ▸ hc₂
        · intro hc₂
          have hlab : c.label ∈ cs₁.map OrderedTree.label := by
            rw [← mem_edgeFinset_root_iff hd₁, he, mem_edgeFinset_root_iff hd₂]
            exact List.mem_map_of_mem hc₂
          obtain ⟨c₁, hc₁, hc₁₂⟩ := List.mem_map.mp hlab
          have hec : c₁.edgeFinset = c.edgeFinset := by
            ext ⟨u, v⟩; rw [mem_edgeFinset_child_iff hd₁ hc₁, mem_edgeFinset_child_iff hd₂ hc₂,
              he, hc₁₂]
          exact (ih c₁ hc₁ (hd₁.of_mem_children hc₁) (hd₂.of_mem_children hc₂)
            (he₁_cs c₁ hc₁) (he₂_cs c hc₂) hc₁₂ hec) ▸ hc₁
      congr 1; exact pairwise_eq_of_mem_iff_lt minDesc hpw₁ hpw₂ hmem_cs

/-- Left inverse identity: converting `cayleyToOrderedTree T` back to a `CayleyTree n` recovers
`T`. -/
theorem cayleyTreeEquivCanonPlanar_left_inv {n : ℕ} (T : CayleyTree n) :
    planarToCayley ⟨cayleyToOrderedTree T, by
      have hinv := cayleyToOrderedFuel_invariants T n T.root (by
        rw [T.descendants_root, Finset.card_univ, card_labVert]; omega)
      refine ⟨hinv.1, hinv.2.1, ?_⟩
      dsimp only [cayleyToOrderedTree]
      rw [hinv.2.2.1, T.descendants_root]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩⟩ = T := by
  have hinv := cayleyToOrderedFuel_invariants T n T.root (by
    rw [T.descendants_root, Finset.card_univ, card_labVert]; omega)
  have hdir := hinv.2.2.2.2.2.1
  ext u v; rw [planarToCayley_adj_iff]
  change (u.1, v.1) ∈ (cayleyToOrderedFuel T n T.root).directedEdges ∨
      (v.1, u.1) ∈ (cayleyToOrderedFuel T n T.root).directedEdges ↔ T.graph.Adj u v
  rw [hdir u.1 v.1, hdir v.1 u.1, T.isTree.adj_iff_isChild_or_isChild (o := T.root)]
  constructor
  · rintro (⟨a, b, ha, hb, _, h⟩ | ⟨a, b, ha, hb, _, h⟩)
    exacts [Or.inr (Subtype.ext hb ▸ Subtype.ext ha ▸ h),
      Or.inl (Subtype.ext hb ▸ Subtype.ext ha ▸ h)]
  · rintro (h | h)
    exacts [Or.inr ⟨v, u, rfl, rfl, by simp, h⟩, Or.inl ⟨u, v, rfl, rfl, by simp, h⟩]

/-- Right inverse identity: converting a planar tree with `eld = 0` via `planarToCayley` and
`cayleyToOrderedTree` recovers the underlying `OrderedTree ℕ`. -/
theorem cayleyTreeEquivCanonPlanar_right_inv {n : ℕ}
    (t : {t : PlanarTree n // eld t.1 = 0}) :
    cayleyToOrderedTree (planarToCayley t.1) = t.1.1 := by
  rcases t with ⟨⟨t0, hl, hd, hv⟩, he0⟩
  let T := planarToCayley ⟨t0, hl, hd, hv⟩
  have hinv := cayleyToOrderedFuel_invariants T n T.root (by
    rw [T.descendants_root, Finset.card_univ, card_labVert]; omega)
  have hdir := hinv.2.2.2.2.2.1
  dsimp only [cayleyToOrderedTree]
  refine ext_of_eld_eq_zero hinv.2.1 hd hinv.2.2.2.2.1 he0 (by rw [hinv.1, hl]; rfl) ?_
  ext ⟨x, y⟩
  rw [OrderedTree.mem_edgeFinset_iff, OrderedTree.mem_edgeFinset_iff, hdir x y]
  constructor
  · rintro ⟨a, b, rfl, rfl, _, hch⟩; exact (planarToCayley_isChild_iff ⟨t0, hl, hd, hv⟩ b a).mp hch
  · intro he
    have hx : x ∈ Finset.Icc 1 n :=
      hv ▸ OrderedTree.mem_vertexFinset_iff.mpr (fst_mem_preOrderLabels he)
    have hy : y ∈ Finset.Icc 1 n :=
      hv ▸ OrderedTree.mem_vertexFinset_iff.mpr (snd_mem_preOrderLabels he)
    exact ⟨⟨x, Finset.mem_Icc.mp hx⟩, ⟨y, Finset.mem_Icc.mp hy⟩, rfl, rfl, by simp,
      (planarToCayley_isChild_iff ⟨t0, hl, hd, hv⟩ _ _).mpr he⟩

/-- Explicit canonical planar-tree bijection for `CayleyTree n`. -/
noncomputable def cayleyTreeEquivCanonPlanar {n : ℕ} :
    CayleyTree n ≃ {t : PlanarTree n // eld t.1 = 0} where
  toFun T := by
    have hinv := cayleyToOrderedFuel_invariants T n T.root (by
      rw [T.descendants_root, Finset.card_univ, card_labVert]; omega)
    have hv : (cayleyToOrderedTree T).vertexFinset = Finset.Icc 1 n := by
      dsimp only [cayleyToOrderedTree]
      rw [hinv.2.2.1, T.descendants_root]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    exact ⟨⟨cayleyToOrderedTree T, hinv.1, hinv.2.1, hv⟩, hinv.2.2.2.2.1⟩
  invFun t := planarToCayley t.1
  left_inv T := cayleyTreeEquivCanonPlanar_left_inv T
  right_inv t := Subtype.ext (Subtype.ext (cayleyTreeEquivCanonPlanar_right_inv t))

@[simp] theorem cayleyTreeEquivCanonPlanar_apply_val {n : ℕ} (T : CayleyTree n) :
    (cayleyTreeEquivCanonPlanar T).1.1 = cayleyToOrderedTree T := rfl

@[simp] theorem cayleyTreeEquivCanonPlanar_symm_apply {n : ℕ}
    (t : {t : PlanarTree n // eld t.1 = 0}) :
    cayleyTreeEquivCanonPlanar.symm t = planarToCayley t.1 := rfl

/-- `cayleyTreeEquivCanonPlanar` maps root degree `T.degRoot` to `youngRoot`. -/
theorem youngRoot_cayleyTreeEquivCanonPlanar {n : ℕ} (T : CayleyTree n) :
    youngRoot (cayleyTreeEquivCanonPlanar T).1.1 = T.degRoot := by
  revert T
  cases n with
  | zero => intro T; have := T.one_le; omega
  | succ m =>
    intro T
    have hinv := cayleyToOrderedFuel_invariants T m
    have hpw : (((T.children T.root).sort (keyLe T.beta)).map
        (cayleyToOrderedFuel T m)).Pairwise fun s₁ s₂ ↦ minDesc s₁ < minDesc s₂ := by
      rw [List.pairwise_map]
      refine (((T.children T.root).pairwise_sort (keyLe T.beta)).and
        ((T.children T.root).sort_nodup _)).imp_of_mem fun {c₁ c₂} hc₁ hc₂ ⟨hle, hne⟩ ↦ ?_
      have hc₁' : c₁ ∈ T.children T.root := (Finset.mem_sort _).mp hc₁
      have hc₂' : c₂ ∈ T.children T.root := (Finset.mem_sort _).mp hc₂
      have hm₁ := (hinv c₁ (by
        have := card_descendants_child_lt hc₁'
        have := Finset.card_le_univ (T.descendants T.root)
        rw [card_labVert] at this; omega)).2.2.2.1
      have hm₂ := (hinv c₂ (by
        have := card_descendants_child_lt hc₂'
        have := Finset.card_le_univ (T.descendants T.root)
        rw [card_labVert] at this; omega)).2.2.2.1
      rw [hm₁, hm₂]
      rcases hle with hlt | ⟨heq, _⟩
      exacts [hlt, absurd (T.beta_injOn_children T.root hc₁' hc₂' heq) hne]
    change youngListCount (cayleyToOrderedFuel T (m + 1) T.root).children =
      (T.children T.root).card
    rw [cayleyToOrderedFuel, OrderedTree.children_node,
      youngListCount_eq_length_of_pairwise hpw, List.length_map, Finset.length_sort]

/-- `cayleyTreeEquivCanonPlanar` preserves the improper-edge count `impe`. -/
theorem impe_cayleyTreeEquivCanonPlanar {n : ℕ} (T : CayleyTree n) :
    impe (cayleyTreeEquivCanonPlanar T).1.1 = T.impe := by
  have hinv := cayleyToOrderedFuel_invariants T n T.root (by
    rw [T.descendants_root, Finset.card_univ, card_labVert]; omega)
  change impe (cayleyToOrderedTree T) = T.impe
  rw [cayleyToOrderedTree, hinv.2.2.2.2.2.2.1, T.descendants_root, T.impe_eq_ncard_pairs]
  classical
  have hset : {e : LabVert n × LabVert n | T.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : LabVert n × LabVert n ↦ T.isImproperEdge e.1 e.2) := by
    ext e; simp
  rw [hset, Set.ncard_coe_finset, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ (fun ⟨w₁, c₁⟩ _ ⟨w₂, c₂⟩ _ h ↦ by
    cases h; rfl) ?_
  · rintro ⟨w, c⟩ hwc
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, CayleyTree.mem_children_iff,
      true_and] at hwc ⊢
    exact hwc
  · rintro ⟨w, c⟩ he
    obtain ⟨_, hw_child, hw_lt⟩ := Finset.mem_filter.mp he
    exact ⟨⟨w, c⟩, by simp [hw_child, hw_lt], rfl⟩

/-- `cayleyTreeEquivCanonPlanar` preserves the improper-parent count `impp`. -/
theorem impp_cayleyTreeEquivCanonPlanar {n : ℕ} (T : CayleyTree n) :
    impp (cayleyTreeEquivCanonPlanar T).1.1 = T.impp := by
  have hinv := cayleyToOrderedFuel_invariants T n T.root (by
    rw [T.descendants_root, Finset.card_univ, card_labVert]; omega)
  change impp (cayleyToOrderedTree T) = T.impp
  rw [cayleyToOrderedTree, hinv.2.2.2.2.2.2.2, T.descendants_root]
  classical
  have hset : {w : LabVert n | w ∈ (Finset.univ : Finset (LabVert n)) ∧ T.isImproperParent w} =
      ↑(Finset.univ.filter fun w : LabVert n ↦ T.isImproperParent w) := by
    ext w; simp
  rw [hset, Set.ncard_coe_finset]
  change (Finset.univ.filter fun w : LabVert n ↦ T.isImproperParent w).card =
    (@Finset.filter (LabVert n) (fun i ↦ T.isImproperParent i) (Classical.decPred _)
      Finset.univ).card
  congr 1

end CanonicalPlanar

end Papers.arxiv_1905_02083

end
