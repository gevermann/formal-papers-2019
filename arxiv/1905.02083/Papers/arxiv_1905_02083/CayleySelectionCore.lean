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

public import Papers.arxiv_1905_02083.GregQuotient
public import PaperLib.Combinatorics.LabeledTree.RootedForest

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

/-!
# Improper-Edge Selection Functions and Parent-Map Greg Tree Combinatorics

This module formalizes the foundational constructions for Section 4 of Lucas Randazzo, *"Arboretum
for a generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`), under standard Lean axioms:

1. **Improper children, maximal improper children, and selection functions (`Sel T`)**:
   `CayleyTree.improperChildren` ($I(a)$), `CayleyTree.imppSet`, `CayleyTree.maxImproperChild`
   ($m(a)$), `Sel T`, `Sel.empty`, `Sel.restrict` ($S_{|I}$), `selEquivImproperEdgePowerset`, and
   `card_sel`.
2. **Parent-map Greg tree combinatorics (`PhiTree`)**: reusable parent-map constructors (`mkRaw`)
   and label-preserving isomorphism criteria via `SimpleGraph.graphOfParentMap`.

## Main declarations

- `CayleyTree.improperChildren`, `CayleyTree.imppSet`, `CayleyTree.maxImproperChild`
- `Sel`, `Sel.empty`, `Sel.restrict`, `selEquivImproperEdgePowerset`, `card_sel`
- `PhiTree.isoOfParentMapEquiv`, `PhiTree.mkRaw`, `PhiTree.mkRawEquiv`, `PhiTree.mkRawGraphIso`,
  `PhiTree.mkRaw_parent_apply`, `PhiTree.mkRaw_mem_children_iff`,
  `PhiTree.mkRaw_mem_descendants_iff`, `PhiTree.mkRaw_beta_eq_of`, `PhiTree.mkRaw_iso_of_equiv`,
  `PhiTree.mkRaw_iso_rawGregTree`

## Source correspondence

- `greg.tex` (Section 4, lines 345–356,
  `figures/{phinal,phi,phi2}.tex`).

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Improper Children, Maximum-$\beta$ Child, and Selection Functions -/

section ImproperChildrenAndSel

namespace CayleyTree

/-- Finset $I(a)$ of improper children of `a` in a Cayley tree `T`. -/
noncomputable def improperChildren {n : ℕ} (T : CayleyTree n) (a : LabVert n) :
    Finset (LabVert n) :=
  (T.children a).filter fun b ↦ T.beta b < a.1

theorem improperChildren_def {n : ℕ} (T : CayleyTree n) (a : LabVert n) :
    T.improperChildren a = (T.children a).filter fun b ↦ T.beta b < a.1 := by rfl

@[simp, grind =]
theorem mem_improperChildren_iff {n : ℕ} (T : CayleyTree n) {a b : LabVert n} :
    b ∈ T.improperChildren a ↔ b ∈ T.children a ∧ T.beta b < a.1 :=
  Finset.mem_filter

theorem mem_improperChildren_iff_isImproperEdge {n : ℕ} (T : CayleyTree n) {a b : LabVert n} :
    b ∈ T.improperChildren a ↔ T.isImproperEdge a b := by
  rw [mem_improperChildren_iff, mem_children_iff, isImproperEdge_iff]

theorem improperChildren_subset_children {n : ℕ} (T : CayleyTree n) (a : LabVert n) :
    T.improperChildren a ⊆ T.children a :=
  Finset.filter_subset _ _

theorem beta_injOn_improperChildren {n : ℕ} (T : CayleyTree n) (a : LabVert n) :
    Set.InjOn T.beta (T.improperChildren a : Set (LabVert n)) :=
  (T.beta_injOn_children a).mono (T.improperChildren_subset_children a)

@[simp]
theorem improperChildren_root {n : ℕ} (T : CayleyTree n) :
    T.improperChildren T.root = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
  have hlt := (T.mem_improperChildren_iff.mp hb).2
  have hge : 1 ≤ T.beta b := (T.betaVert b).2.1
  rw [T.root_val] at hlt; omega

/-- Finset of improper parents of `T`. -/
noncomputable def imppSet {n : ℕ} (T : CayleyTree n) : Finset (LabVert n) := by
  classical exact Finset.univ.filter fun a : LabVert n ↦ T.isImproperParent a

@[simp, grind =]
theorem mem_imppSet_iff {n : ℕ} (T : CayleyTree n) {a : LabVert n} :
    a ∈ T.imppSet ↔ T.isImproperParent a := by classical simp [imppSet]

theorem mem_imppSet_iff_improperChildren_nonempty {n : ℕ} (T : CayleyTree n) {a : LabVert n} :
    a ∈ T.imppSet ↔ (T.improperChildren a).Nonempty := by
  simp [Finset.Nonempty, isImproperParent_iff]

theorem improperChildren_eq_empty_of_notMem_imppSet {n : ℕ} {T : CayleyTree n} {a : LabVert n}
    (ha : a ∉ T.imppSet) : T.improperChildren a = ∅ := by
  rwa [mem_imppSet_iff_improperChildren_nonempty, Finset.not_nonempty_iff_eq_empty] at ha

theorem root_notMem_imppSet {n : ℕ} (T : CayleyTree n) : T.root ∉ T.imppSet := by
  rw [mem_imppSet_iff_improperChildren_nonempty, improperChildren_root]
  exact Finset.not_nonempty_empty

@[simp]
theorem card_imppSet {n : ℕ} (T : CayleyTree n) : T.imppSet.card = T.impp := by
  classical
  rw [CayleyTree.impp_eq_ncard, Set.ncard_eq_toFinset_card']
  congr 1; ext a; simp [imppSet]

theorem sum_card_improperChildren_eq_impe {n : ℕ} (T : CayleyTree n) :
    ∑ a ∈ T.imppSet, (T.improperChildren a).card = T.impe := by
  classical
  have hsum_all : ∑ a ∈ T.imppSet, (T.improperChildren a).card =
      ∑ a : LabVert n, (T.improperChildren a).card :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
      rw [improperChildren_eq_empty_of_notMem_imppSet ha, Finset.card_empty]
  rw [hsum_all, ← Finset.card_sigma, T.impe_eq_ncard_pairs]
  have hset : {e : LabVert n × LabVert n | T.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : LabVert n × LabVert n ↦ T.isImproperEdge e.1 e.2) := by
    ext e; simp
  rw [hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (T.mem_improperChildren_iff_isImproperEdge).mp
        (Finset.mem_sigma.mp hp).2⟩)
    (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
    (by
      rintro ⟨a, b⟩ hab
      exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
        (T.mem_improperChildren_iff_isImproperEdge).mpr (Finset.mem_filter.mp hab).2⟩, rfl⟩)

theorem card_imppSet_le_impe {n : ℕ} (T : CayleyTree n) : T.imppSet.card ≤ T.impe := by
  rw [← T.sum_card_improperChildren_eq_impe, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha ↦
    Finset.one_le_card.mpr ((T.mem_imppSet_iff_improperChildren_nonempty).mp ha)

/-- Unique improper child $m(a) \in I(a)$ maximizing `T.beta` for `a ∈ T.imppSet`. -/
noncomputable def maxImproperChild {n : ℕ} (T : CayleyTree n) (a : LabVert n)
    (ha : a ∈ T.imppSet) : LabVert n :=
  let hne := (T.mem_imppSet_iff_improperChildren_nonempty).mp ha
  Classical.choose (Finset.mem_image.mp (Finset.max'_mem _ (hne.image T.beta)))

theorem maxImproperChild_mem {n : ℕ} (T : CayleyTree n) (a : LabVert n) (ha : a ∈ T.imppSet) :
    T.maxImproperChild a ha ∈ T.improperChildren a :=
  let hne := (T.mem_imppSet_iff_improperChildren_nonempty).mp ha
  (Classical.choose_spec (Finset.mem_image.mp (Finset.max'_mem _ (hne.image T.beta)))).1

theorem beta_maxImproperChild {n : ℕ} (T : CayleyTree n) (a : LabVert n) (ha : a ∈ T.imppSet) :
    T.beta (T.maxImproperChild a ha) =
      ((T.improperChildren a).image T.beta).max'
        (((T.mem_imppSet_iff_improperChildren_nonempty).mp ha).image T.beta) :=
  let hne := (T.mem_imppSet_iff_improperChildren_nonempty).mp ha
  (Classical.choose_spec (Finset.mem_image.mp (Finset.max'_mem _ (hne.image T.beta)))).2

theorem beta_le_maxImproperChild {n : ℕ} (T : CayleyTree n) {a b : LabVert n}
    (ha : a ∈ T.imppSet) (hb : b ∈ T.improperChildren a) :
    T.beta b ≤ T.beta (T.maxImproperChild a ha) := by
  rw [T.beta_maxImproperChild a ha]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem T.beta hb)

theorem beta_lt_maxImproperChild_of_ne {n : ℕ} (T : CayleyTree n) {a b : LabVert n}
    (ha : a ∈ T.imppSet) (hb : b ∈ T.improperChildren a) (hne : b ≠ T.maxImproperChild a ha) :
    T.beta b < T.beta (T.maxImproperChild a ha) :=
  lt_of_le_of_ne (T.beta_le_maxImproperChild ha hb) fun hEq ↦
    hne (T.beta_injOn_improperChildren a hb (T.maxImproperChild_mem a ha) hEq)

theorem maxImproperChild_eq_iff {n : ℕ} (T : CayleyTree n) {a b : LabVert n}
    (ha : a ∈ T.imppSet) (hb : b ∈ T.improperChildren a) :
    T.maxImproperChild a ha = b ↔ ∀ c ∈ T.improperChildren a, T.beta c ≤ T.beta b := by
  refine ⟨fun hEq c hc ↦ hEq ▸ T.beta_le_maxImproperChild ha hc, fun hmax ↦ ?_⟩
  exact T.beta_injOn_improperChildren a (T.maxImproperChild_mem a ha) hb
    (le_antisymm (hmax _ (T.maxImproperChild_mem a ha)) (T.beta_le_maxImproperChild ha hb))

end CayleyTree

/-- A selection function $S \in \mathrm{Sel}(T)$ on a Cayley tree `T`, assigning to each labelled
vertex `a` a subset `S.1 a ⊆ T.improperChildren a` (hence automatically `∅` when
`a ∉ T.imppSet`). -/
@[expose] def Sel {n : ℕ} (T : CayleyTree n) : Type :=
  {S : LabVert n → Finset (LabVert n) // ∀ a : LabVert n, S a ⊆ T.improperChildren a}

namespace Sel

@[ext]
theorem ext {n : ℕ} {T : CayleyTree n} {S₁ S₂ : Sel T} (h : ∀ a : LabVert n, S₁.1 a = S₂.1 a) :
    S₁ = S₂ := Subtype.ext (funext h)

theorem subset_improperChildren {n : ℕ} {T : CayleyTree n} (S : Sel T) (a : LabVert n) :
    S.1 a ⊆ T.improperChildren a := S.2 a

theorem apply_eq_empty_of_notMem_imppSet {n : ℕ} {T : CayleyTree n} (S : Sel T) {a : LabVert n}
    (ha : a ∉ T.imppSet) : S.1 a = ∅ :=
  Finset.subset_empty.mp
    ((subset_improperChildren S a).trans
      (T.improperChildren_eq_empty_of_notMem_imppSet ha).subset)

@[simp]
theorem apply_root {n : ℕ} {T : CayleyTree n} (S : Sel T) : S.1 T.root = ∅ :=
  apply_eq_empty_of_notMem_imppSet S T.root_notMem_imppSet

/-- Empty selection function choosing `∅` at every vertex. -/
def empty {n : ℕ} (T : CayleyTree n) : Sel T := ⟨fun _ ↦ ∅, fun _ ↦ Finset.empty_subset _⟩

theorem empty_def {n : ℕ} (T : CayleyTree n) :
    empty T = ⟨fun _ ↦ ∅, fun _ ↦ Finset.empty_subset _⟩ := by rfl

@[simp, grind =]
theorem empty_apply {n : ℕ} (T : CayleyTree n) (a : LabVert n) : (empty T).1 a = ∅ := by rfl

/-- Restriction $S_{|I}$ of a selection function `S` to `I : Finset (LabVert n)`. -/
def restrict {n : ℕ} {T : CayleyTree n} (S : Sel T) (I : Finset (LabVert n)) : Sel T :=
  ⟨fun a ↦ if a ∈ I then S.1 a else ∅, fun a ↦ by
    dsimp only; split_ifs; exacts [S.2 a, Finset.empty_subset _]⟩

theorem restrict_def {n : ℕ} {T : CayleyTree n} (S : Sel T) (I : Finset (LabVert n)) :
    (S.restrict I).1 = fun a ↦ if a ∈ I then S.1 a else ∅ := by rfl

@[simp, grind =]
theorem restrict_apply {n : ℕ} {T : CayleyTree n} (S : Sel T) (I : Finset (LabVert n))
    (a : LabVert n) :
    (S.restrict I).1 a = if a ∈ I then S.1 a else ∅ := by rfl

theorem mem_restrict_iff {n : ℕ} {T : CayleyTree n} (S : Sel T) (I : Finset (LabVert n))
    {a b : LabVert n} :
    b ∈ (S.restrict I).1 a ↔ a ∈ I ∧ b ∈ S.1 a := by
  by_cases ha : a ∈ I <;> simp [ha]

@[simp]
theorem restrict_empty {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    S.restrict ∅ = empty T := by ext a; simp

@[simp]
theorem restrict_imppSet {n : ℕ} {T : CayleyTree n} (S : Sel T) :
    S.restrict T.imppSet = S := by
  ext a; by_cases ha : a ∈ T.imppSet
  · simp [ha]
  · simp [ha, apply_eq_empty_of_notMem_imppSet S ha]

theorem restrict_restrict {n : ℕ} {T : CayleyTree n} (S : Sel T) (I J : Finset (LabVert n)) :
    (S.restrict I).restrict J = S.restrict (I ∩ J) := by
  ext a; by_cases haI : a ∈ I <;> by_cases haJ : a ∈ J <;> simp [haI, haJ]

end Sel

noncomputable instance instDecidableEqSel {n : ℕ} (T : CayleyTree n) : DecidableEq (Sel T) := by
  classical exact Subtype.instDecidableEq

/-- Equivalence between `Sel T` and `Fintype.piFinset (fun a ↦ (T.improperChildren a).powerset)`. -/
noncomputable def selEquivPiFinset {n : ℕ} (T : CayleyTree n) :
    Sel T ≃ {S : LabVert n → Finset (LabVert n) //
      S ∈ Fintype.piFinset fun a : LabVert n ↦ (T.improperChildren a).powerset} where
  toFun S := ⟨S.1, Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_powerset.mpr (S.2 a)⟩
  invFun S := ⟨S.1, fun a ↦ Finset.mem_powerset.mp (Fintype.mem_piFinset.mp S.2 a)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeSel {n : ℕ} (T : CayleyTree n) : Fintype (Sel T) :=
  Fintype.ofEquiv _ (selEquivPiFinset T).symm

/-- Explicit bijection $\mathrm{Sel}(T) \simeq \mathcal{P}(\mathrm{impe}(T))$. -/
noncomputable def selEquivImproperEdgePowerset {n : ℕ} (T : CayleyTree n) :
    Sel T ≃ Finset {e : LabVert n × LabVert n // T.isImproperEdge e.1 e.2} := by
  classical
  refine
    { toFun := fun S ↦ Finset.univ.filter fun e ↦ e.1.2 ∈ S.1 e.1.1
      invFun := fun E ↦ ⟨fun a ↦ Finset.univ.filter fun b ↦
          ∃ h : T.isImproperEdge a b, ⟨(a, b), h⟩ ∈ E,
        fun a b hb ↦ (T.mem_improperChildren_iff_isImproperEdge).mpr
          (Finset.mem_filter.mp hb).2.1⟩
      left_inv := fun S ↦ by
        apply Sel.ext; intro a; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦
          ⟨(T.mem_improperChildren_iff_isImproperEdge).mp (S.2 a hb), hb⟩⟩
      right_inv := fun E ↦ by
        ext ⟨⟨a, b⟩, hab⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hab, h⟩⟩ }

theorem card_sel {n : ℕ} (T : CayleyTree n) : Fintype.card (Sel T) = 2 ^ T.impe := by
  classical
  rw [Fintype.card_congr (selEquivImproperEdgePowerset T), Fintype.card_finset,
    Fintype.card_subtype, T.impe_eq_ncard_pairs]
  have hset : {e : LabVert n × LabVert n | T.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : LabVert n × LabVert n ↦ T.isImproperEdge e.1 e.2) := by
    ext e; simp
  rw [hset, Set.ncard_coe_finset]

end ImproperChildrenAndSel

/-! ### 2. Parent-Map Greg Tree Combinatorics (`PhiTree`) -/

section ParentMapGregHelpers

namespace PhiTree

/-- Graph isomorphism between `graphOfParentMap p₁` and `graphOfParentMap p₂` induced by an
equivalence `e : V₁ ≃ V₂` commuting with the parent maps. -/
def isoOfParentMapEquiv {V₁ V₂ : Type*} {p₁ : V₁ → V₁} {p₂ : V₂ → V₂} (e : V₁ ≃ V₂)
    (hcomm : ∀ v : V₁, p₂ (e v) = e (p₁ v)) :
    SimpleGraph.graphOfParentMap p₁ ≃g SimpleGraph.graphOfParentMap p₂ where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.graphOfParentMap_adj, hcomm, e.injective.ne_iff, e.injective.eq_iff]

theorem treeParent_eq_rootParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    hT.treeParent r v = hT.rootParent r v := by
  rcases eq_or_ne v r with rfl | hne
  · rw [hT.treeParent_root, hT.rootParent_self]
  · symm; rw [hT.rootParent_eq_iff]
    have hc := hT.isChild_treeParent hne
    refine Or.inr ⟨hne, hc.adj.symm, ?_⟩
    have hlen := hc.vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def,
      @SimpleGraph.dist_comm _ T r (hT.treeParent r v), @SimpleGraph.dist_comm _ T r v] at hlen
    omega

theorem rawGregTree_graph_eq_graphOfParentMap {n : ℕ} (R : RawGregTree n) :
    R.graph = SimpleGraph.graphOfParentMap R.parent := by
  ext u v
  rw [R.isTree.adj_iff_rootParent R.root u v, SimpleGraph.graphOfParentMap_adj,
    R.parent_def, R.parent_def, treeParent_eq_rootParent, treeParent_eq_rootParent]

theorem treeParent_graphOfParentMap {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) (v : V) :
    (SimpleGraph.isTree_graphOfParentMap hp0 hp).treeParent r v = p v := by
  rw [treeParent_eq_rootParent]
  exact congrFun (congrArg Subtype.val
    ((SimpleGraph.rootedTreeEquivParentMap r).right_inv ⟨p, hp0, hp⟩)) v

theorem isAncestor_graphOfParentMap_iff {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) {u v : V} :
    (SimpleGraph.isTree_graphOfParentMap hp0 hp).IsAncestor r u v ↔ ∃ k : ℕ, p^[k] v = u := by
  let hT := SimpleGraph.isTree_graphOfParentMap hp0 hp
  constructor
  · intro hanc
    suffices ∀ d (x : V), (SimpleGraph.graphOfParentMap p).vertexLength r x = d →
        hT.IsAncestor r u x → ∃ k : ℕ, p^[k] x = u from this _ v rfl hanc
    intro d; induction d with
    | zero =>
      intro x hx hu; obtain rfl := hT.vertexLength_eq_zero_iff.mp hx
      exact ⟨0, (hT.isAncestor_root_iff.mp hu).symm⟩
    | succ d ih =>
      intro x hx hu
      have hne : x ≠ r := fun h ↦ by subst h; simp at hx
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hu with rfl | hpar
      · exact ⟨0, rfl⟩
      · have hlen := hT.vertexLength_treeParent_add_one hne
        rw [treeParent_graphOfParentMap hp0 hp] at hpar hlen
        obtain ⟨k, hk⟩ := ih (p x) (by omega) hpar
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
  · rintro ⟨k, hk⟩; induction k generalizing v with
    | zero => dsimp at hk; subst hk; exact hT.isAncestor_refl r v
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      rcases eq_or_ne v r with rfl | hne
      · rw [hp0] at hk; exact ih hk
      · have hc := hT.treeParent_isAncestor hne
        rw [treeParent_graphOfParentMap hp0 hp] at hc
        exact hT.isAncestor_trans (ih hk) hc

theorem exists_iterate_eq_of_rank {V : Type*} {r : V} {p : V → V} (rk : V → ℕ)
    (hrk : ∀ v, v ≠ r → rk (p v) < rk v) (v : V) : ∃ k : ℕ, p^[k] v = r := by
  suffices ∀ m x, rk x ≤ m → ∃ k, p^[k] x = r from this (rk v) v le_rfl
  intro m; induction m with
  | zero => intro x hx; by_cases hxr : x = r; exacts [⟨0, hxr⟩, absurd (hrk x hxr) (by omega)]
  | succ m ih =>
    intro x hx; by_cases hxr : x = r; · exact ⟨0, hxr⟩
    obtain ⟨k, hk⟩ := ih (p x) (by have := hrk x hxr; omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

theorem isAncestor_proj_of_iterate {V U : Type*} {G : SimpleGraph V} (hT : G.IsTree) {r : V}
    {p : U → U} (π : U → V) (hstep : ∀ u, π (p u) = π u ∨ π (p u) = hT.treeParent r (π u)) :
    ∀ k u, hT.IsAncestor r (π (p^[k] u)) (π u)
  | 0, u => hT.isAncestor_refl r (π u)
  | k + 1, u => by
    rw [Function.iterate_succ_apply]
    have ih := isAncestor_proj_of_iterate hT π hstep k (p u)
    rcases hstep u with h | h
    · rwa [← h]
    · rw [h] at ih
      rcases eq_or_ne (π u) r with hr | hne
      · rw [hr, hT.treeParent_root] at ih; rw [hr]; exact ih
      · exact hT.isAncestor_trans ih (hT.treeParent_isAncestor hne)

theorem exists_iterate_proj_eq_of_isAncestor {V U : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {r : V} {p : U → U} (π : U → V)
    (hstep : ∀ u, π (p u) = π u ∨ π (p u) = hT.treeParent r (π u)) :
    ∀ k u x, π (p^[k] u) = r → hT.IsAncestor r x (π u) → ∃ j ≤ k, π (p^[j] u) = x
  | 0, u, x, h0, hanc => ⟨0, le_rfl, (hT.isAncestor_root_iff.mp (h0 ▸ hanc)).symm⟩
  | k + 1, u, x, hk, hanc => by
    by_cases hx : x = π u
    · exact ⟨0, Nat.zero_le _, hx.symm⟩
    · have hne : π u ≠ r := fun hr ↦ hx (hT.isAncestor_root_iff.mp (hr ▸ hanc))
      have hpar := ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hanc).resolve_left hx
      have hanc' : hT.IsAncestor r x (π (p u)) := by
        rcases hstep u with h | h <;> rwa [h]
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨j, hj, hjx⟩ := exists_iterate_proj_eq_of_isAncestor hT π hstep k (p u) x hk hanc'
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [Function.iterate_succ_apply, hjx]⟩

private theorem ne_self_of_ne_root {V : Type*} {r : V} {p : V → V}
    (hp : ∀ v : V, ∃ k, p^[k] v = r) {u : V} (hu : u ≠ r) : p u ≠ u := fun hfix ↦ by
  obtain ⟨k, hk⟩ := hp u
  have hiter : ∀ m, p^[m] u = u := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply, hfix, ih]
  exact hu ((hiter k).symm.trans hk)

private theorem not_two_cycle_of_ne_root {V : Type*} {r : V} {p : V → V}
    (hp : ∀ v : V, ∃ k, p^[k] v = r) {u c : V} (hu : u ≠ r) (hc : c ≠ r)
    (hpu : p u = c) (hpc : p c = u) : False := by
  obtain ⟨k, hk⟩ := hp u
  have hiter : ∀ m, (p^[m] u = u ∨ p^[m] u = c) ∧ (p^[m] c = u ∨ p^[m] c = c) := fun m ↦ by
    induction m with
    | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hpu, hpc]; exact ⟨ih.2, ih.1⟩
  exact (hiter k).1.elim (fun h ↦ hu (h.symm.trans hk)) (fun h ↦ hc (h.symm.trans hk))

theorem three_le_ncard_neighborSet_graphOfParentMap {V : Type*} [Finite V] {r : V} {p : V → V}
    (hp : ∀ v : V, ∃ k, p^[k] v = r) {u c₁ c₂ : V} (hu : u ≠ r) (hc₁ : c₁ ≠ r) (hc₂ : c₂ ≠ r)
    (hc₁₂ : c₁ ≠ c₂) (hp₁ : p c₁ = u) (hp₂ : p c₂ = u) :
    3 ≤ ((SimpleGraph.graphOfParentMap p).neighborSet u).ncard := by
  classical
  have hpu_ne := ne_self_of_ne_root hp hu
  have hpu_c₁ : p u ≠ c₁ := fun h ↦ not_two_cycle_of_ne_root hp hu hc₁ h hp₁
  have hpu_c₂ : p u ≠ c₂ := fun h ↦ not_two_cycle_of_ne_root hp hu hc₂ h hp₂
  have hsub : (({p u, c₁, c₂} : Finset V) : Set V) ⊆
      (SimpleGraph.graphOfParentMap p).neighborSet u := fun x hx ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hpu_ne.symm, Or.inl rfl⟩
    · exact ⟨fun h ↦ hpu_ne ((congrArg p h).trans hp₁), Or.inr hp₁⟩
    · exact ⟨fun h ↦ hpu_ne ((congrArg p h).trans hp₂), Or.inr hp₂⟩
  have hcard : ({p u, c₁, c₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpu_c₁, hpu_c₂]),
      Finset.card_insert_of_notMem (by simp [hc₁₂]), Finset.card_singleton]
  calc 3 = (({p u, c₁, c₂} : Finset V) : Set V).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ ((SimpleGraph.graphOfParentMap p).neighborSet u).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Construct a `RawGregTree n` from a finite unlabelled index type `W` and a parent map `p` on
`LabVert n ⊕ W` fixing `.inl (rootVert hn)`. -/
noncomputable def mkRaw {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W))
    (hp0 : p (.inl (rootVert hn)) = .inl (rootVert hn))
    (hp : ∀ v : LabVert n ⊕ W, ∃ k, p^[k] v = .inl (rootVert hn))
    (hdeg : ∀ w : W, ∃ c₁ c₂ : LabVert n ⊕ W,
      c₁ ≠ c₂ ∧ c₁ ≠ .inl (rootVert hn) ∧ c₂ ≠ .inl (rootVert hn) ∧
        p c₁ = .inr w ∧ p c₂ = .inr w) : RawGregTree n := by
  let eqv : LabVert n ⊕ W ≃ GregVert n (Fintype.card W) :=
    Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin W)
  let pG : GregVert n (Fintype.card W) → GregVert n (Fintype.card W) :=
    fun x ↦ eqv (p (eqv.symm x))
  have hpG0 : pG (.inl (rootVert hn)) = .inl (rootVert hn) := by
    change eqv (p (.inl (rootVert hn))) = .inl (rootVert hn); rw [hp0]; rfl
  have hpG_iter : ∀ k x, pG^[k] x = eqv (p^[k] (eqv.symm x)) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', ih]
      change eqv (p (eqv.symm (eqv (p^[k] (eqv.symm x))))) = _
      rw [Equiv.symm_apply_apply, ← Function.iterate_succ_apply' p]
  have hpG : ∀ x, ∃ k, pG^[k] x = .inl (rootVert hn) := fun x ↦ by
    obtain ⟨k, hk⟩ := hp (eqv.symm x); exact ⟨k, by rw [hpG_iter, hk]; rfl⟩
  refine RawGregTree.ofUnbounded (Fintype.card W) (SimpleGraph.graphOfParentMap pG)
    (SimpleGraph.isTree_graphOfParentMap hpG0 hpG) fun k ↦ ?_
  obtain ⟨c₁, c₂, hc₁₂, hc₁r, hc₂r, hp₁, hp₂⟩ := hdeg ((Fintype.equivFin W).symm k)
  refine three_le_ncard_neighborSet_graphOfParentMap hpG (by intro h; cases h)
    (fun h ↦ hc₁r (eqv.injective h)) (fun h ↦ hc₂r (eqv.injective h))
    (fun h ↦ hc₁₂ (eqv.injective h)) ?_ ?_
  · dsimp [pG]; rw [Equiv.symm_apply_apply, hp₁]; simp [eqv]
  · dsimp [pG]; rw [Equiv.symm_apply_apply, hp₂]; simp [eqv]

/-- Vertex bijection `LabVert n ⊕ W ≃ GregVert n (mkRaw ...).unl` for `mkRaw`. -/
noncomputable def mkRawEquiv {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W))
    (hp0 : p (.inl (rootVert hn)) = .inl (rootVert hn)) (hp : _) (hdeg : _) :
    (LabVert n ⊕ W) ≃ GregVert n (mkRaw hn W p hp0 hp hdeg).unl :=
  Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin W)

@[simp] theorem mkRaw_unl {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _) :
    (mkRaw hn W p hp0 hp hdeg).unl = Fintype.card W := by rfl

@[simp] theorem mkRawEquiv_inl {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _) (i : LabVert n) :
    mkRawEquiv hn W p hp0 hp hdeg (.inl i) = .inl i := by rfl

@[simp] theorem mkRawEquiv_symm_inl {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _) (i : LabVert n) :
    (mkRawEquiv hn W p hp0 hp hdeg).symm (.inl i) = .inl i :=
  (Equiv.symm_apply_eq _).mpr (mkRawEquiv_inl hn W p hp0 hp hdeg i).symm

/-- Graph isomorphism between `graphOfParentMap p` and `(mkRaw ...).graph`. -/
noncomputable def mkRawGraphIso {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _) :
    SimpleGraph.graphOfParentMap p ≃g (mkRaw hn W p hp0 hp hdeg).graph :=
  isoOfParentMapEquiv (mkRawEquiv hn W p hp0 hp hdeg) fun v ↦ by
    let eqv : LabVert n ⊕ W ≃ GregVert n (Fintype.card W) :=
      Equiv.sumCongr (Equiv.refl (LabVert n)) (Fintype.equivFin W)
    change eqv (p (eqv.symm (eqv v))) = eqv (p v)
    rw [Equiv.symm_apply_apply]

private theorem mkRaw_support_uniquePath {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _)
    (v : LabVert n ⊕ W) :
    ((mkRaw hn W p hp0 hp hdeg).isTree.uniquePath
        (mkRaw hn W p hp0 hp hdeg).root (mkRawGraphIso hn W p hp0 hp hdeg v)).support =
      ((SimpleGraph.isTree_graphOfParentMap hp0 hp).uniquePath (.inl (rootVert hn)) v).support.map
        (mkRawGraphIso hn W p hp0 hp hdeg) := by
  let R := mkRaw hn W p hp0 hp hdeg
  let φ := mkRawGraphIso hn W p hp0 hp hdeg
  have hTP := SimpleGraph.isTree_graphOfParentMap hp0 hp
  have hwalk : R.isTree.uniquePath (φ.toHom (.inl (rootVert hn))) (φ.toHom v) =
      (hTP.uniquePath (.inl (rootVert hn)) v).map φ.toHom :=
    (R.isTree.uniquePath_eq_of_isPath
      ((hTP.uniquePath_isPath (.inl (rootVert hn)) v).map φ.injective)).symm
  change (R.isTree.uniquePath (φ.toHom (.inl (rootVert hn))) (φ.toHom v)).support = _
  rw [hwalk, SimpleGraph.Walk.support_map]; rfl

theorem mkRaw_parent_apply {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _) (v : LabVert n ⊕ W) :
    (mkRaw hn W p hp0 hp hdeg).parent (mkRawEquiv hn W p hp0 hp hdeg v) =
      mkRawEquiv hn W p hp0 hp hdeg (p v) := by
  let R := mkRaw hn W p hp0 hp hdeg; let eqv := mkRawEquiv hn W p hp0 hp hdeg
  let φ := mkRawGraphIso hn W p hp0 hp hdeg
  have hTP := SimpleGraph.isTree_graphOfParentMap hp0 hp
  rcases eq_or_ne v (.inl (rootVert hn)) with rfl | hne
  · have hr : eqv (.inl (rootVert hn)) = R.root := rfl
    rw [hr, R.parent_root, ← hr, hp0]
  · have hne' : eqv v ≠ R.root := fun h ↦ hne (eqv.injective h)
    rw [R.parent_def, R.isTree.treeParent_eq_iff hne', R.isTree.isChild_def,
      R.isTree.isAncestor_def]
    refine ⟨φ.map_rel_iff.mpr ⟨ne_self_of_ne_root hp hne, Or.inr rfl⟩, ?_⟩
    change φ (p v) ∈ (R.isTree.uniquePath R.root (φ v)).support
    rw [mkRaw_support_uniquePath, List.mem_map_of_injective φ.injective]
    exact (hTP.isAncestor_def _ _ _).mp
      ((isAncestor_graphOfParentMap_iff hp0 hp).mpr ⟨1, by simp⟩)

theorem mkRaw_mem_children_iff {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _)
    (u v : LabVert n ⊕ W) :
    mkRawEquiv hn W p hp0 hp hdeg v ∈
        (mkRaw hn W p hp0 hp hdeg).children (mkRawEquiv hn W p hp0 hp hdeg u) ↔
      v ≠ .inl (rootVert hn) ∧ p v = u := by
  let R := mkRaw hn W p hp0 hp hdeg; let eqv := mkRawEquiv hn W p hp0 hp hdeg
  rw [R.mem_children_iff]
  rcases eq_or_ne v (.inl (rootVert hn)) with rfl | hne
  · have hroot : eqv (.inl (rootVert hn)) = R.root := rfl
    rw [hroot]; exact ⟨fun h ↦ absurd rfl h.ne_root, fun ⟨h, _⟩ ↦ absurd rfl h⟩
  · have hne' : eqv v ≠ R.root := fun h ↦ hne (eqv.injective h)
    rw [← R.isTree.treeParent_eq_iff hne', ← R.parent_def, mkRaw_parent_apply, eqv.injective.eq_iff]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem mkRaw_mem_descendants_iff {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _)
    (u v : LabVert n ⊕ W) :
    mkRawEquiv hn W p hp0 hp hdeg v ∈
        (mkRaw hn W p hp0 hp hdeg).descendants (mkRawEquiv hn W p hp0 hp hdeg u) ↔
      ∃ k : ℕ, p^[k] v = u := by
  let R := mkRaw hn W p hp0 hp hdeg; let hTP := SimpleGraph.isTree_graphOfParentMap hp0 hp
  let φ := mkRawGraphIso hn W p hp0 hp hdeg
  rw [R.mem_descendants_iff, R.isTree.isAncestor_def]
  change φ u ∈ (R.isTree.uniquePath R.root (φ v)).support ↔ _
  rw [mkRaw_support_uniquePath, List.mem_map_of_injective φ.injective,
    ← hTP.isAncestor_def, isAncestor_graphOfParentMap_iff hp0 hp]

theorem mkRaw_beta_eq_of {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _)
    {u : LabVert n ⊕ W} {m : ℕ}
    (hex : ∃ i : LabVert n, (∃ k : ℕ, p^[k] (.inl i) = u) ∧ i.1 = m)
    (hmin : ∀ i : LabVert n, (∃ k : ℕ, p^[k] (.inl i) = u) → m ≤ i.1) :
    (mkRaw hn W p hp0 hp hdeg).beta (mkRawEquiv hn W p hp0 hp hdeg u) = m := by
  rw [RawGregTree.beta_eq_iff]; refine ⟨?_, fun i hi ↦ hmin i ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hex
    exact ⟨i, (mkRawEquiv_inl hn W p hp0 hp hdeg i ▸
      (mkRaw_mem_descendants_iff hn W p hp0 hp hdeg u (.inl i)).mpr hi), rfl⟩
  · rw [← mkRawEquiv_inl hn W p hp0 hp hdeg i,
      mkRaw_mem_descendants_iff hn W p hp0 hp hdeg u (.inl i)] at hi
    exact hi

theorem mkRaw_iso_of_equiv {n : ℕ} (hn₁ hn₂ : 1 ≤ n) (W₁ W₂ : Type*) [Fintype W₁] [Fintype W₂]
    (p₁ : (LabVert n ⊕ W₁) → (LabVert n ⊕ W₁)) (hp₁0 : _) (hp₁ : _) (hdeg₁ : _)
    (p₂ : (LabVert n ⊕ W₂) → (LabVert n ⊕ W₂)) (hp₂0 : _) (hp₂ : _) (hdeg₂ : _)
    (f : (LabVert n ⊕ W₁) ≃ (LabVert n ⊕ W₂)) (hf_inl : ∀ i : LabVert n, f (.inl i) = .inl i)
    (hcomm : ∀ v, p₂ (f v) = f (p₁ v)) :
    (mkRaw hn₁ W₁ p₁ hp₁0 hp₁ hdeg₁).Iso (mkRaw hn₂ W₂ p₂ hp₂0 hp₂ hdeg₂) := by
  rw [RawGregTree.iso_iff]
  refine ⟨(mkRawGraphIso hn₁ W₁ p₁ hp₁0 hp₁ hdeg₁).symm.trans
    ((isoOfParentMapEquiv f hcomm).trans (mkRawGraphIso hn₂ W₂ p₂ hp₂0 hp₂ hdeg₂)), fun i ↦ ?_⟩
  change mkRawEquiv hn₂ W₂ p₂ hp₂0 hp₂ hdeg₂
    (f ((mkRawEquiv hn₁ W₁ p₁ hp₁0 hp₁ hdeg₁).symm (.inl i))) = .inl i
  rw [mkRawEquiv_symm_inl, hf_inl i, mkRawEquiv_inl]

theorem mkRaw_iso_rawGregTree {n : ℕ} (hn : 1 ≤ n) (W : Type*) [Fintype W]
    (p : (LabVert n ⊕ W) → (LabVert n ⊕ W)) (hp0 : _) (hp : _) (hdeg : _)
    (R : RawGregTree n) (f : (LabVert n ⊕ W) ≃ GregVert n R.unl)
    (hf_inl : ∀ i : LabVert n, f (.inl i) = .inl i) (hcomm : ∀ v, R.parent (f v) = f (p v)) :
    (mkRaw hn W p hp0 hp hdeg).Iso R := by
  let isoR : SimpleGraph.graphOfParentMap R.parent ≃g R.graph :=
    ⟨Equiv.refl _, fun {u v} ↦ Iff.of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj
      (rawGregTree_graph_eq_graphOfParentMap R)) u) v)⟩
  rw [RawGregTree.iso_iff]
  exact ⟨(mkRawGraphIso hn W p hp0 hp hdeg).symm.trans
    ((isoOfParentMapEquiv f hcomm).trans isoR), fun i ↦ hf_inl i⟩

end PhiTree

end ParentMapGregHelpers

end Papers.arxiv_1905_02083

end
