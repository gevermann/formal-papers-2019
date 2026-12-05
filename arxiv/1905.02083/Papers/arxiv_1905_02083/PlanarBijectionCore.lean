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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core Vertex Sets and Single-Step Operations for the Planar–Cayley Bijection

This module provides the foundational definitions and single-step redex invariants for Section 5
of Lucas Randazzo, *"Arboretum for a generalization of Ramanujan polynomials"*
(`arXiv:1905.02083v1`), supporting `Papers/arxiv_1905_02083/PlanarBijectionStep.lean` and
`Papers/arxiv_1905_02083/PlanarBijection.lean`.

## Main declarations

- `eldVerts`, `youngVerts`, `imppVerts`: vertex-label `Finset ℕ` sets of elder, non-root younger,
  and improper-parent vertices in an `OrderedTree ℕ`, with cardinality identities
  `card_eldVerts` and `card_imppVerts`, disjointness `disjoint_eldVerts_youngVerts`, and union
  `eldVerts_union_youngVerts`.
- `zetaAt`, `zetaInvAt`: single-step operations $\zeta_i$ and $\zeta_i^{-1}$ on `OrderedTree ℕ`,
  together with `TreeCtx` and `redex_invariants`.

## Source correspondence

- `greg.tex` (Section 5, Definition 5.2, Figure 4, `figures/{zetanal,zeta,zeta2}.tex`):
  vertex sets `\mathrm{eld}`, `\mathrm{young}`, `\mathrm{impp}` and single-step surgery `\zeta_i`,
  `\zeta_i^{-1}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Vertex-Level Sets on `OrderedTree ℕ` -/

section VertexSets

/-- Labels of elder siblings in a child list `cs`. -/
def elderListVerts : List (OrderedTree ℕ) → Finset ℕ
  | [] => ∅
  | c :: cs => (if ∃ d ∈ cs, minDesc d < minDesc c then {c.label} else ∅) ∪ elderListVerts cs

/-- Labels of younger siblings in a child list `cs`. -/
def youngListVerts : List (OrderedTree ℕ) → Finset ℕ
  | [] => ∅
  | c :: cs => (if ∀ d ∈ cs, minDesc c ≤ minDesc d then {c.label} else ∅) ∪ youngListVerts cs

@[simp, grind =] theorem elderListVerts_nil : elderListVerts [] = ∅ := by rfl
@[simp, grind =] theorem elderListVerts_cons (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    elderListVerts (c :: cs) =
      (if ∃ d ∈ cs, minDesc d < minDesc c then {c.label} else ∅) ∪ elderListVerts cs := by rfl
@[simp, grind =] theorem youngListVerts_nil : youngListVerts [] = ∅ := by rfl
@[simp, grind =] theorem youngListVerts_cons (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    youngListVerts (c :: cs) =
      (if ∀ d ∈ cs, minDesc c ≤ minDesc d then {c.label} else ∅) ∪ youngListVerts cs := by rfl

mutual
  /-- Labels of elder vertices in `t`. -/
  def eldVerts : OrderedTree ℕ → Finset ℕ
    | .node _ cs => elderListVerts cs ∪ eldVertsList cs

  /-- Auxiliary union of `eldVerts` across a list of child subtrees. -/
  def eldVertsList : List (OrderedTree ℕ) → Finset ℕ
    | [] => ∅
    | c :: cs => eldVerts c ∪ eldVertsList cs
end

mutual
  /-- Labels of non-root younger vertices in `t` (vertices that are a younger child of their
  parent). -/
  def youngVerts : OrderedTree ℕ → Finset ℕ
    | .node _ cs => youngListVerts cs ∪ youngVertsList cs

  /-- Auxiliary union of `youngVerts` across a list of child subtrees. -/
  def youngVertsList : List (OrderedTree ℕ) → Finset ℕ
    | [] => ∅
    | c :: cs => youngVerts c ∪ youngVertsList cs
end

mutual
  /-- Labels of improper parents in `t`. -/
  def imppVerts : OrderedTree ℕ → Finset ℕ
    | .node l cs =>
      (if IsImproperParent (.node l cs) then {l} else ∅) ∪ imppVertsList cs

  /-- Auxiliary union of `imppVerts` across a list of child subtrees. -/
  def imppVertsList : List (OrderedTree ℕ) → Finset ℕ
    | [] => ∅
    | c :: cs => imppVerts c ∪ imppVertsList cs
end

private theorem eldVertsList_eq_biUnion :
    ∀ cs : List (OrderedTree ℕ), eldVertsList cs = cs.toFinset.biUnion eldVerts
  | [] => by simp [eldVertsList]
  | c :: cs => by simp only [eldVertsList, List.toFinset_cons, Finset.biUnion_insert,
      eldVertsList_eq_biUnion cs]

private theorem youngVertsList_eq_biUnion :
    ∀ cs : List (OrderedTree ℕ), youngVertsList cs = cs.toFinset.biUnion youngVerts
  | [] => by simp [youngVertsList]
  | c :: cs => by simp only [youngVertsList, List.toFinset_cons, Finset.biUnion_insert,
      youngVertsList_eq_biUnion cs]

private theorem imppVertsList_eq_biUnion :
    ∀ cs : List (OrderedTree ℕ), imppVertsList cs = cs.toFinset.biUnion imppVerts
  | [] => by simp [imppVertsList]
  | c :: cs => by simp only [imppVertsList, List.toFinset_cons, Finset.biUnion_insert,
      imppVertsList_eq_biUnion cs]

/-- Definitional characterization of `eldVerts`. -/
theorem eldVerts_def (t : OrderedTree ℕ) :
    eldVerts t = elderListVerts t.children ∪ t.children.toFinset.biUnion eldVerts := by
  cases t with | node l cs => rw [eldVerts, eldVertsList_eq_biUnion]; rfl

/-- Definitional characterization of `youngVerts`. -/
theorem youngVerts_def (t : OrderedTree ℕ) :
    youngVerts t = youngListVerts t.children ∪ t.children.toFinset.biUnion youngVerts := by
  cases t with | node l cs => rw [youngVerts, youngVertsList_eq_biUnion]; rfl

/-- Definitional characterization of `imppVerts`. -/
theorem imppVerts_def (t : OrderedTree ℕ) :
    imppVerts t =
      (if IsImproperParent t then {t.label} else ∅) ∪ t.children.toFinset.biUnion imppVerts := by
  cases t with | node l cs => rw [imppVerts, imppVertsList_eq_biUnion]; rfl

@[simp, grind =] theorem eldVerts_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    eldVerts (.node l cs) = elderListVerts cs ∪ cs.toFinset.biUnion eldVerts := by
  rw [eldVerts, eldVertsList_eq_biUnion]

@[simp, grind =] theorem youngVerts_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    youngVerts (.node l cs) = youngListVerts cs ∪ cs.toFinset.biUnion youngVerts := by
  rw [youngVerts, youngVertsList_eq_biUnion]

@[simp, grind =] theorem imppVerts_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    imppVerts (.node l cs) =
      (if IsImproperParent (.node l cs) then {l} else ∅) ∪ cs.toFinset.biUnion imppVerts := by
  rw [imppVerts, imppVertsList_eq_biUnion]

private theorem nodup_children_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) :
    cs.Nodup :=
  hpw.imp (S := (· ≠ ·)) fun {a _} h hEq ↦
    h (OrderedTree.label_mem_preOrderLabels a) (hEq ▸ OrderedTree.label_mem_preOrderLabels _)

private theorem nodup_map_label_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) :
    (cs.map OrderedTree.label).Nodup :=
  List.pairwise_map.mpr (hpw.imp (S := fun a b ↦ a.label ≠ b.label) fun {a _} h hEq ↦
    h (OrderedTree.label_mem_preOrderLabels a) (hEq ▸ OrderedTree.label_mem_preOrderLabels _))

private theorem elderListVerts_subset_map_label :
    ∀ cs : List (OrderedTree ℕ), elderListVerts cs ⊆ (cs.map OrderedTree.label).toFinset
  | [], _ => by simp
  | c :: cs, x => by
    rw [elderListVerts_cons, Finset.mem_union]; rintro (hx1 | hx2)
    · split_ifs at hx1 <;> simp_all
    · have := elderListVerts_subset_map_label cs hx2; simp_all

private theorem youngListVerts_subset_map_label :
    ∀ cs : List (OrderedTree ℕ), youngListVerts cs ⊆ (cs.map OrderedTree.label).toFinset
  | [], _ => by simp
  | c :: cs, x => by
    rw [youngListVerts_cons, Finset.mem_union]; rintro (hx1 | hx2)
    · split_ifs at hx1 <;> simp_all
    · have := youngListVerts_subset_map_label cs hx2; simp_all

private theorem union_biUnion_subset_erase_label {r : ℕ} {cs : List (OrderedTree ℕ)}
    (hr_not : ∀ c ∈ cs, r ∉ c.preOrderLabels)
    {s : Finset ℕ} (hs : s ⊆ (cs.map OrderedTree.label).toFinset)
    {f : OrderedTree ℕ → Finset ℕ} (hf : ∀ c ∈ cs, f c ⊆ c.vertexFinset.erase c.label) :
    s ∪ cs.toFinset.biUnion f ⊆ (OrderedTree.node r cs).vertexFinset.erase r := by
  intro x hx; rw [Finset.mem_erase, OrderedTree.vertexFinset_node, Finset.mem_insert,
    Finset.mem_biUnion]
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · obtain ⟨c, hc, rfl⟩ := by simpa [List.mem_toFinset, List.mem_map] using hs hx1
    exact ⟨fun h ↦ hr_not c hc (h ▸ c.label_mem_preOrderLabels),
      Or.inr ⟨c, List.mem_toFinset.mpr hc, c.label_mem_vertexFinset⟩⟩
  · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx2
    have hc' := List.mem_toFinset.mp hc; have hsub := Finset.mem_erase.mp (hf c hc' hxc)
    exact ⟨fun h ↦ hr_not c hc' (h ▸ OrderedTree.mem_vertexFinset_iff.mp hsub.2),
      Or.inr ⟨c, hc, hsub.2⟩⟩

/-- Every vertex in `eldVerts t` is a non-root label of `t` when `t.IsDistinctLabels`. -/
theorem eldVerts_subset_erase_label {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    eldVerts t ⊆ t.vertexFinset.erase t.label := by
  induction t with | node r cs ih =>
    obtain ⟨hr_not, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [eldVerts_node, OrderedTree.label_node]
    exact union_biUnion_subset_erase_label hr_not (elderListVerts_subset_map_label cs)
      fun c hc ↦ ih c hc (hcs_d c hc)

/-- Every vertex in `youngVerts t` is a non-root label of `t` when `t.IsDistinctLabels`. -/
theorem youngVerts_subset_erase_label {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    youngVerts t ⊆ t.vertexFinset.erase t.label := by
  induction t with | node r cs ih =>
    obtain ⟨hr_not, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [youngVerts_node, OrderedTree.label_node]
    exact union_biUnion_subset_erase_label hr_not (youngListVerts_subset_map_label cs)
      fun c hc ↦ ih c hc (hcs_d c hc)

/-- Every vertex in `imppVerts t` belongs to `t.vertexFinset`. -/
theorem imppVerts_subset_vertexFinset (t : OrderedTree ℕ) : imppVerts t ⊆ t.vertexFinset := by
  induction t with | node r cs ih =>
    intro x hx; rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hx
    rw [OrderedTree.vertexFinset_node, Finset.mem_insert, Finset.mem_biUnion]
    rcases hx with hx1 | ⟨c, hc, hxc⟩
    · split_ifs at hx1 <;> simp_all
    · exact Or.inr ⟨c, hc, ih c (List.mem_toFinset.mp hc) hxc⟩

private theorem disjoint_elderListVerts_youngListVerts {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) :
    Disjoint (elderListVerts cs) (youngListVerts cs) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hnodup := nodup_map_label_of_pairwise hpw
    rw [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have hnot : c.label ∉ (cs.map OrderedTree.label).toFinset := by simpa using hnodup.1
    rw [elderListVerts_cons, youngListVerts_cons]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ih (List.pairwise_cons.mp hpw).2⟩⟩
    · split_ifs with h1 h2
      · obtain ⟨d, hd, hlt⟩ := h1; have := h2 d hd; omega
      · simp
      · simp
      · simp
    · split_ifs
      · exact Finset.disjoint_singleton_left.mpr fun h ↦
          hnot (youngListVerts_subset_map_label cs h)
      · simp
    · split_ifs
      · exact Finset.disjoint_singleton_right.mpr fun h ↦
          hnot (elderListVerts_subset_map_label cs h)
      · simp

private theorem disjoint_label_of_erase_sub {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
    {f : OrderedTree ℕ → Finset ℕ}
    (hf : ∀ c ∈ cs, f c ⊆ c.vertexFinset.erase c.label) :
    Disjoint (cs.map OrderedTree.label).toFinset (cs.toFinset.biUnion f) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  obtain ⟨c, hc, rfl⟩ := by simpa [List.mem_toFinset, List.mem_map] using hx1
  obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hx2
  have hd' := List.mem_toFinset.mp hd; have hsub := Finset.mem_erase.mp (hf d hd' hxd)
  by_cases hcd : c = d
  · subst hcd; exact hsub.1 rfl
  · exact hpw.forall hc hd' hcd (OrderedTree.label_mem_preOrderLabels c)
      (OrderedTree.mem_vertexFinset_iff.mp hsub.2)

private theorem pairwiseDisjoint_biUnion_of_subset {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
    {f : OrderedTree ℕ → Finset ℕ} (hf : ∀ c ∈ cs, f c ⊆ c.vertexFinset) :
    (cs.toFinset : Set (OrderedTree ℕ)).PairwiseDisjoint f := by
  intro c₁ hc₁ c₂ hc₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro x hx₁ hx₂; have hc₁' := List.mem_toFinset.mp hc₁; have hc₂' := List.mem_toFinset.mp hc₂
  exact hpw.forall hc₁' hc₂' hne (OrderedTree.mem_vertexFinset_iff.mp (hf c₁ hc₁' hx₁))
    (OrderedTree.mem_vertexFinset_iff.mp (hf c₂ hc₂' hx₂))

/-- Elder vertices and non-root younger vertices are disjoint when `t.IsDistinctLabels`. -/
theorem disjoint_eldVerts_youngVerts {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    Disjoint (eldVerts t) (youngVerts t) := by
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [eldVerts_node, youngVerts_node]
    have h4 : Disjoint (cs.toFinset.biUnion eldVerts) (cs.toFinset.biUnion youngVerts) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨d, hd_m, hxd⟩ := Finset.mem_biUnion.mp hx2
      have hc' := List.mem_toFinset.mp hc; have hd' := List.mem_toFinset.mp hd_m
      by_cases hcd : c = d
      · subst hcd; exact Finset.disjoint_left.mp (ih c hc' (hcs_d c hc')) hxc hxd
      · exact hpw.forall hc' hd' hcd
          (OrderedTree.mem_vertexFinset_iff.mp
            (Finset.mem_of_mem_erase (eldVerts_subset_erase_label (hcs_d c hc') hxc)))
          (OrderedTree.mem_vertexFinset_iff.mp
            (Finset.mem_of_mem_erase (youngVerts_subset_erase_label (hcs_d d hd') hxd)))
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨disjoint_elderListVerts_youngListVerts hpw,
        (disjoint_label_of_erase_sub hpw fun c hc ↦
          youngVerts_subset_erase_label (hcs_d c hc)).mono_left
          (elderListVerts_subset_map_label cs)⟩,
       Finset.disjoint_union_right.mpr ⟨(disjoint_label_of_erase_sub hpw fun c hc ↦
          eldVerts_subset_erase_label (hcs_d c hc)).symm.mono_right
          (youngListVerts_subset_map_label cs), h4⟩⟩

private theorem elderListVerts_union_youngListVerts (cs : List (OrderedTree ℕ)) :
    elderListVerts cs ∪ youngListVerts cs = (cs.map OrderedTree.label).toFinset := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [elderListVerts_cons, youngListVerts_cons, List.map_cons, List.toFinset_cons]
    have hsplit : (if ∃ d ∈ cs, minDesc d < minDesc c then ({c.label} : Finset ℕ) else ∅) ∪
        (if ∀ d ∈ cs, minDesc c ≤ minDesc d then {c.label} else ∅) = {c.label} := by
      by_cases h1 : ∃ d ∈ cs, minDesc d < minDesc c
      · have h2 : ¬ (∀ d ∈ cs, minDesc c ≤ minDesc d) := fun h ↦ by
          obtain ⟨d, hd, hlt⟩ := h1; exact absurd (h d hd) (not_le.mpr hlt)
        simp [h1]
      · have h2 : ∀ d ∈ cs, minDesc c ≤ minDesc d := fun d hd ↦ by
          by_contra hlt; exact h1 ⟨d, hd, lt_of_not_ge hlt⟩
        simp [h1]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    have h1 := congrArg (x ∈ ·) hsplit; have h2 := congrArg (x ∈ ·) ih
    simp only [Finset.mem_union, Finset.mem_singleton] at h1 h2; tauto

/-- Every non-root vertex of a distinct-label tree is either elder or non-root younger. -/
theorem eldVerts_union_youngVerts {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    eldVerts t ∪ youngVerts t = t.vertexFinset.erase t.label := by
  refine Finset.Subset.antisymm (Finset.union_subset (eldVerts_subset_erase_label hd)
    (youngVerts_subset_erase_label hd)) ?_
  intro x hx
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [Finset.mem_erase, OrderedTree.label_node, OrderedTree.vertexFinset_node,
      Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with ⟨hxr, rfl | ⟨c, hc, hxc⟩⟩
    · exact absurd rfl hxr
    · have hc' := List.mem_toFinset.mp hc
      by_cases hxc_lab : x = c.label
      · have hmem : x ∈ elderListVerts cs ∪ youngListVerts cs := by
          rw [elderListVerts_union_youngListVerts, List.mem_toFinset, List.mem_map]
          exact ⟨c, hc', hxc_lab.symm⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact Finset.mem_union_left _ (by rw [eldVerts_node]; exact Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _
            (by rw [youngVerts_node]; exact Finset.mem_union_left _ h2)
      · have hmem := ih c hc' (hcs_d c hc') (Finset.mem_erase.mpr ⟨hxc_lab, hxc⟩)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact Finset.mem_union_left _ (by
            rw [eldVerts_node]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, h1⟩))
        · exact Finset.mem_union_right _ (by
            rw [youngVerts_node]; exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨c, hc, h2⟩))

private theorem card_elderListVerts {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) :
    (elderListVerts cs).card = elderListCount cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hnodup := nodup_map_label_of_pairwise hpw
    rw [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have hnot : c.label ∉ elderListVerts cs := fun h ↦
      hnodup.1 (by simpa using elderListVerts_subset_map_label cs h)
    rw [elderListVerts_cons, elderListCount_cons, ← ih (List.pairwise_cons.mp hpw).2]
    split_ifs
    · rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot, Nat.add_comm]
    · simp

/-- Cardinality of `eldVerts t` equals `eld t` when `t.IsDistinctLabels`. -/
theorem card_eldVerts {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    (eldVerts t).card = eld t := by
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    have hdisj := (disjoint_label_of_erase_sub hpw fun c hc ↦
      eldVerts_subset_erase_label (hcs_d c hc)).mono_left (elderListVerts_subset_map_label cs)
    have hpw_disj := pairwiseDisjoint_biUnion_of_subset hpw fun c hc ↦
      (eldVerts_subset_erase_label (hcs_d c hc)).trans (Finset.erase_subset _ _)
    rw [eldVerts_node, eld_node, Finset.card_union_of_disjoint hdisj,
      card_elderListVerts hpw, Finset.card_biUnion hpw_disj]
    congr 1; rw [Finset.sum_congr rfl fun c hc ↦
      ih c (List.mem_toFinset.mp hc) (hcs_d c (List.mem_toFinset.mp hc)),
      List.sum_toFinset _ (nodup_children_of_pairwise hpw)]

/-- Cardinality of `imppVerts t` equals `impp t` when `t.IsDistinctLabels`. -/
theorem card_imppVerts {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    (imppVerts t).card = impp t := by
  induction t with | node r cs ih =>
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    have hdisj_root : Disjoint (if IsImproperParent (.node r cs) then ({r} : Finset ℕ) else ∅)
        (cs.toFinset.biUnion imppVerts) := by
      split_ifs
      · rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
        rintro ⟨c, hc, hrc⟩; exact hr_not c (List.mem_toFinset.mp hc)
          (OrderedTree.mem_vertexFinset_iff.mp (imppVerts_subset_vertexFinset c hrc))
      · exact Finset.disjoint_empty_left _
    have hpw_disj := pairwiseDisjoint_biUnion_of_subset hpw fun c _ ↦
      imppVerts_subset_vertexFinset c
    rw [imppVerts_node, impp_node, Finset.card_union_of_disjoint hdisj_root,
      Finset.card_biUnion hpw_disj]
    congr 1
    · split_ifs <;> simp
    · rw [Finset.sum_congr rfl fun c hc ↦
        ih c (List.mem_toFinset.mp hc) (hcs_d c (List.mem_toFinset.mp hc)),
        List.sum_toFinset _ (nodup_children_of_pairwise hpw)]

/-- Membership in `imppVerts t` characterized via subtrees of `t`. -/
theorem mem_imppVerts_iff {t : OrderedTree ℕ} {x : ℕ} :
    x ∈ imppVerts t ↔ ∃ s ∈ t.subtrees, s.label = x ∧ IsImproperParent s := by
  induction t with | node r cs ih =>
    rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion]
    simp only [OrderedTree.mem_subtrees_node, List.mem_toFinset]; constructor
    · rintro (hx | ⟨c, hc, hxc⟩)
      · split_ifs at hx with h
        · rw [Finset.mem_singleton] at hx; exact ⟨.node r cs, Or.inl rfl, hx.symm, h⟩
        · simp at hx
      · obtain ⟨s, hs, hsl, hsp⟩ := (ih c hc).mp hxc; exact ⟨s, Or.inr ⟨c, hc, hs⟩, hsl, hsp⟩
    · rintro ⟨s, rfl | ⟨c, hc, hs⟩, hsl, hsp⟩
      · refine Or.inl ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsp h, Finset.mem_singleton]; exact hsl.symm
      · exact Or.inr ⟨c, hc, (ih c hc).mpr ⟨s, hs, hsl, hsp⟩⟩

/-- Membership in `imppVerts t` characterized by `minDesc s ≠ x` via `isImproperParent_iff`. -/
theorem mem_imppVerts_iff_minDesc_ne {t : OrderedTree ℕ} {x : ℕ} :
    x ∈ imppVerts t ↔ ∃ s ∈ t.subtrees, s.label = x ∧ minDesc s ≠ x := by
  rw [mem_imppVerts_iff]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hl, hp⟩ ↦ ⟨hl, hl ▸ (isImproperParent_iff s).mp hp⟩,
      fun ⟨hl, hne⟩ ↦ ⟨hl, (isImproperParent_iff s).mpr (hl ▸ hne)⟩⟩

/-- In any `PlanarTree n`, the root `1` is never an improper parent (`1 ∉ imppVerts t.1`). -/
theorem notMem_imppVerts_root_of_planar {n : ℕ} (t : PlanarTree n) : 1 ∉ imppVerts t.1 := by
  intro hmem; rcases t with ⟨⟨r, cs⟩, hl, hd, hv⟩; rw [OrderedTree.label_node] at hl; subst hl
  rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hmem
  rcases hmem with h1 | ⟨c, hc, hxc⟩
  · split_ifs at h1 with hip
    · have hmem_v := OrderedTree.mem_vertexFinset_iff.mpr (minDesc_mem_preOrderLabels (.node 1 cs))
      rw [hv, Finset.mem_Icc] at hmem_v
      have hne := (isImproperParent_iff (.node 1 cs)).mp hip
      have hle := minDesc_le_label (.node 1 cs)
      rw [OrderedTree.label_node] at hle hne; omega
    · simp at h1
  · exact (OrderedTree.isDistinctLabels_node_iff.mp hd).1 c (List.mem_toFinset.mp hc)
      (OrderedTree.mem_vertexFinset_iff.mp (imppVerts_subset_vertexFinset c hxc))

/-- If `eld t = 0` and `t.IsDistinctLabels`, then `eldVerts t = ∅`. -/
theorem eldVerts_eq_empty_of_eld_eq_zero {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (he : eld t = 0) : eldVerts t = ∅ := by
  rw [← Finset.card_eq_zero, card_eldVerts hd, he]

end VertexSets

/-! ### 2. Single-Step Operations `zetaAt` and `zetaInvAt` -/

section ZetaAt

/-- Splits `cs` at the first child whose `minDesc` equals `m`. -/
def splitMinChild (m : ℕ) :
    List (OrderedTree ℕ) → Option (List (OrderedTree ℕ) × OrderedTree ℕ × List (OrderedTree ℕ))
  | [] => none
  | c :: cs =>
    if minDesc c = m then some ([], c, cs)
    else (splitMinChild m cs).map fun (pre, k, suf) ↦ (c :: pre, k, suf)

@[simp, grind =] theorem splitMinChild_nil (m : ℕ) : splitMinChild m [] = none := by rfl

@[simp, grind =] theorem splitMinChild_cons (m : ℕ) (c : OrderedTree ℕ)
    (cs : List (OrderedTree ℕ)) :
    splitMinChild m (c :: cs) =
      if minDesc c = m then some ([], c, cs)
      else (splitMinChild m cs).map fun (pre, k, suf) ↦ (c :: pre, k, suf) := by rfl

/-- Splits `cs` at its first younger child (a child whose `minDesc` is at most that of every right
sibling). -/
def splitFirstYounger :
    List (OrderedTree ℕ) → Option (List (OrderedTree ℕ) × OrderedTree ℕ × List (OrderedTree ℕ))
  | [] => none
  | c :: cs =>
    if ∀ d ∈ cs, minDesc c ≤ minDesc d then some ([], c, cs)
    else (splitFirstYounger cs).map fun (pre, k, suf) ↦ (c :: pre, k, suf)

@[simp, grind =] theorem splitFirstYounger_nil : splitFirstYounger [] = none := by rfl

@[simp, grind =] theorem splitFirstYounger_cons (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    splitFirstYounger (c :: cs) =
      if ∀ d ∈ cs, minDesc c ≤ minDesc d then some ([], c, cs)
      else (splitFirstYounger cs).map fun (pre, k, suf) ↦ (c :: pre, k, suf) := by rfl

/-- Attempts the single-step `zetaAt` surgery on a direct child list `cs` for vertex label `i`,
returning `some cs'` when `i` appears as a direct child label in `cs`. -/
def zetaAtChildList (i : ℕ) : List (OrderedTree ℕ) → Option (List (OrderedTree ℕ))
  | [] => none
  | .node l cs_i :: rest =>
    if l = i then
      if ∀ d ∈ rest, minDesc (.node l cs_i) ≤ minDesc d then
        match splitMinChild (minDesc (.node l cs_i)) cs_i with
        | some (ipre, k, isuf) => some (.node l isuf :: ipre ++ k :: rest)
        | none => some (.node l cs_i :: rest)
      else some (.node l cs_i :: rest)
    else (zetaAtChildList i rest).map (.node l cs_i :: ·)

@[simp, grind =] theorem zetaAtChildList_nil (i : ℕ) : zetaAtChildList i [] = none := by rfl

@[simp, grind =] theorem zetaAtChildList_cons (i l : ℕ) (cs_i rest : List (OrderedTree ℕ)) :
    zetaAtChildList i (.node l cs_i :: rest) =
      if l = i then
        if ∀ d ∈ rest, minDesc (.node l cs_i) ≤ minDesc d then
          match splitMinChild (minDesc (.node l cs_i)) cs_i with
          | some (ipre, k, isuf) => some (.node l isuf :: ipre ++ k :: rest)
          | none => some (.node l cs_i :: rest)
        else some (.node l cs_i :: rest)
      else (zetaAtChildList i rest).map (.node l cs_i :: ·) := by rfl

/-- Attempts the single-step `zetaInvAt` surgery on a direct child list `cs` for vertex label `i`,
returning `some cs'` when `i` appears as a direct child label in `cs`. -/
def zetaInvAtChildList (i : ℕ) : List (OrderedTree ℕ) → Option (List (OrderedTree ℕ))
  | [] => none
  | .node l cs_i :: rest =>
    if l = i then
      if ∃ d ∈ rest, minDesc d < minDesc (.node l cs_i) then
        match splitFirstYounger rest with
        | some (epre, k, jsuf) => some (.node l (epre ++ k :: cs_i) :: jsuf)
        | none => some (.node l cs_i :: rest)
      else some (.node l cs_i :: rest)
    else (zetaInvAtChildList i rest).map (.node l cs_i :: ·)

@[simp, grind =] theorem zetaInvAtChildList_nil (i : ℕ) : zetaInvAtChildList i [] = none := by rfl

@[simp, grind =] theorem zetaInvAtChildList_cons (i l : ℕ) (cs_i rest : List (OrderedTree ℕ)) :
    zetaInvAtChildList i (.node l cs_i :: rest) =
      if l = i then
        if ∃ d ∈ rest, minDesc d < minDesc (.node l cs_i) then
          match splitFirstYounger rest with
          | some (epre, k, jsuf) => some (.node l (epre ++ k :: cs_i) :: jsuf)
          | none => some (.node l cs_i :: rest)
        else some (.node l cs_i :: rest)
      else (zetaInvAtChildList i rest).map (.node l cs_i :: ·) := by rfl

mutual
  /-- Single-step bijection `\zeta_i` on `OrderedTree ℕ`: when `i` is a non-root younger improper
  parent, detaches its minimum-`minDesc` child `k` and left siblings of `k` from `i` and attaches
  them directly to the right of `i` under `i`'s parent. -/
  def zetaAt (i : ℕ) : OrderedTree ℕ → OrderedTree ℕ
    | .node r cs =>
      match zetaAtChildList i cs with
      | some cs' => .node r cs'
      | none => .node r (zetaAtList i cs)

  /-- Auxiliary map applying `zetaAt i` across a list of child subtrees. -/
  def zetaAtList (i : ℕ) : List (OrderedTree ℕ) → List (OrderedTree ℕ)
    | [] => []
    | c :: cs => zetaAt i c :: zetaAtList i cs
end

mutual
  /-- Single-step inverse bijection `\zeta_i^{-1}` on `OrderedTree ℕ`: when `i` is an elder
  vertex, moves all right siblings of `i` up to and including the first younger right sibling to be
  the leftmost children of `i`. -/
  def zetaInvAt (i : ℕ) : OrderedTree ℕ → OrderedTree ℕ
    | .node r cs =>
      match zetaInvAtChildList i cs with
      | some cs' => .node r cs'
      | none => .node r (zetaInvAtList i cs)

  /-- Auxiliary map applying `zetaInvAt i` across a list of child subtrees. -/
  def zetaInvAtList (i : ℕ) : List (OrderedTree ℕ) → List (OrderedTree ℕ)
    | [] => []
    | c :: cs => zetaInvAt i c :: zetaInvAtList i cs
end

private theorem zetaAtList_eq_map (i : ℕ) :
    ∀ cs : List (OrderedTree ℕ), zetaAtList i cs = cs.map (zetaAt i)
  | [] => rfl
  | c :: cs => congrArg (zetaAt i c :: ·) (zetaAtList_eq_map i cs)

private theorem zetaInvAtList_eq_map (i : ℕ) :
    ∀ cs : List (OrderedTree ℕ), zetaInvAtList i cs = cs.map (zetaInvAt i)
  | [] => rfl
  | c :: cs => congrArg (zetaInvAt i c :: ·) (zetaInvAtList_eq_map i cs)

@[simp, grind =] theorem zetaAt_node (i r : ℕ) (cs : List (OrderedTree ℕ)) :
    zetaAt i (.node r cs) =
      match zetaAtChildList i cs with
      | some cs' => .node r cs'
      | none => .node r (cs.map (zetaAt i)) := by
  rw [zetaAt, zetaAtList_eq_map]; cases zetaAtChildList i cs <;> rfl

@[simp, grind =] theorem zetaInvAt_node (i r : ℕ) (cs : List (OrderedTree ℕ)) :
    zetaInvAt i (.node r cs) =
      match zetaInvAtChildList i cs with
      | some cs' => .node r cs'
      | none => .node r (cs.map (zetaInvAt i)) := by
  rw [zetaInvAt, zetaInvAtList_eq_map]; cases zetaInvAtChildList i cs <;> rfl

@[simp, grind =] theorem label_zetaAt (i : ℕ) (t : OrderedTree ℕ) :
    (zetaAt i t).label = t.label := by
  cases t with | node r cs =>
    rw [zetaAt_node]; cases zetaAtChildList i cs <;> rfl

@[simp, grind =] theorem label_zetaInvAt (i : ℕ) (u : OrderedTree ℕ) :
    (zetaInvAt i u).label = u.label := by
  cases u with | node r cs =>
    rw [zetaInvAt_node]; cases zetaInvAtChildList i cs <;> rfl

private theorem list_map_eq_self {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

/-- Splits `pre ++ k :: suf` at `k` when `minDesc k = m` and `pre` avoids `m`. -/
theorem splitMinChild_of_mem {m : ℕ} :
    ∀ {pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ},
      minDesc k = m → (∀ d ∈ pre, minDesc d ≠ m) →
      splitMinChild m (pre ++ k :: suf) = some (pre, k, suf)
  | [], suf, k, hk, _ => by simp [hk]
  | c :: pre, suf, k, hk, hpre => by
    have hc : minDesc c ≠ m := hpre c List.mem_cons_self
    have ih := splitMinChild_of_mem (suf := suf) hk fun d hd ↦ hpre d (List.mem_cons_of_mem c hd)
    simp [hc, ih]

/-- Splits `cs` at the first child whose `minDesc` equals that of `.node i cs`, given
`IsImproperParent (.node i cs)` and distinct labels. -/
theorem exists_splitMinChild_of_isImproperParent {i : ℕ} {cs : List (OrderedTree ℕ)}
    (hd : (OrderedTree.node i cs).IsDistinctLabels)
    (hip : IsImproperParent (.node i cs)) :
    ∃ pre suf k, cs = pre ++ k :: suf ∧
      minDesc k = minDesc (.node i cs) ∧ minDesc k < i ∧
      (∀ d ∈ pre ++ suf, minDesc k < minDesc d) ∧
      splitMinChild (minDesc (.node i cs)) cs = some (pre, k, suf) := by
  obtain ⟨_, _, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hne : minDesc (.node i cs) ≠ i := (isImproperParent_iff (.node i cs)).mp hip
  have hlt : minDesc (.node i cs) < i := lt_of_le_of_ne (minDesc_le_label (.node i cs)) hne
  rcases OrderedTree.mem_preOrderLabels_node_iff.mp (minDesc_mem_preOrderLabels (.node i cs)) with
      heq | ⟨c₀, hc₀, hmc₀⟩
  · exact absurd heq hne
  have hc₀_min : minDesc c₀ = minDesc (.node i cs) :=
    le_antisymm (minDesc_le_of_mem_preOrderLabels hmc₀) (minDesc_le_of_mem_children hc₀)
  have hgo : ∀ (l : List (OrderedTree ℕ)),
      (∃ c ∈ l, minDesc c = minDesc (.node i cs)) →
      ∃ pre suf k, l = pre ++ k :: suf ∧ minDesc k = minDesc (.node i cs) ∧
        (∀ d ∈ pre, minDesc d ≠ minDesc (.node i cs)) := by
    intro l hex; induction l with
    | nil => rcases hex with ⟨_, h, _⟩; exact nomatch h
    | cons x xs ih =>
      by_cases hx : minDesc x = minDesc (.node i cs)
      · exact ⟨[], xs, x, rfl, hx, fun _ h ↦ nomatch h⟩
      · have hex' : ∃ c ∈ xs, minDesc c = minDesc (.node i cs) := by
          rcases hex with ⟨c, hc, hcm⟩
          exact (List.mem_cons.mp hc).elim (fun h ↦ absurd (h ▸ hcm) hx) fun hxs ↦ ⟨c, hxs, hcm⟩
        obtain ⟨pre, suf, k, hxs, hk, hpre⟩ := ih hex'
        refine ⟨x :: pre, suf, k, by simp [hxs], hk, fun d hd' ↦ ?_⟩
        exact (List.mem_cons.mp hd').elim (fun h ↦ h ▸ hx) (hpre d)
  obtain ⟨pre, suf, k, hcs, hk, hpre⟩ := hgo cs ⟨c₀, hc₀, hc₀_min⟩
  have hpw' := hcs ▸ hpw
  have hall : ∀ d ∈ pre ++ suf, minDesc k < minDesc d := by
    intro d hd_mem
    have hd_cs : d ∈ cs := by rw [hcs]; rcases List.mem_append.mp hd_mem with h | h <;> simp [h]
    have hle_d : minDesc k ≤ minDesc d := hk ▸ minDesc_le_of_mem_children hd_cs
    have hdisj : List.Disjoint d.preOrderLabels k.preOrderLabels := by
      rcases List.mem_append.mp hd_mem with h | h
      · exact (List.pairwise_append.mp hpw').2.2 d h k List.mem_cons_self
      · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hpw').2.1).1 d h).symm
    have hne_d : minDesc d ≠ minDesc k := fun hEq ↦
      hdisj (minDesc_mem_preOrderLabels d) (hEq ▸ minDesc_mem_preOrderLabels k)
    omega
  refine ⟨pre, suf, k, hcs, hk, hk ▸ hlt, hall, ?_⟩
  have hsp := splitMinChild_of_mem (suf := suf) hk hpre
  rwa [← hcs] at hsp

private theorem splitFirstYounger_of_split :
    ∀ {pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ},
      (∀ d ∈ suf, minDesc k ≤ minDesc d) →
      (∀ e ∈ pre, minDesc k < minDesc e) →
      splitFirstYounger (pre ++ k :: suf) = some (pre, k, suf)
  | [], suf, k, hsuf, _ => by
    rw [List.nil_append, splitFirstYounger, ite_eq_left_iff.mpr fun h ↦ absurd hsuf h]
  | e :: pre, suf, k, hsuf, hpre => by
    have hk_lt : minDesc k < minDesc e := hpre e List.mem_cons_self
    have hnot : ¬ (∀ d ∈ pre ++ k :: suf, minDesc e ≤ minDesc d) := fun h ↦
      absurd (h k (by simp)) (not_le.mpr hk_lt)
    have ih := splitFirstYounger_of_split (suf := suf) hsuf fun d hd ↦
      hpre d (List.mem_cons_of_mem e hd)
    rw [List.cons_append, splitFirstYounger, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ih]
    rfl

/-- Splits `cs` at its first younger child strictly below threshold `m`, when one exists. -/
theorem exists_splitFirstYounger_of_exists_lt :
    ∀ {cs : List (OrderedTree ℕ)} {m : ℕ}, (∃ d ∈ cs, minDesc d < m) →
      ∃ pre suf k, cs = pre ++ k :: suf ∧
        (∀ d ∈ suf, minDesc k ≤ minDesc d) ∧
        (∀ e ∈ pre, minDesc k < minDesc e) ∧
        minDesc k < m ∧
        splitFirstYounger cs = some (pre, k, suf)
  | [], _, ⟨_, h, _⟩ => nomatch h
  | c :: rest, m, ⟨d₀, hd₀, hlt₀⟩ => by
    by_cases hc : ∀ d ∈ rest, minDesc c ≤ minDesc d
    · have hcm : minDesc c < m := (List.mem_cons.mp hd₀).elim (· ▸ hlt₀) fun h ↦
        lt_of_le_of_lt (hc d₀ h) hlt₀
      refine ⟨[], rest, c, rfl, hc, fun _ h ↦ False.elim ((List.mem_nil_iff _).mp h), hcm, ?_⟩
      dsimp only [splitFirstYounger]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    · have hex : ∃ d ∈ rest, minDesc d < minDesc c := by
        by_contra hno; apply hc; intro d hd; by_contra hlt; exact hno ⟨d, hd, lt_of_not_ge hlt⟩
      obtain ⟨pre, suf, k, hrest, hsuf, hpre, hk_lt_c, hsp⟩ :=
        exists_splitFirstYounger_of_exists_lt hex
      have hk_lt_m : minDesc k < m := by
        rcases List.mem_cons.mp hd₀ with rfl | hd₀'
        · exact lt_trans hk_lt_c hlt₀
        · rw [hrest] at hd₀'
          rcases List.mem_append.mp hd₀' with h1 | h1
          · exact lt_trans (hpre d₀ h1) hlt₀
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hlt₀
            · exact lt_of_le_of_lt (hsuf d₀ h2) hlt₀
      refine ⟨c :: pre, suf, k, by simp [hrest], hsuf, fun e he ↦ ?_, hk_lt_m, ?_⟩
      · exact (List.mem_cons.mp he).elim (fun h ↦ h ▸ hk_lt_c) (hpre e)
      · rw [splitFirstYounger, ite_eq_right_iff.mpr fun h ↦ absurd h hc, hsp]; rfl

/-- `zetaAtChildList i cs` returns `none` iff no child in `cs` has label `i`. -/
theorem zetaAtChildList_eq_none_iff (i : ℕ) :
    ∀ cs : List (OrderedTree ℕ), zetaAtChildList i cs = none ↔ ∀ c ∈ cs, c.label ≠ i
  | [] => by simp
  | .node l cs_i :: rest => by
    rw [zetaAtChildList_cons]
    by_cases hli : l = i
    · subst hli; simp only [↓reduceIte, List.mem_cons, ne_eq, forall_eq_or_imp,
        OrderedTree.label_node, not_true_eq_false, false_and, iff_false]
      split_ifs
      · cases splitMinChild (minDesc (.node l cs_i)) cs_i <;> simp
      · simp
    · simp only [hli, ↓reduceIte, Option.map_eq_none_iff, zetaAtChildList_eq_none_iff i rest,
        List.mem_cons, ne_eq, forall_eq_or_imp, OrderedTree.label_node, not_false_eq_true,
        true_and]

/-- `zetaInvAtChildList i cs` returns `none` iff no child in `cs` has label `i`. -/
theorem zetaInvAtChildList_eq_none_iff (i : ℕ) :
    ∀ cs : List (OrderedTree ℕ), zetaInvAtChildList i cs = none ↔ ∀ c ∈ cs, c.label ≠ i
  | [] => by simp
  | .node l cs_i :: rest => by
    rw [zetaInvAtChildList_cons]
    by_cases hli : l = i
    · subst hli; simp only [↓reduceIte, List.mem_cons, ne_eq, forall_eq_or_imp,
        OrderedTree.label_node, not_true_eq_false, false_and, iff_false]
      split_ifs
      · cases splitFirstYounger rest <;> simp
      · simp
    · simp only [hli, ↓reduceIte, Option.map_eq_none_iff, zetaInvAtChildList_eq_none_iff i rest,
        List.mem_cons, ne_eq, forall_eq_or_imp, OrderedTree.label_node, not_false_eq_true,
        true_and]

/-- `zetaAtChildList i` skips a prefix whose labels are all different from `i`. -/
theorem zetaAtChildList_append_of_notMem (i : ℕ) :
    ∀ {pre suf : List (OrderedTree ℕ)}, (∀ c ∈ pre, c.label ≠ i) →
      zetaAtChildList i (pre ++ suf) = (zetaAtChildList i suf).map (pre ++ ·)
  | [], suf, _ => by simp
  | .node l cs_c :: pre, suf, hpre => by
    have hl : l ≠ i := hpre (.node l cs_c) List.mem_cons_self
    have ih := zetaAtChildList_append_of_notMem i (suf := suf)
      fun d hd ↦ hpre d (List.mem_cons_of_mem _ hd)
    simp [hl, ih, Option.map_map, Function.comp_def]

/-- `zetaInvAtChildList i` skips a prefix whose labels are all different from `i`. -/
theorem zetaInvAtChildList_append_of_notMem (i : ℕ) :
    ∀ {pre suf : List (OrderedTree ℕ)}, (∀ c ∈ pre, c.label ≠ i) →
      zetaInvAtChildList i (pre ++ suf) = (zetaInvAtChildList i suf).map (pre ++ ·)
  | [], suf, _ => by simp
  | .node l cs_c :: pre, suf, hpre => by
    have hl : l ≠ i := hpre (.node l cs_c) List.mem_cons_self
    have ih := zetaInvAtChildList_append_of_notMem i (suf := suf)
      fun d hd ↦ hpre d (List.mem_cons_of_mem _ hd)
    simp [hl, ih, Option.map_map, Function.comp_def]

/-- When `i` does not occur in `t.preOrderLabels`, `zetaAt i t = t`. -/
theorem zetaAt_eq_self_of_notMem {i : ℕ} :
    ∀ {t : OrderedTree ℕ}, i ∉ t.preOrderLabels → zetaAt i t = t
  | .node r cs, hnot => by
    have hnone : zetaAtChildList i cs = none :=
      (zetaAtChildList_eq_none_iff i cs).mpr fun c hc hcl ↦ hnot
        (OrderedTree.mem_preOrderLabels_node_iff.mpr
          (Or.inr ⟨c, hc, hcl ▸ c.label_mem_preOrderLabels⟩))
    rw [zetaAt_node, hnone]; dsimp only; congr 1
    exact list_map_eq_self fun c hc ↦ zetaAt_eq_self_of_notMem fun hic ↦
      hnot (OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hic⟩))

/-- When `i` does not occur in `u.preOrderLabels`, `zetaInvAt i u = u`. -/
theorem zetaInvAt_eq_self_of_notMem {i : ℕ} :
    ∀ {u : OrderedTree ℕ}, i ∉ u.preOrderLabels → zetaInvAt i u = u
  | .node r cs, hnot => by
    have hnone : zetaInvAtChildList i cs = none :=
      (zetaInvAtChildList_eq_none_iff i cs).mpr fun c hc hcl ↦
        hnot (OrderedTree.mem_preOrderLabels_node_iff.mpr
          (Or.inr ⟨c, hc, hcl ▸ c.label_mem_preOrderLabels⟩))
    rw [zetaInvAt_node, hnone]; dsimp only; congr 1
    exact list_map_eq_self fun c hc ↦ zetaInvAt_eq_self_of_notMem fun hic ↦
      hnot (OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hic⟩))

/-- Trees with permuted `preOrderLabels` have identical `minDesc`. -/
theorem minDesc_eq_of_perm {A B : OrderedTree ℕ}
    (hp : A.preOrderLabels.Perm B.preOrderLabels) : minDesc A = minDesc B :=
  (minDesc_eq_iff.mpr ⟨hp.mem_iff.mp (minDesc_mem_preOrderLabels A),
    fun _ hx ↦ minDesc_le_of_mem_preOrderLabels (hp.mem_iff.mpr hx)⟩).symm

private theorem list_count_eq_of_min_profile {m₁ m₂ : List (OrderedTree ℕ)}
    (hm : ∀ x : ℕ, (∃ d ∈ m₁, minDesc d < x) ↔ (∃ d ∈ m₂, minDesc d < x))
    (l : List (OrderedTree ℕ)) :
    (elderListCount (l ++ m₁) + elderListCount m₂ =
      elderListCount (l ++ m₂) + elderListCount m₁) ∧
    (youngListCount (l ++ m₁) + youngListCount m₂ =
      youngListCount (l ++ m₂) + youngListCount m₁) ∧
    (∀ r : ℕ, impeListCount r (l ++ m₁) + impeListCount r m₂ =
      impeListCount r (l ++ m₂) + impeListCount r m₁) ∧
    (∃ PE : Finset ℕ, PE ⊆ (l.map OrderedTree.label).toFinset ∧
      elderListVerts (l ++ m₁) = PE ∪ elderListVerts m₁ ∧
      elderListVerts (l ++ m₂) = PE ∪ elderListVerts m₂) ∧
    (∃ PY : Finset ℕ, PY ⊆ (l.map OrderedTree.label).toFinset ∧
      youngListVerts (l ++ m₁) = PY ∪ youngListVerts m₁ ∧
      youngListVerts (l ++ m₂) = PY ∪ youngListVerts m₂) := by
  induction l with
  | nil =>
    exact ⟨Nat.add_comm _ _, Nat.add_comm _ _, fun _ ↦ Nat.add_comm _ _,
      ⟨∅, by simp⟩, ⟨∅, by simp⟩⟩
  | cons c cs ih =>
    rcases ih with ⟨ihe, ihy, ihi, ⟨PE, hPEsub, hPE1, hPE2⟩, ⟨PY, hPYsub, hPY1, hPY2⟩⟩
    have hcond_e : (∃ d ∈ cs ++ m₁, minDesc d < minDesc c) ↔
        (∃ d ∈ cs ++ m₂, minDesc d < minDesc c) := by
      simp only [List.mem_append]; constructor
      · rintro ⟨d, h | h, hlt⟩
        · exact ⟨d, Or.inl h, hlt⟩
        · obtain ⟨d', hd', hlt'⟩ := (hm (minDesc c)).mp ⟨d, h, hlt⟩
          exact ⟨d', Or.inr hd', hlt'⟩
      · rintro ⟨d, h | h, hlt⟩
        · exact ⟨d, Or.inl h, hlt⟩
        · obtain ⟨d', hd', hlt'⟩ := (hm (minDesc c)).mpr ⟨d, h, hlt⟩
          exact ⟨d', Or.inr hd', hlt'⟩
    have hcond_y : (∀ d ∈ cs ++ m₁, minDesc c ≤ minDesc d) ↔
        (∀ d ∈ cs ++ m₂, minDesc c ≤ minDesc d) := by
      constructor
      · intro h d hd; by_contra hlt
        obtain ⟨d', hd', hlt'⟩ := hcond_e.mpr ⟨d, hd, lt_of_not_ge hlt⟩
        exact absurd (h d' hd') (not_le.mpr hlt')
      · intro h d hd; by_contra hlt
        obtain ⟨d', hd', hlt'⟩ := hcond_e.mp ⟨d, hd, lt_of_not_ge hlt⟩
        exact absurd (h d' hd') (not_le.mpr hlt')
    refine ⟨?_, ?_, fun r ↦ ?_, ?_, ?_⟩
    · simp only [List.cons_append, elderListCount_cons, hcond_e]; omega
    · simp only [List.cons_append, youngListCount_cons, hcond_y]; omega
    · have hihi := ihi r
      simp only [List.cons_append, impeListCount_cons, hcond_y]; omega
    · let bit : Finset ℕ := if ∃ d ∈ cs ++ m₂, minDesc d < minDesc c then {c.label} else ∅
      refine ⟨bit ∪ PE, fun x hx ↦ ?_, ?_, ?_⟩
      · rw [Finset.mem_union] at hx; rw [List.map_cons, List.toFinset_cons]
        rcases hx with hx1 | hx2
        · dsimp only [bit] at hx1; split_ifs at hx1 <;> simp_all
        · exact Finset.mem_insert_of_mem (hPEsub hx2)
      · rw [List.cons_append, elderListVerts_cons, hPE1, ← Finset.union_assoc]
        dsimp only [bit]; simp only [hcond_e]
      · rw [List.cons_append, elderListVerts_cons, hPE2, ← Finset.union_assoc]
    · let bit : Finset ℕ := if ∀ d ∈ cs ++ m₂, minDesc c ≤ minDesc d then {c.label} else ∅
      refine ⟨bit ∪ PY, fun x hx ↦ ?_, ?_, ?_⟩
      · rw [Finset.mem_union] at hx; rw [List.map_cons, List.toFinset_cons]
        rcases hx with hx1 | hx2
        · dsimp only [bit] at hx1; split_ifs at hx1 <;> simp_all
        · exact Finset.mem_insert_of_mem (hPYsub hx2)
      · rw [List.cons_append, youngListVerts_cons, hPY1, ← Finset.union_assoc]
        dsimp only [bit]; simp only [hcond_y]
      · rw [List.cons_append, youngListVerts_cons, hPY2, ← Finset.union_assoc]

private theorem elderListVerts_of_all_elder {pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ}
    (hlt : ∀ e ∈ pre, minDesc k < minDesc e) :
    elderListVerts (pre ++ k :: suf) =
      (pre.map OrderedTree.label).toFinset ∪ elderListVerts (k :: suf) := by
  induction pre with
  | nil => simp
  | cons e es ih =>
    have he : ∃ d ∈ es ++ k :: suf, minDesc d < minDesc e :=
      ⟨k, by simp, hlt e List.mem_cons_self⟩
    rw [List.cons_append, elderListVerts_cons, ite_eq_left_iff.mpr fun h ↦ absurd he h,
      ih fun x hx ↦ hlt x (List.mem_cons_of_mem e hx), List.map_cons, List.toFinset_cons,
      Finset.insert_eq, Finset.union_assoc]

private theorem youngListVerts_of_all_elder {pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ}
    (hlt : ∀ e ∈ pre, minDesc k < minDesc e) :
    youngListVerts (pre ++ k :: suf) = youngListVerts (k :: suf) := by
  induction pre with
  | nil => simp
  | cons e es ih =>
    have hnot : ¬ (∀ d ∈ es ++ k :: suf, minDesc e ≤ minDesc d) := fun h ↦
      absurd (h k (by simp)) (not_le.mpr (hlt e List.mem_cons_self))
    rw [List.cons_append, youngListVerts_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      Finset.empty_union, ih fun x hx ↦ hlt x (List.mem_cons_of_mem e hx)]

private theorem elderListCount_of_all_elder {pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ}
    (hlt : ∀ e ∈ pre, minDesc k < minDesc e) :
    elderListCount (pre ++ k :: suf) = pre.length + elderListCount (k :: suf) := by
  induction pre with
  | nil => simp
  | cons e es ih =>
    have he : ∃ d ∈ es ++ k :: suf, minDesc d < minDesc e :=
      ⟨k, by simp, hlt e List.mem_cons_self⟩
    rw [List.cons_append, elderListCount_cons, ite_eq_left_iff.mpr fun h ↦ absurd he h,
      List.length_cons, ih fun x hx ↦ hlt x (List.mem_cons_of_mem e hx)]
    omega

private theorem youngListCount_of_all_elder {pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ}
    (hlt : ∀ e ∈ pre, minDesc k < minDesc e) :
    youngListCount (pre ++ k :: suf) = youngListCount (k :: suf) := by
  induction pre with
  | nil => simp
  | cons e es ih =>
    have hnot : ¬ (∀ d ∈ es ++ k :: suf, minDesc e ≤ minDesc d) := fun h ↦
      absurd (h k (by simp)) (not_le.mpr (hlt e List.mem_cons_self))
    rw [List.cons_append, youngListCount_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      zero_add, ih fun x hx ↦ hlt x (List.mem_cons_of_mem e hx)]

private theorem impeListCount_of_all_elder {r : ℕ} {pre suf : List (OrderedTree ℕ)}
    {k : OrderedTree ℕ} (hlt : ∀ e ∈ pre, minDesc k < minDesc e) :
    impeListCount r (pre ++ k :: suf) = impeListCount r (k :: suf) := by
  induction pre with
  | nil => simp
  | cons e es ih =>
    have hnot : ¬ ((∀ d ∈ es ++ k :: suf, minDesc e ≤ minDesc d) ∧ minDesc e < r) := fun h ↦
      absurd (h.1 k (by simp)) (not_le.mpr (hlt e List.mem_cons_self))
    rw [List.cons_append, impeListCount_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      zero_add, ih fun x hx ↦ hlt x (List.mem_cons_of_mem e hx)]

private theorem biUnion_append {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l₁ l₂ : List α) (f : α → Finset β) :
    (l₁ ++ l₂).toFinset.biUnion f = l₁.toFinset.biUnion f ∪ l₂.toFinset.biUnion f := by
  ext x; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨a, h | h, ha⟩ <;> [exact Or.inl ⟨a, h, ha⟩; exact Or.inr ⟨a, h, ha⟩]
  · rintro (⟨a, h, ha⟩ | ⟨a, h, ha⟩) <;> [exact ⟨a, Or.inl h, ha⟩; exact ⟨a, Or.inr h, ha⟩]

private theorem biUnion_cons {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (l : List α) (f : α → Finset β) :
    (a :: l).toFinset.biUnion f = f a ∪ l.toFinset.biUnion f := by
  simp

/-- Exact statistic and vertex-set invariants for a single $\zeta_i / \zeta_i^{-1}$ redex pair
`A` and `B` under parent `j`. -/
theorem redex_invariants {j i : ℕ} {jpre jsuf ipre isuf : List (OrderedTree ℕ)}
    {k : OrderedTree ℕ}
    (hdA : (OrderedTree.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf)).IsDistinctLabels)
    (hjsuf : ∀ d ∈ jsuf, minDesc (.node i (ipre ++ k :: isuf)) < minDesc d)
    (hk_min : minDesc k = minDesc (.node i (ipre ++ k :: isuf)))
    (hk_lt_i : minDesc k < i)
    (he_lt : ∀ e ∈ ipre ++ isuf, minDesc k < minDesc e) :
    let A := OrderedTree.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf)
    let B := OrderedTree.node j (jpre ++ (.node i isuf :: ipre ++ k :: jsuf))
    A.label = B.label ∧ A.preOrderLabels.Perm B.preOrderLabels ∧
    minDesc A = minDesc B ∧ youngRoot A = youngRoot B ∧
    eld B = eld A + 1 ∧ impe B + 1 = impe A ∧
    i ∈ A.vertexFinset.erase A.label ∧
    eldVerts B = insert i (eldVerts A) ∧ i ∉ eldVerts A ∧
    youngVerts B = (youngVerts A).erase i ∧ i ∈ youngVerts A ∧
    (imppVerts B).erase i = (imppVerts A).erase i ∧
    i ∈ imppVerts A ∧ zetaAt i A = B ∧ zetaInvAt i B = A := by
  intro A B
  have hperm : A.preOrderLabels.Perm B.preOrderLabels := by
    dsimp only [A, B]
    have hp : ((ipre.map OrderedTree.preOrderLabels).flatten ++ k.preOrderLabels ++
          (isuf.map OrderedTree.preOrderLabels).flatten).Perm
        ((isuf.map OrderedTree.preOrderLabels).flatten ++
          ((ipre.map OrderedTree.preOrderLabels).flatten ++ k.preOrderLabels)) :=
      List.perm_append_comm
    simpa [OrderedTree.preOrderLabels_node, List.append_assoc] using
      List.Perm.cons j (List.Perm.append_left _ (List.Perm.cons i (List.Perm.append_right _ hp)))
  have hdB : B.IsDistinctLabels := hperm.nodup_iff.mp hdA
  have hmin_AB : minDesc A = minDesc B := minDesc_eq_of_perm hperm
  have hk_lt_isuf_node : minDesc k < minDesc (.node i isuf) := by
    have hmem_m := minDesc_mem_preOrderLabels (.node i isuf)
    rcases OrderedTree.mem_preOrderLabels_node_iff.mp hmem_m with heq | ⟨d, hd, hmd⟩
    · rw [heq]; exact hk_lt_i
    · exact lt_of_lt_of_le (he_lt d (by simp [hd])) (minDesc_le_of_mem_preOrderLabels hmd)
  have hmin_prof : ∀ x : ℕ,
      (∃ d ∈ (.node i (ipre ++ k :: isuf) :: jsuf), minDesc d < x) ↔
      (∃ d ∈ (.node i isuf :: ipre ++ k :: jsuf), minDesc d < x) := by
    intro x; constructor
    · rintro ⟨d, hd, hlt⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨k, by simp, hk_min ▸ hlt⟩
      · exact ⟨d, by simp [hd'], hlt⟩
    · rintro ⟨d, hd, hlt⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨.node i (ipre ++ k :: isuf), List.mem_cons_self,
          lt_of_lt_of_le (hk_min ▸ hk_lt_isuf_node) (le_of_lt hlt)⟩
      · rcases List.mem_append.mp hd' with hd1 | hd2
        · exact ⟨.node i (ipre ++ k :: isuf), List.mem_cons_self,
            lt_of_lt_of_le (hk_min ▸ he_lt d (by simp [hd1])) (le_of_lt hlt)⟩
        · rcases List.mem_cons.mp hd2 with hdk | hd3
          · rw [hdk] at hlt
            exact ⟨.node i (ipre ++ k :: isuf), List.mem_cons_self, hk_min ▸ hlt⟩
          · exact ⟨d, List.mem_cons_of_mem _ hd3, hlt⟩
  obtain ⟨he_cnt, hy_cnt, hi_cnt, ⟨PE, hPEsub, hPE1, hPE2⟩, ⟨PY, hPYsub, hPY1, hPY2⟩⟩ :=
    list_count_eq_of_min_profile hmin_prof jpre
  have hjsuf_k : ∀ d ∈ jsuf, minDesc k < minDesc d := fun d hd ↦ hk_min ▸ hjsuf d hd
  have hy_tailA : youngListCount (.node i (ipre ++ k :: isuf) :: jsuf) =
      1 + youngListCount jsuf := by
    rw [youngListCount_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd ↦ le_of_lt (hjsuf d hd)) h]
  have hy_tailB : youngListCount (.node i isuf :: ipre ++ k :: jsuf) =
      1 + youngListCount jsuf := by
    rw [List.cons_append, youngListCount_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd (h k (by simp)) (not_le.mpr hk_lt_isuf_node)),
      zero_add, youngListCount_of_all_elder fun e he ↦ he_lt e (by simp [he]), youngListCount_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd ↦ le_of_lt (hjsuf_k d hd)) h]
  have hy_eq : youngRoot A = youngRoot B := by
    have hyj := hy_cnt; rw [hy_tailA, hy_tailB] at hyj
    dsimp only [A, B]; rw [youngRoot_node, youngRoot_node]; omega
  have he_tailA : elderListCount (.node i (ipre ++ k :: isuf) :: jsuf) = elderListCount jsuf := by
    rw [elderListCount_cons,
      ite_eq_right_iff.mpr (fun ⟨d, hd, hlt⟩ ↦ absurd (hjsuf d hd) (not_lt.mpr (le_of_lt hlt))),
      zero_add]
  have he_tailB : elderListCount (.node i isuf :: ipre ++ k :: jsuf) =
      1 + ipre.length + elderListCount jsuf := by
    rw [List.cons_append, elderListCount_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, by simp, hk_lt_isuf_node⟩ h),
      elderListCount_of_all_elder fun e he ↦ he_lt e (by simp [he]), elderListCount_cons,
      ite_eq_right_iff.mpr (fun ⟨d, hd, hlt⟩ ↦ absurd (hjsuf_k d hd) (not_lt.mpr (le_of_lt hlt)))]
    omega
  have he_iA : elderListCount (ipre ++ k :: isuf) = ipre.length + elderListCount isuf := by
    rw [elderListCount_of_all_elder fun e he ↦ he_lt e (by simp [he]), elderListCount_cons,
      ite_eq_right_iff.mpr (fun ⟨d, hd, hlt⟩ ↦ absurd (he_lt d (by simp [hd]))
        (not_lt.mpr (le_of_lt hlt))), zero_add]
  have held_eq : eld B = eld A + 1 := by
    have hej := he_cnt; rw [he_tailA, he_tailB] at hej
    dsimp only [A, B]
    simp only [eld_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      he_iA] at hej ⊢; omega
  have hi_tailA : impeListCount j (.node i (ipre ++ k :: isuf) :: jsuf) =
      (if minDesc k < j then 1 else 0) + impeListCount j jsuf := by
    have h1 : ∀ d ∈ jsuf, minDesc (.node i (ipre ++ k :: isuf)) ≤ minDesc d := fun d hd ↦
      le_of_lt (hjsuf d hd)
    rw [impeListCount_cons, ← hk_min]; by_cases hklt : minDesc k < j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk_min ▸ h1, hklt⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hklt h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hklt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hklt]
  have hi_tailB : impeListCount j (.node i isuf :: ipre ++ k :: jsuf) =
      (if minDesc k < j then 1 else 0) + impeListCount j jsuf := by
    have h1 : ∀ d ∈ jsuf, minDesc k ≤ minDesc d := fun d hd ↦ le_of_lt (hjsuf_k d hd)
    rw [List.cons_append, impeListCount_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd (h.1 k (by simp)) (not_le.mpr hk_lt_isuf_node)),
      zero_add, impeListCount_of_all_elder (fun e he ↦ he_lt e (by simp [he])), impeListCount_cons]
    by_cases hklt : minDesc k < j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, hklt⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hklt h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hklt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hklt]
  have hi_iA : impeListCount i (ipre ++ k :: isuf) = 1 + impeListCount i isuf := by
    have h1 : ∀ d ∈ isuf, minDesc k ≤ minDesc d := fun d hd ↦ le_of_lt (he_lt d (by simp [hd]))
    rw [impeListCount_of_all_elder (fun e he ↦ he_lt e (by simp [he])), impeListCount_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, hk_lt_i⟩ h]
  have himpe_eq : impe B + 1 = impe A := by
    have hij := hi_cnt j; rw [hi_tailA, hi_tailB] at hij
    dsimp only [A, B]
    simp only [impe_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      hi_iA] at hij ⊢; omega
  obtain ⟨hA_not, hA_cs, hA_pw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hdA
  have hX_d : (OrderedTree.node i (ipre ++ k :: isuf)).IsDistinctLabels := hA_cs _ (by simp)
  have hi_not_j : i ≠ j := fun h ↦ hA_not (.node i (ipre ++ k :: isuf)) (by simp)
    (h ▸ OrderedTree.label_mem_preOrderLabels _)
  have hi_in_A : i ∈ A.vertexFinset.erase A.label := by
    rw [Finset.mem_erase, OrderedTree.mem_vertexFinset_iff]
    exact ⟨hi_not_j, OrderedTree.mem_preOrderLabels_node_iff.mpr
      (Or.inr ⟨.node i (ipre ++ k :: isuf), by simp, OrderedTree.label_mem_preOrderLabels _⟩)⟩
  have hdisj_i_jpre : i ∉ (jpre.map OrderedTree.label).toFinset := by
    rw [List.mem_toFinset, List.mem_map]; rintro ⟨c, hc, hci⟩
    exact (List.pairwise_append.mp hA_pw).2.2 c hc (.node i (ipre ++ k :: isuf))
      List.mem_cons_self (hci ▸ OrderedTree.label_mem_preOrderLabels c)
      (OrderedTree.label_mem_preOrderLabels _)
  have hi_not_sub : ∀ c ∈ jpre ++ jsuf, i ∉ c.preOrderLabels := by
    intro c hc hic; rcases List.mem_append.mp hc with h1 | h1
    · exact (List.pairwise_append.mp hA_pw).2.2 c h1 (.node i (ipre ++ k :: isuf))
        List.mem_cons_self hic (OrderedTree.label_mem_preOrderLabels _)
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp hA_pw).2.1).1 c h1
        (OrderedTree.label_mem_preOrderLabels _) hic
  have hi_not_eldA : i ∉ eldVerts A := by
    dsimp only [A]; rw [eldVerts_node, Finset.mem_union, Finset.mem_biUnion]
    rintro (h1 | ⟨c, hc, hxc⟩)
    · rw [hPE1, Finset.mem_union] at h1; rcases h1 with hPE | htail
      · exact hdisj_i_jpre (hPEsub hPE)
      · rw [elderListVerts_cons,
          ite_eq_right_iff.mpr (fun ⟨d, hd, hlt⟩ ↦ absurd (hjsuf d hd) (not_lt.mpr (le_of_lt hlt))),
          Finset.empty_union] at htail
        obtain ⟨d, hd, hdi⟩ := by simpa [List.mem_toFinset, List.mem_map] using
          elderListVerts_subset_map_label jsuf htail
        exact hi_not_sub d (by simp [hd]) (hdi ▸ OrderedTree.label_mem_preOrderLabels d)
    · have hc' := List.mem_toFinset.mp hc
      rcases List.mem_append.mp hc' with h1 | h1
      · exact hi_not_sub c (by simp [h1]) (OrderedTree.mem_vertexFinset_iff.mp
          (Finset.mem_of_mem_erase (eldVerts_subset_erase_label (hA_cs c hc') hxc)))
      · rcases List.mem_cons.mp h1 with rfl | h2
        · have hsub := eldVerts_subset_erase_label hX_d hxc
          rw [Finset.mem_erase, OrderedTree.label_node] at hsub; exact hsub.1 rfl
        · exact hi_not_sub c (by simp [h2]) (OrderedTree.mem_vertexFinset_iff.mp
            (Finset.mem_of_mem_erase (eldVerts_subset_erase_label (hA_cs c hc') hxc)))
  have hi_in_youngA : i ∈ youngVerts A := by
    dsimp only [A]; rw [youngVerts_node, Finset.mem_union]; apply Or.inl
    rw [hPY1, Finset.mem_union]; apply Or.inr
    rw [youngListVerts_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd ↦ le_of_lt (hjsuf d hd)) h, Finset.mem_union]
    exact Or.inl (Finset.mem_singleton.mpr rfl)
  have he_i_sub : elderListVerts (ipre ++ k :: isuf) =
      (ipre.map OrderedTree.label).toFinset ∪ elderListVerts isuf := by
    rw [elderListVerts_of_all_elder (fun e he ↦ he_lt e (by simp [he])), elderListVerts_cons,
      ite_eq_right_iff.mpr (fun ⟨e, he, hlt⟩ ↦ absurd (he_lt e (by simp [he]))
        (not_lt.mpr (le_of_lt hlt))), Finset.empty_union]
  have hy_i_sub : youngListVerts (ipre ++ k :: isuf) = insert k.label (youngListVerts isuf) := by
    rw [youngListVerts_of_all_elder (fun e he ↦ he_lt e (by simp [he])), youngListVerts_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun e he ↦ le_of_lt (he_lt e (by simp [he]))) h,
      Finset.singleton_union]
  have htail_eA : elderListVerts (.node i (ipre ++ k :: isuf) :: jsuf) = elderListVerts jsuf := by
    rw [elderListVerts_cons,
      ite_eq_right_iff.mpr (fun ⟨d, hd, hlt⟩ ↦ absurd (hjsuf d hd) (not_lt.mpr (le_of_lt hlt))),
      Finset.empty_union]
  have htail_eB : elderListVerts (.node i isuf :: ipre ++ k :: jsuf) =
      insert i ((ipre.map OrderedTree.label).toFinset ∪ elderListVerts jsuf) := by
    rw [List.cons_append, elderListVerts_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, by simp, hk_lt_isuf_node⟩ h),
      OrderedTree.label_node, elderListVerts_of_all_elder (fun e he ↦ he_lt e (by simp [he])),
      elderListVerts_cons,
      ite_eq_right_iff.mpr (fun ⟨d, hd, hlt⟩ ↦ absurd (hjsuf_k d hd) (not_lt.mpr (le_of_lt hlt))),
      Finset.empty_union, Finset.singleton_union]
  have heldVerts_eq : eldVerts B = insert i (eldVerts A) := by
    dsimp only [A, B]
    rw [eldVerts_node, eldVerts_node, hPE1, hPE2, htail_eA, htail_eB]
    simp only [biUnion_append, biUnion_cons, eldVerts_node i (ipre ++ k :: isuf), he_i_sub,
      Finset.insert_eq]
    rw [eldVerts_node i isuf]
    ac_rfl
  have htail_yA : youngListVerts (.node i (ipre ++ k :: isuf) :: jsuf) =
      insert i (youngListVerts jsuf) := by
    rw [youngListVerts_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd ↦ le_of_lt (hjsuf d hd)) h,
      OrderedTree.label_node, Finset.singleton_union]
  have htail_yB : youngListVerts (.node i isuf :: ipre ++ k :: jsuf) =
      insert k.label (youngListVerts jsuf) := by
    rw [List.cons_append, youngListVerts_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd (h k (by simp)) (not_le.mpr hk_lt_isuf_node)),
      Finset.empty_union, youngListVerts_of_all_elder (fun e he ↦ he_lt e (by simp [he])),
      youngListVerts_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd ↦ le_of_lt (hjsuf_k d hd)) h,
      Finset.singleton_union]
  have hi_not_youngB : i ∉ youngVerts B := fun hmem ↦
    Finset.disjoint_left.mp (disjoint_eldVerts_youngVerts hdB)
      (heldVerts_eq ▸ Finset.mem_insert_self i _) hmem
  have hyoungVerts_eq : youngVerts B = (youngVerts A).erase i := by
    have hunion : youngVerts A = insert i (youngVerts B) := by
      dsimp only [A, B]
      rw [youngVerts_node, youngVerts_node, hPY1, hPY2, htail_yA, htail_yB]
      simp only [biUnion_append, biUnion_cons, youngVerts_node i (ipre ++ k :: isuf), hy_i_sub,
        Finset.insert_eq]
      rw [youngVerts_node i isuf]
      ac_rfl
    rw [hunion, Finset.erase_insert hi_not_youngB]
  have himpp_erase : (imppVerts B).erase i = (imppVerts A).erase i := by
    have hroot : IsImproperParent (.node j (jpre ++ (.node i isuf :: ipre ++ k :: jsuf))) ↔
        IsImproperParent (.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf)) := by
      rw [isImproperParent_iff, isImproperParent_iff, OrderedTree.label_node,
        OrderedTree.label_node, hmin_AB]
    have hite : (if IsImproperParent (.node j (jpre ++ (.node i isuf :: ipre ++ k :: jsuf)))
          then ({j} : Finset ℕ) else ∅) =
        (if IsImproperParent (.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf))
          then {j} else ∅) := by
      by_cases h : IsImproperParent (.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf))
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (hroot.mpr h) h',
          ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hroot.mp h') h,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    dsimp only [A, B]
    rw [imppVerts_node, imppVerts_node, hite]
    simp only [biUnion_append, biUnion_cons]
    ext x; simp only [Finset.mem_erase, ne_eq]
    refine and_congr_right fun hxi ↦ ?_
    have hmem_i : x ∈ imppVerts (.node i isuf) ∪
          (ipre.toFinset.biUnion imppVerts ∪ (imppVerts k ∪ jsuf.toFinset.biUnion imppVerts)) ↔
        x ∈ imppVerts (.node i (ipre ++ k :: isuf)) ∪ jsuf.toFinset.biUnion imppVerts := by
      simp only [imppVerts_node, biUnion_append, biUnion_cons, Finset.mem_union]
      have hx_not_ite : ∀ (P : Prop) [Decidable P], x ∉ (if P then ({i} : Finset ℕ) else ∅) := by
        intro P _; split_ifs <;> simp [hxi]
      exact ⟨by rintro ((h | h) | (h | (h | h))); exacts [absurd h (hx_not_ite _),
          Or.inl (Or.inr (Or.inr (Or.inr h))), Or.inl (Or.inr (Or.inl h)),
          Or.inl (Or.inr (Or.inr (Or.inl h))), Or.inr h],
        by rintro ((h | (h | (h | h))) | h); exacts [absurd h (hx_not_ite _),
          Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inl (Or.inr h),
          Or.inr (Or.inr (Or.inr h))]⟩
    simp only [Finset.mem_union, or_assoc] at hmem_i ⊢
    exact or_congr_right (or_congr_right hmem_i)
  have hi_imppA : i ∈ imppVerts A := by
    dsimp only [A]; rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion]
    refine Or.inr ⟨.node i (ipre ++ k :: isuf), by simp, ?_⟩
    rw [imppVerts_node, Finset.mem_union]; apply Or.inl
    have hip : IsImproperParent (.node i (ipre ++ k :: isuf)) := by
      rw [isImproperParent_iff, OrderedTree.label_node, ← hk_min]; exact ne_of_lt hk_lt_i
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hip h, Finset.mem_singleton]
  have hnot_jpre : ∀ c ∈ jpre, c.label ≠ i := fun c hc hcl ↦
    hi_not_sub c (by simp [hc]) (hcl ▸ c.label_mem_preOrderLabels)
  have hzetaA : zetaAt i A = B := by
    dsimp only [A, B]; rw [zetaAt_node, zetaAtChildList_append_of_notMem i hnot_jpre,
      zetaAtChildList_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (fun d hd ↦ le_of_lt (hjsuf d hd)) h),
      splitMinChild_of_mem hk_min fun d hd ↦ ne_of_gt (hk_min ▸ he_lt d (by simp [hd]))]
    rfl
  have hzetaInvB : zetaInvAt i B = A := by
    dsimp only [A, B]; rw [zetaInvAt_node, zetaInvAtChildList_append_of_notMem i hnot_jpre,
      List.cons_append, zetaInvAtChildList_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, by simp, hk_lt_isuf_node⟩ h),
      splitFirstYounger_of_split (fun d hd ↦ le_of_lt (hjsuf_k d hd))
        (fun e he ↦ he_lt e (by simp [he]))]
    rfl
  exact ⟨rfl, hperm, hmin_AB, hy_eq, held_eq, himpe_eq, hi_in_A, heldVerts_eq, hi_not_eldA,
    hyoungVerts_eq, hi_in_youngA, himpp_erase, hi_imppA, hzetaA, hzetaInvB⟩

/-- One-hole context for subtrees inside an `OrderedTree ℕ`. -/
inductive TreeCtx : Type
  | hole : TreeCtx
  | node (r : ℕ) (left : List (OrderedTree ℕ)) (mid : TreeCtx)
      (right : List (OrderedTree ℕ)) : TreeCtx

/-- Substitutes a subtree `s` into the hole of a `TreeCtx`. -/
def TreeCtx.plug : TreeCtx → OrderedTree ℕ → OrderedTree ℕ
  | .hole, s => s
  | .node r l m rgt, s => .node r (l ++ m.plug s :: rgt)

@[simp, grind =] theorem TreeCtx.plug_hole (s : OrderedTree ℕ) :
    TreeCtx.hole.plug s = s := by rfl

@[simp, grind =] theorem TreeCtx.plug_node (r : ℕ) (l : List (OrderedTree ℕ)) (m : TreeCtx)
    (rgt : List (OrderedTree ℕ)) (s : OrderedTree ℕ) :
    (TreeCtx.node r l m rgt).plug s = .node r (l ++ m.plug s :: rgt) := by rfl

/-- Every vertex of `s` remains a vertex of `C.plug s`. -/
theorem TreeCtx.mem_vertexFinset_plug (C : TreeCtx) {s : OrderedTree ℕ} {x : ℕ}
    (hx : x ∈ s.vertexFinset) : x ∈ (C.plug s).vertexFinset := by
  induction C with
  | hole => exact hx
  | node r l m rgt ih =>
    rw [plug, OrderedTree.vertexFinset_node, Finset.mem_insert, Finset.mem_biUnion]
    exact Or.inr ⟨m.plug s, by simp, ih⟩

/-- Extracting `s.IsDistinctLabels` from `(C.plug s).IsDistinctLabels`. -/
theorem TreeCtx.isDistinctLabels_of_plug (C : TreeCtx) {s : OrderedTree ℕ}
    (hd : (C.plug s).IsDistinctLabels) : s.IsDistinctLabels := by
  induction C with
  | hole => exact hd
  | node r l m rgt ih => exact ih ((OrderedTree.isDistinctLabels_node_iff.mp hd).2.1 _ (by simp))

/-- Any non-root vertex `i` of `s` cannot equal `(C.plug s).label`. -/
theorem TreeCtx.ne_label_plug_of_mem_erase (C : TreeCtx) {s : OrderedTree ℕ} {i : ℕ}
    (hd : (C.plug s).IsDistinctLabels) (hi : i ∈ s.vertexFinset.erase s.label) :
    i ≠ (C.plug s).label := by
  cases C with
  | hole => exact (Finset.mem_erase.mp hi).1
  | node r l m rgt =>
    intro hEq; rw [TreeCtx.plug, OrderedTree.label_node] at hEq
    exact (OrderedTree.isDistinctLabels_node_iff.mp hd).1 (m.plug s) (by simp)
      (hEq ▸ OrderedTree.mem_vertexFinset_iff.mp
        (TreeCtx.mem_vertexFinset_plug m (Finset.mem_of_mem_erase hi)))

/-- Congruence of `preOrderLabels` permutations under `TreeCtx.plug`. -/
theorem TreeCtx.plug_preOrderLabels_perm (C : TreeCtx) {A B : OrderedTree ℕ}
    (hp : A.preOrderLabels.Perm B.preOrderLabels) :
    (C.plug A).preOrderLabels.Perm (C.plug B).preOrderLabels := by
  induction C with
  | hole => exact hp
  | node r l m rgt ih =>
    simp only [plug, OrderedTree.preOrderLabels_node, List.map_append, List.map_cons,
      List.flatten_append, List.flatten_cons]
    exact List.Perm.cons r (List.Perm.append_left _ (List.Perm.append ih List.Perm.rfl))

/-- Lifts single-step $\zeta_i$ statistic and vertex-set invariants through an enclosing
`TreeCtx`. -/
theorem TreeCtx.plug_transfer (C : TreeCtx) {A B : OrderedTree ℕ} {i : ℕ}
    (hd : (C.plug A).IsDistinctLabels)
    (hlab : A.label = B.label) (hperm : A.preOrderLabels.Perm B.preOrderLabels)
    (hy : youngRoot A = youngRoot B) (he : eld B = eld A + 1) (hi : impe B + 1 = impe A)
    (hiA : i ∈ A.vertexFinset.erase A.label)
    (heVA : eldVerts B = insert i (eldVerts A)) (hniE : i ∉ eldVerts A)
    (hyVA : youngVerts B = (youngVerts A).erase i) (hiY : i ∈ youngVerts A)
    (hiIm : (imppVerts B).erase i = (imppVerts A).erase i) (hiIA : i ∈ imppVerts A) :
    (C.plug A).label = (C.plug B).label ∧
    (C.plug A).preOrderLabels.Perm (C.plug B).preOrderLabels ∧
    youngRoot (C.plug A) = youngRoot (C.plug B) ∧
    eld (C.plug B) = eld (C.plug A) + 1 ∧ impe (C.plug B) + 1 = impe (C.plug A) ∧
    i ∈ (C.plug A).vertexFinset.erase (C.plug A).label ∧
    eldVerts (C.plug B) = insert i (eldVerts (C.plug A)) ∧ i ∉ eldVerts (C.plug A) ∧
    youngVerts (C.plug B) = (youngVerts (C.plug A)).erase i ∧ i ∈ youngVerts (C.plug A) ∧
    (imppVerts (C.plug B)).erase i = (imppVerts (C.plug A)).erase i ∧
    i ∈ imppVerts (C.plug A) := by
  induction C with
  | hole => exact ⟨hlab, hperm, hy, he, hi, hiA, heVA, hniE, hyVA, hiY, hiIm, hiIA⟩
  | node r l m rgt ih =>
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    obtain ⟨ih_lab, ih_perm, _, ih_eld, ih_impe, ih_iA, ih_eV, ih_niE, ih_yV, ih_iY, ih_im,
      ih_iI⟩ := ih (hcs_d _ (by simp))
    have hperm_node := (TreeCtx.node r l m rgt).plug_preOrderLabels_perm hperm
    have hmin_m : minDesc (m.plug A) = minDesc (m.plug B) := minDesc_eq_of_perm ih_perm
    have hmin_prof : ∀ x : ℕ,
        (∃ d ∈ (m.plug A :: rgt), minDesc d < x) ↔ (∃ d ∈ (m.plug B :: rgt), minDesc d < x) :=
      fun x ↦ by simp only [List.mem_cons, exists_eq_or_imp, hmin_m]
    obtain ⟨he_cnt, hy_cnt, hi_cnt, ⟨PE, hPEsub, hPE1, hPE2⟩, ⟨PY, hPYsub, hPY1, hPY2⟩⟩ :=
      list_count_eq_of_min_profile hmin_prof l
    have htail_e : elderListCount (m.plug A :: rgt) = elderListCount (m.plug B :: rgt) := by
      simp only [elderListCount_cons, hmin_m]
    have htail_y : youngListCount (m.plug A :: rgt) = youngListCount (m.plug B :: rgt) := by
      simp only [youngListCount_cons, hmin_m]
    have htail_i : impeListCount r (m.plug A :: rgt) = impeListCount r (m.plug B :: rgt) := by
      simp only [impeListCount_cons, hmin_m]
    have htail_eV : elderListVerts (m.plug A :: rgt) = elderListVerts (m.plug B :: rgt) := by
      simp only [elderListVerts_cons, hmin_m, ih_lab]
    have htail_yV : youngListVerts (m.plug A :: rgt) = youngListVerts (m.plug B :: rgt) := by
      simp only [youngListVerts_cons, hmin_m, ih_lab]
    have hi_pre : i ∈ (m.plug A).preOrderLabels :=
      OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_of_mem_erase ih_iA)
    have hi_r : i ≠ r := fun h ↦ hr_not (m.plug A) (by simp) (h ▸ hi_pre)
    have hi_not_lr : ∀ c ∈ l ++ rgt, i ∉ c.preOrderLabels := by
      intro c hc hic; rcases List.mem_append.mp hc with h1 | h1
      · exact (List.pairwise_append.mp hpw).2.2 c h1 (m.plug A) List.mem_cons_self hic hi_pre
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 c h1 hi_pre hic
    have hi_not_l_lab : i ∉ (l.map OrderedTree.label).toFinset := by
      rw [List.mem_toFinset, List.mem_map]; rintro ⟨c, hc, rfl⟩
      exact hi_not_lr c (by simp [hc]) c.label_mem_preOrderLabels
    have hi_not_tail_e : i ∉ elderListVerts (m.plug A :: rgt) := fun h ↦ by
      have hmem := elderListVerts_subset_map_label _ h
      simp only [List.mem_toFinset, List.mem_map] at hmem; obtain ⟨d, hd, hdi⟩ := hmem
      exact (List.mem_cons.mp hd).elim (fun h' ↦ (Finset.mem_erase.mp ih_iA).1 (h' ▸ hdi.symm))
        fun hd' ↦ hi_not_lr d (by simp [hd']) (hdi ▸ d.label_mem_preOrderLabels)
    have hi_not_tail_y : i ∉ youngListVerts (m.plug A :: rgt) := fun h ↦ by
      have hmem := youngListVerts_subset_map_label _ h
      simp only [List.mem_toFinset, List.mem_map] at hmem; obtain ⟨d, hd, hdi⟩ := hmem
      exact (List.mem_cons.mp hd).elim (fun h' ↦ (Finset.mem_erase.mp ih_iA).1 (h' ▸ hdi.symm))
        fun hd' ↦ hi_not_lr d (by simp [hd']) (hdi ▸ d.label_mem_preOrderLabels)
    have hi_not_lbi : ∀ (f : OrderedTree ℕ → Finset ℕ) (cs' : List (OrderedTree ℕ)),
        (∀ c ∈ cs', f c ⊆ c.vertexFinset) → (∀ c ∈ cs', i ∉ c.preOrderLabels) →
        i ∉ cs'.toFinset.biUnion f := by
      intro f cs' hf hnot hmem; obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hmem
      have hc' := List.mem_toFinset.mp hc
      exact hnot c hc' (OrderedTree.mem_vertexFinset_iff.mp (hf c hc' hxc))
    have hni_l_e := hi_not_lbi eldVerts l (fun c hc ↦
      (eldVerts_subset_erase_label (hcs_d c (by simp [hc]))).trans (Finset.erase_subset _ _))
      fun c hc ↦ hi_not_lr c (by simp [hc])
    have hni_r_e := hi_not_lbi eldVerts rgt (fun c hc ↦
      (eldVerts_subset_erase_label (hcs_d c (by simp [hc]))).trans (Finset.erase_subset _ _))
      fun c hc ↦ hi_not_lr c (by simp [hc])
    have hni_l_y := hi_not_lbi youngVerts l (fun c hc ↦
      (youngVerts_subset_erase_label (hcs_d c (by simp [hc]))).trans (Finset.erase_subset _ _))
      fun c hc ↦ hi_not_lr c (by simp [hc])
    have hni_r_y := hi_not_lbi youngVerts rgt (fun c hc ↦
      (youngVerts_subset_erase_label (hcs_d c (by simp [hc]))).trans (Finset.erase_subset _ _))
      fun c hc ↦ hi_not_lr c (by simp [hc])
    have hhi := hi_cnt r
    refine ⟨rfl, hperm_node, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [TreeCtx.plug]; rw [youngRoot_node, youngRoot_node]; omega
    · dsimp only [TreeCtx.plug]
      simp only [eld_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · dsimp only [TreeCtx.plug]
      simp only [impe_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · rw [Finset.mem_erase, TreeCtx.plug, OrderedTree.label_node, OrderedTree.mem_vertexFinset_iff]
      exact ⟨hi_r, OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨m.plug A, by simp, hi_pre⟩)⟩
    · dsimp only [TreeCtx.plug]
      simp only [eldVerts_node, hPE1, hPE2, htail_eV, biUnion_append, biUnion_cons, ih_eV,
        Finset.insert_eq]; ac_rfl
    · dsimp only [TreeCtx.plug]; rw [eldVerts_node, hPE1, biUnion_append, biUnion_cons]
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨fun h ↦ hi_not_l_lab (hPEsub h), hi_not_tail_e⟩, ⟨hni_l_e, ⟨ih_niE, hni_r_e⟩⟩⟩
    · dsimp only [TreeCtx.plug]
      rw [youngVerts_node, youngVerts_node, hPY1, hPY2, htail_yV]
      simp only [biUnion_append, biUnion_cons, ih_yV]
      ext x; by_cases hxi : x = i
      · subst hxi; simp only [Finset.mem_union, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, not_false_eq_true, iff_false, not_or]
        exact ⟨⟨fun h ↦ hi_not_l_lab (hPYsub h), htail_yV ▸ hi_not_tail_y⟩,
          ⟨hni_l_y, trivial, hni_r_y⟩⟩
      · simp only [Finset.mem_union, Finset.mem_erase, ne_eq, hxi, not_false_eq_true, true_and]
    · dsimp only [TreeCtx.plug]; rw [youngVerts_node, biUnion_append, biUnion_cons]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ih_iY))
    · dsimp only [TreeCtx.plug]
      have hroot : IsImproperParent (.node r (l ++ m.plug B :: rgt)) ↔
          IsImproperParent (.node r (l ++ m.plug A :: rgt)) := by
        rw [isImproperParent_iff, isImproperParent_iff, OrderedTree.label_node,
          OrderedTree.label_node]
        have hmin_node : minDesc (.node r (l ++ m.plug A :: rgt)) =
            minDesc (.node r (l ++ m.plug B :: rgt)) := minDesc_eq_of_perm hperm_node
        rw [hmin_node]
      simp only [imppVerts_node, biUnion_append, biUnion_cons, hroot]
      ext x; simp only [Finset.mem_erase, Finset.mem_union, ne_eq]
      refine and_congr_right fun hxi ↦ ?_
      have hmem := congrArg (x ∈ ·) ih_im
      simp only [Finset.mem_erase, ne_eq, hxi, not_false_eq_true, true_and] at hmem
      simp only [eq_iff_iff.mp hmem]
    · dsimp only [TreeCtx.plug]; rw [imppVerts_node, biUnion_append, biUnion_cons]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ih_iI))

/-- Membership in `youngListVerts cs` for pairwise-disjoint child subtrees. -/
theorem mem_youngListVerts_iff_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) {i : ℕ} :
    i ∈ youngListVerts cs ↔ ∃ pre c suf, cs = pre ++ c :: suf ∧ c.label = i ∧
      ∀ d ∈ suf, minDesc c ≤ minDesc d := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hpw_xs := (List.pairwise_cons.mp hpw).2
    rw [youngListVerts_cons, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro (h1 | h2)
      · split_ifs at h1 with hx
        exacts [⟨[], x, xs, rfl, (Finset.mem_singleton.mp h1).symm, hx⟩, by simp at h1]
      · obtain ⟨pre, c, suf, hxs, hcl, hsuf⟩ := (ih hpw_xs).mp h2
        exact ⟨x :: pre, c, suf, by simp [hxs], hcl, hsuf⟩
    · rintro ⟨pre, c, suf, hcs, rfl, hsuf⟩
      cases pre with
      | nil =>
        rcases List.cons.inj hcs with ⟨rfl, rfl⟩
        exact Or.inl (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hsuf h, Finset.mem_singleton])
      | cons y ys =>
        exact Or.inr ((ih hpw_xs).mpr ⟨ys, c, suf, (List.cons.inj hcs).2, rfl, hsuf⟩)

/-- Membership in `elderListVerts cs` for pairwise-disjoint child subtrees. -/
theorem mem_elderListVerts_iff_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) {i : ℕ} :
    i ∈ elderListVerts cs ↔ ∃ pre c suf, cs = pre ++ c :: suf ∧ c.label = i ∧
      ∃ d ∈ suf, minDesc d < minDesc c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hpw_xs := (List.pairwise_cons.mp hpw).2
    rw [elderListVerts_cons, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro (h1 | h2)
      · split_ifs at h1 with hx
        exacts [⟨[], x, xs, rfl, (Finset.mem_singleton.mp h1).symm, hx⟩, by simp at h1]
      · obtain ⟨pre, c, suf, hxs, hcl, hsuf⟩ := (ih hpw_xs).mp h2
        exact ⟨x :: pre, c, suf, by simp [hxs], hcl, hsuf⟩
    · rintro ⟨pre, c, suf, hcs, rfl, hsuf⟩
      cases pre with
      | nil =>
        rcases List.cons.inj hcs with ⟨rfl, rfl⟩
        exact Or.inl (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hsuf h, Finset.mem_singleton])
      | cons y ys =>
        exact Or.inr ((ih hpw_xs).mpr ⟨ys, c, suf, (List.cons.inj hcs).2, rfl, hsuf⟩)

end ZetaAt

end Papers.arxiv_1905_02083

end
