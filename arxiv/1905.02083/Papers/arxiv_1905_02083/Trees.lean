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

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.RecursiveTree.OrderedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Card

/-!
# Planar Trees and Cayley Trees

This module formalizes planar trees and Cayley trees together with their tree statistics,
improper-parent characterizations, non-underflow bounds, and the leading-vertex vs improper-edge
identity:

- **Planar trees (`PlanarTree n`)**: ordered rooted trees on `OrderedTree ℕ` rooted at `1` with
  pairwise distinct labels in `Finset.Icc 1 n`, equipped with `minDesc`, `youngRoot`, `eld`,
  `impe`, and `impp`, the improper-parent characterization `isImproperParent_iff`, non-underflow
  bounds (`PlanarTree.one_le_youngRoot`, `PlanarTree.youngRoot_add_eld_add_impe_le`), and Figure 2.
- **Cayley trees (`CayleyTree n`)**: rooted `SimpleGraph` trees on `LabVert n` rooted at `1`, with
  `Fintype.card (CayleyTree n) = n ^ (n - 2)`, `parent`, `children`, `descendants`, `beta`,
  `impe`, `impp`, `degRoot`, `gap`, `isLeading`, `lead`, the improper-parent equivalence
  `CayleyTree.isImproperParent_iff_beta_ne`, and the leading-vertex vs improper-edge identity
  `CayleyTree.lead_eq_sub_impe`.

## Main declarations

- `PlanarTree`, `minDesc`, `youngRoot`, `eld`, `impe`, `impp`, `PlanarTree.one_le_youngRoot`,
  `PlanarTree.youngRoot_add_eld_add_impe_le`, `IsImproperParent`, `isImproperParent_iff`,
  `fig2PlanarTree`
- `LabVert`, `CayleyTree`, `card_cayleyTree`, `CayleyTree.isImproperParent_iff_beta_ne`,
  `CayleyTree.lead_eq_sub_impe`

## Source correspondence

- `greg.tex` (Section 2, Preliminaries):
  - Figure 2 (`figures/aplanar.tex`): `fig2PlanarTree`.
  - Definition 2.4: `isImproperParent_iff`, `CayleyTree.isImproperParent_iff_beta_ne`.
  - Lemma 2.11 (Eq. (7)): `CayleyTree.lead_eq_sub_impe`.

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Planar Trees and Statistics on `OrderedTree ℕ` -/

section PlanarTrees

mutual
  /-- Auxiliary minimum-descendant accumulation across a sibling list. -/
  def minDescAux (acc : ℕ) : List (OrderedTree ℕ) → ℕ
    | [] => acc
    | c :: cs => minDescAux (min acc (minDesc c)) cs

  /-- Minimum vertex label occurring in the subtree `t`. -/
  def minDesc : OrderedTree ℕ → ℕ
    | .node l cs => minDescAux l cs
end

@[simp, grind =] theorem minDesc_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    minDesc (.node l cs) = minDescAux l cs := rfl
@[simp, grind =] theorem minDesc_leaf (l : ℕ) : minDesc (.node l []) = l := rfl
@[simp, grind =] theorem minDescAux_nil (acc : ℕ) : minDescAux acc [] = acc := rfl
@[simp, grind =] theorem minDescAux_cons (acc : ℕ) (c : OrderedTree ℕ)
    (cs : List (OrderedTree ℕ)) :
    minDescAux acc (c :: cs) = minDescAux (min acc (minDesc c)) cs := rfl

private theorem minDescAux_le_acc (acc : ℕ) (cs : List (OrderedTree ℕ)) :
    minDescAux acc cs ≤ acc := by
  induction cs generalizing acc with
  | nil => exact le_rfl
  | cons c cs ih => exact (ih _).trans (min_le_left _ _)

private theorem minDescAux_le_of_mem {acc : ℕ} {cs : List (OrderedTree ℕ)} {c : OrderedTree ℕ}
    (hc : c ∈ cs) : minDescAux acc cs ≤ minDesc c := by
  induction cs generalizing acc with
  | nil => exact nomatch hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hds
    · exact (minDescAux_le_acc _ ds).trans (min_le_right _ _)
    · exact ih hds

private theorem minDescAux_mem_or_eq (acc : ℕ) (cs : List (OrderedTree ℕ)) :
    minDescAux acc cs = acc ∨ ∃ c ∈ cs, minDescAux acc cs = minDesc c := by
  induction cs generalizing acc with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    rw [minDescAux_cons]
    rcases ih (min acc (minDesc c)) with h | ⟨d, hd, hdeq⟩
    · rw [h]; rcases min_choice acc (minDesc c) with hm | hm
      exacts [Or.inl hm, Or.inr ⟨c, List.mem_cons_self, hm⟩]
    · exact Or.inr ⟨d, List.mem_cons_of_mem c hd, hdeq⟩

/-- Every tree's `minDesc` belongs to its `preOrderLabels`. -/
theorem minDesc_mem_preOrderLabels (t : OrderedTree ℕ) : minDesc t ∈ t.preOrderLabels := by
  induction t with | node l cs ih =>
    rw [minDesc_node]
    rcases minDescAux_mem_or_eq l cs with h | ⟨c, hc, hceq⟩
    · rw [h]; exact OrderedTree.label_mem_preOrderLabels _
    · rw [hceq]; exact OrderedTree.mem_preOrderLabels_of_mem_children hc (ih c hc)

/-- `minDesc t` bounds every label in `t.preOrderLabels` from below. -/
theorem minDesc_le_of_mem_preOrderLabels {t : OrderedTree ℕ} {x : ℕ}
    (hx : x ∈ t.preOrderLabels) : minDesc t ≤ x := by
  induction t with | node l cs ih =>
    rw [minDesc_node]
    rcases OrderedTree.mem_preOrderLabels_node_iff.mp hx with rfl | ⟨c, hc, hxc⟩
    · exact minDescAux_le_acc x cs
    · exact (minDescAux_le_of_mem hc).trans (ih c hc hxc)

/-- `minDesc t` is at most the root label `t.label`. -/
theorem minDesc_le_label (t : OrderedTree ℕ) : minDesc t ≤ t.label :=
  minDesc_le_of_mem_preOrderLabels t.label_mem_preOrderLabels

/-- `minDesc t` is at most `minDesc c` for any direct child `c` of `t`. -/
theorem minDesc_le_of_mem_children {t c : OrderedTree ℕ} (hc : c ∈ t.children) :
    minDesc t ≤ minDesc c := by cases t; exact minDescAux_le_of_mem hc

/-- `minDesc t` equals `m` iff `m` is the minimum of `t.preOrderLabels`. -/
theorem minDesc_eq_iff {t : OrderedTree ℕ} {m : ℕ} :
    minDesc t = m ↔ m ∈ t.preOrderLabels ∧ ∀ x ∈ t.preOrderLabels, m ≤ x :=
  ⟨by rintro rfl; exact ⟨minDesc_mem_preOrderLabels t, fun _ ↦ minDesc_le_of_mem_preOrderLabels⟩,
   fun ⟨hm, hle⟩ ↦ le_antisymm (minDesc_le_of_mem_preOrderLabels hm)
     (hle (minDesc t) (minDesc_mem_preOrderLabels t))⟩

/-- Number of younger children in a sibling list. -/
def youngListCount : List (OrderedTree ℕ) → ℕ
  | [] => 0
  | c :: cs => (if ∀ d ∈ cs, minDesc c ≤ minDesc d then 1 else 0) + youngListCount cs

/-- Number of elder children in a sibling list. -/
def elderListCount : List (OrderedTree ℕ) → ℕ
  | [] => 0
  | c :: cs => (if ∃ d ∈ cs, minDesc d < minDesc c then 1 else 0) + elderListCount cs

/-- Number of improper children of a node with label `l` across a sibling list `cs`. -/
def impeListCount (l : ℕ) : List (OrderedTree ℕ) → ℕ
  | [] => 0
  | c :: cs =>
    (if (∀ d ∈ cs, minDesc c ≤ minDesc d) ∧ minDesc c < l then 1 else 0) + impeListCount l cs

@[simp, grind =] theorem youngListCount_nil : youngListCount [] = 0 := rfl
@[simp, grind =] theorem youngListCount_cons (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    youngListCount (c :: cs) =
      (if ∀ d ∈ cs, minDesc c ≤ minDesc d then 1 else 0) + youngListCount cs := rfl
@[simp, grind =] theorem elderListCount_nil : elderListCount [] = 0 := rfl
@[simp, grind =] theorem elderListCount_cons (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    elderListCount (c :: cs) =
      (if ∃ d ∈ cs, minDesc d < minDesc c then 1 else 0) + elderListCount cs := rfl
@[simp, grind =] theorem impeListCount_nil (l : ℕ) : impeListCount l [] = 0 := rfl
@[simp, grind =] theorem impeListCount_cons (l : ℕ) (c : OrderedTree ℕ)
    (cs : List (OrderedTree ℕ)) :
    impeListCount l (c :: cs) =
      (if (∀ d ∈ cs, minDesc c ≤ minDesc d) ∧ minDesc c < l then 1 else 0) +
        impeListCount l cs := rfl

/-- Every sibling is either younger or elder. -/
theorem youngListCount_add_elderListCount (cs : List (OrderedTree ℕ)) :
    youngListCount cs + elderListCount cs = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [youngListCount_cons, elderListCount_cons, List.length_cons]
    split_ifs with h1 h2 h2
    · obtain ⟨d, hd, hlt⟩ := h2; have := h1 d hd; omega
    · omega
    · omega
    · push Not at h1 h2; obtain ⟨d, hd, hlt⟩ := h1; exact absurd hlt (not_lt.mpr (h2 d hd))

/-- Any nonempty sibling list has at least one younger child (its rightmost child). -/
theorem one_le_youngListCount {cs : List (OrderedTree ℕ)} (hcs : cs ≠ []) :
    1 ≤ youngListCount cs := by
  induction cs with
  | nil => exact absurd rfl hcs
  | cons c cs ih => cases cs with
    | nil => simp
    | cons d ds => have := ih (List.cons_ne_nil d ds); rw [youngListCount_cons]; omega

/-- Every improper child in a sibling list is younger. -/
theorem impeListCount_le_youngListCount (l : ℕ) (cs : List (OrderedTree ℕ)) :
    impeListCount l cs ≤ youngListCount cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [impeListCount_cons, youngListCount_cons]
    split_ifs with h1 h2
    · omega
    · exact absurd h1.1 h2
    · omega
    · omega

/-- When `l` is at most every `minDesc c` for `c ∈ cs`, `impeListCount l cs = 0`. -/
theorem impeListCount_eq_zero_of_forall_le {l : ℕ} {cs : List (OrderedTree ℕ)}
    (h : ∀ c ∈ cs, l ≤ minDesc c) : impeListCount l cs = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [impeListCount_cons]; have hc := h c List.mem_cons_self
    have hcs := ih fun d hd ↦ h d (List.mem_cons_of_mem c hd)
    split_ifs with hcond
    · exact absurd hcond.2 (not_lt.mpr hc)
    · simp [hcs]

/-- Positive `impeListCount l cs` iff some child `c ∈ cs` is younger with `minDesc c < l`. -/
theorem impeListCount_pos_iff {l : ℕ} {cs : List (OrderedTree ℕ)} :
    0 < impeListCount l cs ↔
      ∃ pre suf c, cs = pre ++ c :: suf ∧ (∀ d ∈ suf, minDesc c ≤ minDesc d) ∧
        minDesc c < l := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [impeListCount_cons]; constructor
    · intro h; by_cases hcond : (∀ d ∈ cs, minDesc c ≤ minDesc d) ∧ minDesc c < l
      · exact ⟨[], cs, c, rfl, hcond.1, hcond.2⟩
      · have h' : 0 < impeListCount l cs := by split_ifs at h; omega
        obtain ⟨pre, suf, d, hcs, hsuf, hlt⟩ := ih.mp h'
        exact ⟨c :: pre, suf, d, by simp [hcs], hsuf, hlt⟩
    · rintro ⟨pre, suf, d, hcs, hsuf, hlt⟩; cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs; rcases hcs with ⟨rfl, rfl⟩;
        have hcond : (∀ e ∈ cs, minDesc c ≤ minDesc e) ∧ minDesc c < l := ⟨hsuf, hlt⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; omega
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hcs; rcases hcs with ⟨rfl, rfl⟩
        have hsub : 0 < impeListCount l (xs ++ d :: suf) := ih.mpr ⟨xs, suf, d, rfl, hsuf, hlt⟩
        omega

/-- Number of younger children of the root of an ordered tree. -/
def youngRoot (t : OrderedTree ℕ) : ℕ := youngListCount t.children

/-- Definitional characterization of `youngRoot`. -/
theorem youngRoot_def (t : OrderedTree ℕ) : youngRoot t = youngListCount t.children := rfl

@[simp, grind =] theorem youngRoot_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    youngRoot (.node l cs) = youngListCount cs := rfl

/-- Total number of elder vertices in `t`. -/
def eld (t : OrderedTree ℕ) : ℕ := (t.subtrees.map fun s ↦ elderListCount s.children).sum

/-- Definitional characterization of `eld`. -/
theorem eld_def (t : OrderedTree ℕ) :
    eld t = (t.subtrees.map fun s ↦ elderListCount s.children).sum := rfl

/-- Total number of improper edges in `t`. -/
def impe (t : OrderedTree ℕ) : ℕ := (t.subtrees.map fun s ↦ impeListCount s.label s.children).sum

/-- Definitional characterization of `impe`. -/
theorem impe_def (t : OrderedTree ℕ) :
    impe t = (t.subtrees.map fun s ↦ impeListCount s.label s.children).sum := rfl

@[simp, grind =] theorem eld_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    eld (.node l cs) = elderListCount cs + (cs.map eld).sum := by
  rw [eld, OrderedTree.subtrees_node, List.map_cons, List.sum_cons, OrderedTree.children_node]
  congr 1; induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons]
    exact congrArg _ ih

@[simp, grind =] theorem impe_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    impe (.node l cs) = impeListCount l cs + (cs.map impe).sum := by
  rw [impe, OrderedTree.subtrees_node, List.map_cons, List.sum_cons, OrderedTree.label_node,
    OrderedTree.children_node]
  congr 1; induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons]
    exact congrArg _ ih

/-- A node `t` is an improper parent when it has at least one improper child. -/
def IsImproperParent (t : OrderedTree ℕ) : Prop := 0 < impeListCount t.label t.children

/-- Definitional characterization of `IsImproperParent`. -/
theorem isImproperParent_def (t : OrderedTree ℕ) :
    IsImproperParent t ↔ 0 < impeListCount t.label t.children := Iff.rfl

instance instDecidableIsImproperParent (t : OrderedTree ℕ) : Decidable (IsImproperParent t) :=
  inferInstanceAs (Decidable (0 < impeListCount t.label t.children))

private theorem exists_min_of_minDesc_lt {l : ℕ} {cs : List (OrderedTree ℕ)}
    (hlt : minDesc (.node l cs) < l) :
    ∃ pre suf c, cs = pre ++ c :: suf ∧ (∀ d ∈ suf, minDesc c ≤ minDesc d) ∧ minDesc c < l := by
  have hcs_ex : ∃ c ∈ cs, minDesc c = minDesc (.node l cs) := by
    rcases minDescAux_mem_or_eq l cs with heq | ⟨c, hc, hceq⟩
    · rw [minDesc_node, heq] at hlt; exact absurd hlt (lt_irrefl l)
    · exact ⟨c, hc, hceq.symm⟩
  have hgo : ∀ (m : ℕ) (xs : List (OrderedTree ℕ)),
      (∃ c ∈ xs, minDesc c = m) → (∀ d ∈ xs, m ≤ minDesc d) →
        ∃ pre suf c, xs = pre ++ c :: suf ∧ (∀ d ∈ suf, minDesc c ≤ minDesc d) ∧
          minDesc c = m := by
    intro m xs hex hle; induction xs with
    | nil => rcases hex with ⟨_, h, _⟩; exact nomatch h
    | cons x xs ih =>
      by_cases htail : ∃ c ∈ xs, minDesc c = m
      · obtain ⟨pre, suf, c, hxs, hsuf, hcm⟩ :=
          ih htail fun d hd ↦ hle d (List.mem_cons_of_mem x hd)
        exact ⟨x :: pre, suf, c, by simp [hxs], hsuf, hcm⟩
      · have hxm : minDesc x = m := by
          rcases hex with ⟨c, hc, hcm⟩
          exact (List.mem_cons.mp hc).elim (· ▸ hcm) fun hxs ↦ absurd ⟨c, hxs, hcm⟩ htail
        exact ⟨[], xs, x, rfl, fun d hd ↦ hxm ▸ hle d (List.mem_cons_of_mem x hd), hxm⟩
  obtain ⟨pre, suf, c, hcs, hsuf, hcm⟩ := hgo _ cs hcs_ex fun _ ↦ minDescAux_le_of_mem
  exact ⟨pre, suf, c, hcs, hsuf, hcm ▸ hlt⟩

/-- Improper-parent characterization on `OrderedTree ℕ`: a vertex has an improper child iff its
minimum descendant label differs from its own label. -/
theorem isImproperParent_iff (t : OrderedTree ℕ) :
    IsImproperParent t ↔ minDesc t ≠ t.label := by
  cases t with | node l cs =>
    rw [IsImproperParent, OrderedTree.label_node, OrderedTree.children_node,
      impeListCount_pos_iff]
    constructor
    · rintro ⟨pre, suf, c, rfl, _, hlt⟩ heq
      have := minDesc_le_of_mem_children (t := .node l (pre ++ c :: suf)) (c := c) (by simp)
      omega
    · intro hne; have hle := minDesc_le_label (.node l cs); rw [OrderedTree.label_node] at hle
      exact exists_min_of_minDesc_lt (lt_of_le_of_ne hle hne)

/-- Total number of improper parents in `t`. -/
def impp (t : OrderedTree ℕ) : ℕ := t.subtrees.countP (fun s ↦ decide (IsImproperParent s))

/-- Definitional characterization of `impp`. -/
theorem impp_def (t : OrderedTree ℕ) :
    impp t = t.subtrees.countP (fun s ↦ decide (IsImproperParent s)) := rfl

@[simp, grind =] theorem impp_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    impp (.node l cs) =
      (if IsImproperParent (.node l cs) then 1 else 0) + (cs.map impp).sum := by
  rw [impp, OrderedTree.subtrees_node, List.countP_cons, List.countP_flatten, List.map_map]
  simp only [Function.comp_def, decide_eq_true_eq]
  rw [Nat.add_comm]
  rfl

private theorem sum_map_eld_add_impe_le (cs : List (OrderedTree ℕ))
    (ih : ∀ c ∈ cs, eld c + impe c ≤ c.nodeCount - 1) :
    (cs.map eld).sum + (cs.map impe).sum ≤ (cs.map (fun c ↦ c.nodeCount - 1)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ihcs =>
    simp only [List.map_cons, List.sum_cons]
    have hc := ih c List.mem_cons_self
    have hcs := ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
    omega

private theorem length_add_sum_nodeCount_sub_one (cs : List (OrderedTree ℕ)) :
    cs.length + (cs.map (fun c ↦ c.nodeCount - 1)).sum = (cs.map OrderedTree.nodeCount).sum := by
  induction cs with
  | nil => simp
  | cons c cs ihcs =>
    have := c.one_le_nodeCount; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem eld_add_impe_le_nodeCount_sub_one (t : OrderedTree ℕ) :
    eld t + impe t ≤ t.nodeCount - 1 := by
  induction t with | node l cs ih =>
    rw [eld_node, impe_node, OrderedTree.nodeCount_node]
    have := youngListCount_add_elderListCount cs; have := impeListCount_le_youngListCount l cs
    have := sum_map_eld_add_impe_le cs ih; have := length_add_sum_nodeCount_sub_one cs; omega

/-- Planar trees rooted at `1` labelled on `Finset.Icc 1 n`. -/
abbrev PlanarTree (n : ℕ) : Type :=
  {t : OrderedTree ℕ // t.label = 1 ∧ t.IsDistinctLabels ∧ t.vertexFinset = Finset.Icc 1 n}

/-- Scoped `Fintype` instance on `PlanarTree n`. -/
noncomputable scoped instance instFintypePlanarTree (n : ℕ) : Fintype (PlanarTree n) := by
  have hfin := OrderedTree.finite_setOf_isDistinctLabels_vertexFinset_eq (Finset.Icc 1 n)
  let f : PlanarTree n →
      {t : OrderedTree ℕ // t.IsDistinctLabels ∧ t.vertexFinset = Finset.Icc 1 n} :=
    fun t ↦ ⟨t.1, t.2.2⟩
  let _ : Finite {t : OrderedTree ℕ // t.IsDistinctLabels ∧ t.vertexFinset = Finset.Icc 1 n} := hfin
  let _ : Finite (PlanarTree n) := Finite.of_injective f fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact Fintype.ofFinite (PlanarTree n)

/-- Every planar tree of size `n + 1 ≥ 2` has at least one younger root child. -/
theorem PlanarTree.one_le_youngRoot {n : ℕ} (hn : 1 ≤ n) (t : PlanarTree (n + 1)) :
    1 ≤ youngRoot t.1 := by
  rcases t with ⟨⟨l, cs⟩, hl, hd, hv⟩; rw [OrderedTree.label_node] at hl; subst hl
  rw [youngRoot, OrderedTree.children_node]; refine one_le_youngListCount ?_; rintro rfl
  have hcard := congrArg Finset.card hv
  rw [OrderedTree.card_vertexFinset_of_isDistinctLabels hd, OrderedTree.nodeCount_leaf,
    Nat.card_Icc] at hcard; omega

/-- Combined edge bound on `PlanarTree (n + 1)`: `youngRoot + eld + impe ≤ n`. -/
theorem PlanarTree.youngRoot_add_eld_add_impe_le {n : ℕ} (t : PlanarTree (n + 1)) :
    youngRoot t.1 + eld t.1 + impe t.1 ≤ n := by
  rcases t with ⟨⟨l, cs⟩, hl, hd, hv⟩; rw [OrderedTree.label_node] at hl; subst hl
  have hmin : ∀ c ∈ cs, 1 ≤ minDesc c := fun c hc ↦ by
    have hmem := OrderedTree.mem_vertexFinset_iff.mpr
      (OrderedTree.mem_preOrderLabels_of_mem_children (t := .node 1 cs) hc
        (minDesc_mem_preOrderLabels c))
    rw [hv, Finset.mem_Icc] at hmem; exact hmem.1
  have himp0 := impeListCount_eq_zero_of_forall_le hmin
  have hy_add := youngListCount_add_elderListCount cs
  have hsum := sum_map_eld_add_impe_le cs fun c _ ↦ eld_add_impe_le_nodeCount_sub_one c
  have hlen := length_add_sum_nodeCount_sub_one cs
  have hcard : (OrderedTree.node 1 cs).nodeCount = n + 1 := by
    rw [← OrderedTree.card_vertexFinset_of_isDistinctLabels hd, hv, Nat.card_Icc]; omega
  rw [youngRoot, OrderedTree.children_node, eld_node, impe_node, himp0]
  rw [OrderedTree.nodeCount_node] at hcard; omega

/-- Planar tree of size `14` realizing `youngRoot = 2`, `eld = 5`, `impe = 5`, and `impp = 4`. -/
def fig2PlanarTree : PlanarTree 14 :=
  ⟨.node 1
    [ .node 3 [.node 9 [], .node 14 [.node 11 [], .node 2 [], .node 12 [], .node 7 []]]
    , .node 8 [], .node 5 [.node 4 [], .node 10 [.node 13 [], .node 6 []]] ], by decide⟩

/-- Verified statistic values on `fig2PlanarTree`. -/
theorem fig2PlanarTree_stats :
    youngRoot fig2PlanarTree.1 = 2 ∧ eld fig2PlanarTree.1 = 5 ∧
      impe fig2PlanarTree.1 = 5 ∧ impp fig2PlanarTree.1 = 4 := by decide

end PlanarTrees

/-! ### 2. Cayley Trees and the Leading-Vertex vs Improper-Edge Identity -/

section CayleyTrees

/-- Labelled vertex set `[1..n]`. -/
abbrev LabVert (n : ℕ) : Type := {i : ℕ // 1 ≤ i ∧ i ≤ n}

/-- Explicit bijection between `LabVert n` and `Fin n`. -/
def labVertEquivFin (n : ℕ) : LabVert n ≃ Fin n where
  toFun i := ⟨i.1 - 1, by have := i.2; omega⟩
  invFun k := ⟨k.1 + 1, Nat.succ_pos _, Nat.succ_le_of_lt k.2⟩
  left_inv i := Subtype.ext (by have := i.2; dsimp; omega)
  right_inv k := Fin.ext (Nat.add_sub_cancel k.1 1)

/-- Scoped `Fintype` instance on `LabVert n`. -/
scoped instance instFintypeLabVert (n : ℕ) : Fintype (LabVert n) :=
  Fintype.ofEquiv (Fin n) (labVertEquivFin n).symm

/-- Cardinality of `LabVert n`. -/
theorem card_labVert (n : ℕ) : Fintype.card (LabVert n) = n :=
  (Fintype.card_congr (labVertEquivFin n)).trans (Fintype.card_fin n)

/-- Canonical root vertex `1` in `LabVert n` when `1 ≤ n`. -/
def rootVert {n : ℕ} (hn : 1 ≤ n) : LabVert n := ⟨1, le_rfl, hn⟩

/-- A Cayley tree of size `n` rooted at `1`. -/
@[ext] structure CayleyTree (n : ℕ) : Type where
  /-- Underlying `SimpleGraph` on `LabVert n`. -/
  graph : SimpleGraph (LabVert n)
  /-- Witness that `graph` is a tree. -/
  isTree : graph.IsTree

/-- Equivalence between `CayleyTree n` and `{T : SimpleGraph (LabVert n) // T.IsTree}`. -/
def cayleyTreeEquivSubtype (n : ℕ) :
    CayleyTree n ≃ {T : SimpleGraph (LabVert n) // T.IsTree} where
  toFun T := ⟨T.graph, T.isTree⟩
  invFun T := ⟨T.1, T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeCayleyTree (n : ℕ) : Fintype (CayleyTree n) := by
  classical
  let _ : Finite (SimpleGraph (LabVert n)) :=
    Finite.of_injective (fun G : SimpleGraph (LabVert n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  let _ : Finite (CayleyTree n) :=
    Finite.of_equiv {T : SimpleGraph (LabVert n) // T.IsTree} (cayleyTreeEquivSubtype n).symm
  exact Fintype.ofFinite (CayleyTree n)

/-- Cayley's formula: for `1 ≤ n`, `Fintype.card (CayleyTree n) = n ^ (n - 2)`. -/
theorem card_cayleyTree (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (CayleyTree n) = n ^ (n - 2) := by
  classical
  let _ : Nonempty (LabVert n) := ⟨rootVert hn⟩
  let _ : Finite (SimpleGraph (LabVert n)) :=
    Finite.of_injective (fun G : SimpleGraph (LabVert n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  let _ : Fintype {T : SimpleGraph (LabVert n) // T.IsTree} := Fintype.ofFinite _
  rw [Fintype.card_congr (cayleyTreeEquivSubtype n), SimpleGraph.fintypeCard_isTree, card_labVert]

namespace CayleyTree

theorem one_le {n : ℕ} (T : CayleyTree n) : 1 ≤ n := by
  obtain ⟨v⟩ := T.isTree.connected.nonempty; exact le_trans v.2.1 v.2.2

/-- Canonical root `1` of a `CayleyTree n`. -/
def root {n : ℕ} (T : CayleyTree n) : LabVert n := rootVert T.one_le
@[simp, grind =] theorem root_val {n : ℕ} (T : CayleyTree n) : T.root.1 = 1 := rfl

/-- Parent of `i` in `T` rooted at `1`. -/
noncomputable def parent {n : ℕ} (T : CayleyTree n) (i : LabVert n) : LabVert n :=
  T.isTree.treeParent T.root i

/-- Definitional characterization of `CayleyTree.parent`. -/
theorem parent_def {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.parent i = T.isTree.treeParent T.root i := rfl

@[simp, grind =] theorem parent_root {n : ℕ} (T : CayleyTree n) : T.parent T.root = T.root :=
  T.isTree.treeParent_root T.root

/-- Finset of direct children of `i` in `T`. -/
noncomputable def children {n : ℕ} (T : CayleyTree n) (i : LabVert n) : Finset (LabVert n) := by
  classical exact Finset.univ.filter fun j ↦ T.isTree.IsChild T.root i j
@[simp, grind =] theorem mem_children_iff {n : ℕ} (T : CayleyTree n) {i j : LabVert n} :
    j ∈ T.children i ↔ T.isTree.IsChild T.root i j := by classical simp [children]

/-- Finset of descendants of `i` in `T` (including `i` itself). -/
noncomputable def descendants {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    Finset (LabVert n) := by
  classical exact Finset.univ.filter fun j ↦ T.isTree.IsAncestor T.root i j
@[simp, grind =] theorem mem_descendants_iff {n : ℕ} (T : CayleyTree n) {i j : LabVert n} :
    j ∈ T.descendants i ↔ T.isTree.IsAncestor T.root i j := by classical simp [descendants]
theorem self_mem_descendants {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    i ∈ T.descendants i := (mem_descendants_iff T).mpr (T.isTree.isAncestor_refl T.root i)
@[simp] theorem descendants_root {n : ℕ} (T : CayleyTree n) :
    T.descendants T.root = Finset.univ := by ext j; simp

theorem descendants_subset_of_mem_children {n : ℕ} {T : CayleyTree n} {i j : LabVert n}
    (hj : j ∈ T.children i) : T.descendants j ⊆ T.descendants i := fun _ hw ↦
  (mem_descendants_iff T).mpr (T.isTree.isAncestor_trans ((mem_children_iff T).mp hj).isAncestor
    ((mem_descendants_iff T).mp hw))

theorem notMem_descendants_of_mem_children {n : ℕ} {T : CayleyTree n} {i j : LabVert n}
    (hj : j ∈ T.children i) : i ∉ T.descendants j := by
  rw [mem_descendants_iff]; exact T.isTree.notMem_sector_of_isChild ((mem_children_iff T).mp hj)

theorem disjoint_descendants_of_mem_children_ne {n : ℕ} {T : CayleyTree n}
    {i j₁ j₂ : LabVert n} (hj₁ : j₁ ∈ T.children i) (hj₂ : j₂ ∈ T.children i) (hne : j₁ ≠ j₂) :
    Disjoint (T.descendants j₁) (T.descendants j₂) := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂; rw [mem_descendants_iff] at hw₁ hw₂
  exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne
    ((mem_children_iff T).mp hj₁) ((mem_children_iff T).mp hj₂) hne) hw₁ hw₂

/-- Descendant vertex achieving `T.beta i`. -/
noncomputable def betaVert {n : ℕ} (T : CayleyTree n) (i : LabVert n) : LabVert n :=
  (T.descendants i).min' ⟨i, T.self_mem_descendants i⟩

/-- Minimum label in the descendants of `i` in `T`. -/
noncomputable def beta {n : ℕ} (T : CayleyTree n) (i : LabVert n) : ℕ := (T.betaVert i).1

/-- Definitional characterization of `CayleyTree.beta`. -/
theorem beta_def {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.beta i = (T.betaVert i).1 := rfl

theorem betaVert_mem_descendants {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.betaVert i ∈ T.descendants i := Finset.min'_mem _ _
theorem beta_le_of_mem_descendants {n : ℕ} {T : CayleyTree n} {i j : LabVert n}
    (hj : j ∈ T.descendants i) : T.beta i ≤ j.1 := Finset.min'_le (T.descendants i) j hj
theorem beta_le_self {n : ℕ} (T : CayleyTree n) (i : LabVert n) : T.beta i ≤ i.1 :=
  T.beta_le_of_mem_descendants (T.self_mem_descendants i)

@[simp, grind =] theorem beta_root {n : ℕ} (T : CayleyTree n) : T.beta T.root = 1 := by
  have hle : T.beta T.root ≤ T.root.1 := T.beta_le_self T.root
  have hge : 1 ≤ (T.betaVert T.root).1 := (T.betaVert T.root).2.1
  have hr : T.root.1 = 1 := rfl
  change (T.betaVert T.root).1 = 1
  change (T.betaVert T.root).1 ≤ T.root.1 at hle
  omega

theorem beta_le_of_mem_children {n : ℕ} {T : CayleyTree n} {i j : LabVert n}
    (hj : j ∈ T.children i) : T.beta i ≤ T.beta j :=
  T.beta_le_of_mem_descendants
    (T.descendants_subset_of_mem_children hj (T.betaVert_mem_descendants j))

theorem beta_injOn_children {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    Set.InjOn T.beta (T.children i : Set (LabVert n)) := by
  intro j₁ hj₁ j₂ hj₂ heq; by_contra hne
  exact Finset.disjoint_left.mp (T.disjoint_descendants_of_mem_children_ne hj₁ hj₂ hne)
    (T.betaVert_mem_descendants j₁) ((Subtype.ext heq : T.betaVert j₁ = T.betaVert j₂) ▸
      T.betaVert_mem_descendants j₂)

/-- Predicate that `(i, j)` is an improper child edge of `T`. -/
def isImproperEdge {n : ℕ} (T : CayleyTree n) (i j : LabVert n) : Prop :=
  T.isTree.IsChild T.root i j ∧ T.beta j < i.1

@[simp, grind =] theorem isImproperEdge_iff {n : ℕ} (T : CayleyTree n) (i j : LabVert n) :
    T.isImproperEdge i j ↔ T.isTree.IsChild T.root i j ∧ T.beta j < i.1 := Iff.rfl

/-- Total number of improper edges in `T`. -/
noncomputable def impe {n : ℕ} (T : CayleyTree n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : LabVert n ↦ j ≠ T.root ∧ T.beta j < (T.parent j).1).card

/-- Characterization of `CayleyTree.impe` as the cardinality of non-root vertices with
`T.beta j < (T.parent j).1`. -/
theorem impe_eq_ncard {n : ℕ} (T : CayleyTree n) :
    T.impe = {j : LabVert n | j ≠ T.root ∧ T.beta j < (T.parent j).1}.ncard := by
  classical
  rw [impe, Set.ncard_eq_toFinset_card']
  congr 1; ext j; simp

theorem impe_eq_ncard_pairs {n : ℕ} (T : CayleyTree n) :
    T.impe = {e : LabVert n × LabVert n | T.isImproperEdge e.1 e.2}.ncard := by
  classical
  have hset : {e : LabVert n × LabVert n | T.isImproperEdge e.1 e.2} =
      ↑(Finset.univ.filter fun e : LabVert n × LabVert n ↦ T.isImproperEdge e.1 e.2) := by
    ext e; simp
  rw [impe, hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun j _ ↦ (T.parent j, j)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨T.isTree.isChild_treeParent hj.1, hj.2⟩
  · rintro ⟨i, j⟩ he
    obtain ⟨_, he_child, he_lt⟩ := Finset.mem_filter.mp he
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_child.ne_root, ?_⟩,
      Prod.ext (T.isTree.isAncestor_treeParent_of_isChild he_child) rfl⟩
    dsimp only [parent]; rw [T.isTree.isAncestor_treeParent_of_isChild he_child]; exact he_lt

theorem impe_le_pred {n : ℕ} (T : CayleyTree n) : T.impe ≤ n - 1 := by
  classical
  have hsub : (Finset.univ.filter fun j : LabVert n ↦ j ≠ T.root ∧ T.beta j < (T.parent j).1) ⊆
      Finset.univ.erase T.root := fun j hj ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_univ j⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_labVert] at hle

/-- Predicate that `i` has at least one improper child in `T`. -/
def isImproperParent {n : ℕ} (T : CayleyTree n) (i : LabVert n) : Prop :=
  ∃ j ∈ T.children i, T.beta j < i.1

@[simp, grind =] theorem isImproperParent_iff {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.isImproperParent i ↔ ∃ j ∈ T.children i, T.beta j < i.1 := Iff.rfl

/-- Total number of improper parents in `T`. -/
noncomputable def impp {n : ℕ} (T : CayleyTree n) : ℕ := by
  classical exact (Finset.univ.filter fun i : LabVert n ↦ T.isImproperParent i).card

/-- Characterization of `CayleyTree.impp` as the cardinality of improper parents. -/
theorem impp_eq_ncard {n : ℕ} (T : CayleyTree n) :
    T.impp = {i : LabVert n | T.isImproperParent i}.ncard := by
  classical
  rw [impp, Set.ncard_eq_toFinset_card']
  congr 1; ext i; simp

/-- Improper-parent equivalence for `CayleyTree`: `i` is an improper parent iff `T.beta i ≠ i.1`. -/
theorem isImproperParent_iff_beta_ne {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.isImproperParent i ↔ T.beta i ≠ i.1 := by
  constructor
  · rintro ⟨j, hj, hlt⟩ heq; have := T.beta_le_of_mem_children hj; omega
  · intro hne
    have hlt : T.beta i < i.1 := lt_of_le_of_ne (T.beta_le_self i) hne
    have hbv_ne : T.betaVert i ≠ i := fun h ↦ by
      have := congrArg Subtype.val h; change T.beta i = i.1 at this; omega
    obtain ⟨j, ⟨hj_child, hj_desc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child).mp
      ⟨(T.mem_descendants_iff).mp (T.betaVert_mem_descendants i), hbv_ne⟩
    refine ⟨j, (T.mem_children_iff).mpr hj_child, ?_⟩
    have hle := T.beta_le_of_mem_descendants ((T.mem_descendants_iff).mpr hj_desc)
    change T.beta j ≤ T.beta i at hle; omega

/-- Degree of the root `1` in `T`. -/
noncomputable def degRoot {n : ℕ} (T : CayleyTree n) : ℕ := (T.children T.root).card

/-- Definitional characterization of `CayleyTree.degRoot`. -/
theorem degRoot_def {n : ℕ} (T : CayleyTree n) : T.degRoot = (T.children T.root).card := rfl

/-- Greater ancestors path `gap(i)` in `T`. -/
noncomputable def gap {n : ℕ} (T : CayleyTree n) (i : LabVert n) : List (LabVert n) :=
  ((T.isTree.uniquePath T.root i).support.reverse.takeWhile
    (fun j ↦ decide (i.1 ≤ j.1))).reverse

/-- Definitional characterization of `CayleyTree.gap`. -/
theorem gap_def {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.gap i =
      ((T.isTree.uniquePath T.root i).support.reverse.takeWhile
        (fun j ↦ decide (i.1 ≤ j.1))).reverse := rfl

theorem gap_ne_nil {n : ℕ} (T : CayleyTree n) (i : LabVert n) : T.gap i ≠ [] := by
  rw [gap]
  have hrev_ne : (T.isTree.uniquePath T.root i).support.reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hhead : (T.isTree.uniquePath T.root i).support.reverse.head hrev_ne = i := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support]
  cases hrev : (T.isTree.uniquePath T.root i).support.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons a l =>
    have ha : a = i := by simpa [hrev] using hhead
    subst ha; simp

/-- Initial vertex `a_p` of `T.gap i`. -/
noncomputable def gapHead {n : ℕ} (T : CayleyTree n) (i : LabVert n) : LabVert n :=
  (T.gap i).head (T.gap_ne_nil i)

/-- Definitional characterization of `CayleyTree.gapHead`. -/
theorem gapHead_def {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.gapHead i = (T.gap i).head (T.gap_ne_nil i) := rfl

/-- A vertex `i` is leading if `T.beta (T.gapHead i) = i.1`. -/
def isLeading {n : ℕ} (T : CayleyTree n) (i : LabVert n) : Prop := T.beta (T.gapHead i) = i.1

@[simp, grind =] theorem isLeading_iff {n : ℕ} (T : CayleyTree n) (i : LabVert n) :
    T.isLeading i ↔ T.beta (T.gapHead i) = i.1 := Iff.rfl

/-- Total number of leading vertices in `T`. -/
noncomputable def lead {n : ℕ} (T : CayleyTree n) : ℕ := by
  classical exact (Finset.univ.filter fun i : LabVert n ↦ T.isLeading i).card

/-- Characterization of `CayleyTree.lead` as the cardinality of leading vertices. -/
theorem lead_eq_ncard {n : ℕ} (T : CayleyTree n) :
    T.lead = {i : LabVert n | T.isLeading i}.ncard := by
  classical
  rw [lead, Set.ncard_eq_toFinset_card']
  congr 1; ext i; simp

@[simp] theorem gap_root {n : ℕ} (T : CayleyTree n) : T.gap T.root = [T.root] := by simp [gap]
@[simp] theorem gapHead_root {n : ℕ} (T : CayleyTree n) : T.gapHead T.root = T.root := by
  simp [gapHead]
theorem isLeading_root {n : ℕ} (T : CayleyTree n) : T.isLeading T.root := by simp [isLeading]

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

private theorem support_uniquePath_eq_append_parent {n : ℕ} (T : CayleyTree n)
    {v : LabVert n} (hv : v ≠ T.root) :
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
    rw [← htail] at hmem
    exact absurd hmem (List.nodup_cons.mp hnd).1
  | x :: xs, [], t₁, _, hnd, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    have hmem : x ∈ xs ++ x :: t₁ := by simp
    exact absurd hmem (List.nodup_cons.mp hnd).1
  | x :: xs, y :: ys, t₁, t₂, hnd, h => by
    simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, htail⟩
    obtain ⟨h1, h2⟩ := list_append_eq_of_nodup_mid (List.nodup_cons.mp hnd).2 htail
    exact ⟨congrArg (x :: ·) h1, h2⟩

private theorem gap_step_of_ne {n : ℕ} (T : CayleyTree n) {i : LabVert n} (hi : i ≠ T.root) :
    T.gapHead i ≠ T.root ∧ (T.parent (T.gapHead i)).1 < i.1 := by
  let p : LabVert n → Bool := fun j ↦ decide (i.1 ≤ j.1)
  let L := (T.isTree.uniquePath T.root i).support
  have hrev_nil : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hp_head : p (L.reverse.head hrev_nil) = true := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support]; exact decide_eq_true le_rfl
  have hlast : L.reverse.getLast hrev_nil = T.root := by
    rw [List.getLast_reverse, SimpleGraph.Walk.head_support]
  have hp_last : p (L.reverse.getLast hrev_nil) = false := by
    rw [hlast, decide_eq_false_iff_not, not_le]
    have := i.2.1; have : T.root.1 = 1 := rfl; have : i.1 ≠ 1 := fun h ↦ hi (Subtype.ext h); omega
  let pref := L.reverse.takeWhile p; let rest := L.reverse.dropWhile p
  have hsplit : pref ++ rest = L.reverse := List.takeWhile_append_dropWhile
  have hpref_ne : pref ≠ [] := by
    cases h : L.reverse with
    | nil => exact absurd h hrev_nil
    | cons x xs =>
      have hx : p x = true := by simpa [h] using hp_head
      have hpe : pref = x :: xs.takeWhile p := by simp [pref, h, hx]
      rw [hpe]; exact List.cons_ne_nil _ _
  have hrest_ne : rest ≠ [] := fun h0 ↦ by
    rw [h0, List.append_nil] at hsplit
    have hmem : L.reverse.getLast hrev_nil ∈ pref := by rw [hsplit]; exact List.getLast_mem hrev_nil
    have hbt := mem_takeWhile_true hmem
    rw [hp_last] at hbt; cases hbt
  let b := pref.getLast hpref_ne; let a := rest.head hrest_ne
  have ha_false : p a = false := head_dropWhile_false hrest_ne
  have hpref_rev_ne : pref.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hpref_ne
  have hb_eq : T.gapHead i = b := by
    dsimp only [gapHead, gap]
    exact List.head_reverse hpref_rev_ne
  have hL_eq : L = rest.reverse ++ pref.reverse := by
    simpa [List.reverse_append] using (congrArg List.reverse hsplit).symm
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, pref.reverse = b :: t₁ := by
    cases hp : pref.reverse with
    | nil => exact absurd hp hpref_rev_ne
    | cons z zs =>
      have hz : z = b := by
        have h1 : pref.reverse.head hpref_rev_ne = b := List.head_reverse hpref_rev_ne
        simpa [hp] using h1
      exact ⟨zs, hz ▸ rfl⟩
  have hb_mem : b ∈ L := by rw [hL_eq, ht₁]; simp
  have hb_ne : b ≠ T.root := fun hbr ↦ by
    have hbt : p (pref.getLast hpref_ne) = true := mem_takeWhile_true (List.getLast_mem hpref_ne)
    change p b = true at hbt
    rw [hbr, ← hlast, hp_last] at hbt; cases hbt
  have hLb : L = (T.isTree.uniquePath T.root (T.parent b)).support ++
      (b :: (T.isTree.uniquePath b i).support.tail) := by
    have hsupp :=
      congrArg SimpleGraph.Walk.support (T.isTree.uniquePath_append_of_mem_support hb_mem)
    rw [SimpleGraph.Walk.support_append, support_uniquePath_eq_append_parent T hb_ne,
      List.append_assoc] at hsupp; simpa using hsupp.symm
  have hL_split1 : L = rest.reverse ++ b :: t₁ := by rwa [ht₁] at hL_eq
  have hrest_eq : rest.reverse = (T.isTree.uniquePath T.root (T.parent b)).support :=
    (list_append_eq_of_nodup_mid (hL_split1 ▸ (T.isTree.uniquePath_isPath T.root i).support_nodup)
      (hL_split1.symm.trans hLb)).1
  have ha_parent : a = T.parent b := by
    have hrev_ne' : rest.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hrest_ne
    have hlast_r : rest.reverse.getLast hrev_ne' = a := List.getLast_reverse hrev_ne'
    rw [← hlast_r]; simp_rw [hrest_eq]; exact SimpleGraph.Walk.getLast_support _
  rw [hb_eq]; refine ⟨hb_ne, ?_⟩; rw [← ha_parent]
  exact not_le.mp (decide_eq_false_iff_not.mp ha_false)

private theorem takeWhile_append_eq_left {α : Type*} (p : α → Bool) (A B : List α)
    (hA : ∀ x ∈ A, p x = true) (hB : B ≠ []) (hhead : p (B.head hB) = false) :
    (A ++ B).takeWhile p = A := by
  induction A with
  | nil =>
    cases B with
    | nil => exact absurd rfl hB
    | cons y ys => simp [show p y = false from hhead]
  | cons x xs ih =>
    have hx : p x = true := hA x List.mem_cons_self
    simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    exact congrArg (x :: ·) (ih fun z hz ↦ hA z (List.mem_cons_of_mem x hz))

private theorem gapHead_betaVert_of_proper {n : ℕ} (T : CayleyTree n) {b : LabVert n}
    (hb : b ≠ T.root) (hprop : (T.parent b).1 ≤ T.beta b) :
    let u := T.betaVert b; u ≠ T.root ∧ T.gapHead u = b ∧ T.isLeading u := by
  let u := T.betaVert b
  have hu_anc : T.isTree.IsAncestor T.root b u :=
    (T.mem_descendants_iff).mp (T.betaVert_mem_descendants b)
  have hu_ne : u ≠ T.root := fun hur ↦ by
    rw [hur] at hu_anc
    exact hb (T.isTree.isAncestor_antisymm hu_anc (T.isTree.isAncestor_root T.root b))
  have hpb_ne : T.parent b ≠ u := fun heq ↦ by
    dsimp only [parent] at heq
    exact T.isTree.notMem_sector_of_isChild (T.isTree.isChild_treeParent hb) (heq ▸ hu_anc)
  have hpb_lt : (T.parent b).1 < u.1 := by
    have hu_val : u.1 = T.beta b := rfl
    have hne_val : (T.parent b).1 ≠ u.1 := fun h ↦ hpb_ne (Subtype.ext h)
    omega
  let L_u := (T.isTree.uniquePath T.root u).support
  have hL_eq : L_u = (T.isTree.uniquePath T.root (T.parent b)).support ++
      (T.isTree.uniquePath b u).support := by
    have hsupp :=
      congrArg SimpleGraph.Walk.support (T.isTree.uniquePath_append_of_mem_support hu_anc)
    rw [SimpleGraph.Walk.support_append, support_uniquePath_eq_append_parent T hb,
      List.append_assoc] at hsupp
    have htail : b :: (T.isTree.uniquePath b u).support.tail =
        (T.isTree.uniquePath b u).support := by
      have hne := SimpleGraph.Walk.support_ne_nil (T.isTree.uniquePath b u)
      have hhead := SimpleGraph.Walk.head_support (T.isTree.uniquePath b u)
      cases hs : (T.isTree.uniquePath b u).support with
      | nil => exact absurd hs hne
      | cons z zs =>
        have hz : z = b := by simpa [hs] using hhead
        subst hz; rfl
    simpa [htail] using hsupp.symm
  let p : LabVert n → Bool := fun j ↦ decide (u.1 ≤ j.1)
  have hA : ∀ x ∈ (T.isTree.uniquePath b u).support.reverse, p x = true := fun x hx ↦ by
    rw [List.mem_reverse] at hx
    have hbx : T.isTree.IsAncestor T.root b x := by
      have := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hu_anc
      have := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support hx
      have := T.isTree.connected.dist_triangle (u := T.root) (v := b) (w := x)
      have := T.isTree.connected.dist_triangle (u := T.root) (v := x) (w := u)
      exact T.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact decide_eq_true (T.beta_le_of_mem_descendants ((T.mem_descendants_iff).mpr hbx))
  have hB_ne : (T.isTree.uniquePath T.root (T.parent b)).support.reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (SimpleGraph.Walk.support_ne_nil _)
  have hB_head : p ((T.isTree.uniquePath T.root (T.parent b)).support.reverse.head hB_ne) =
      false := by
    rw [List.head_reverse, SimpleGraph.Walk.getLast_support, decide_eq_false_iff_not, not_le]
    exact hpb_lt
  have hgap : T.gap u = (T.isTree.uniquePath b u).support := by
    rw [gap]; change (L_u.reverse.takeWhile p).reverse = _
    rw [hL_eq, List.reverse_append, takeWhile_append_eq_left p _ _ hA hB_ne hB_head,
      List.reverse_reverse]
  have hhead_b : T.gapHead u = b := by rw [gapHead]; simp [hgap]
  refine ⟨hu_ne, hhead_b, ?_⟩; rw [isLeading, hhead_b]; rfl

/-- Leading-vertex vs improper-edge identity: in any Cayley tree `T` of size `n`,
`T.lead = n - T.impe`. -/
theorem lead_eq_sub_impe {n : ℕ} (T : CayleyTree n) : T.lead = n - T.impe := by
  classical
  let LeadingNR := {i : LabVert n // i ≠ T.root ∧ T.isLeading i}
  let ProperNonRoot := {b : LabVert n // b ≠ T.root ∧ (T.parent b).1 ≤ T.beta b}
  have heq : LeadingNR ≃ ProperNonRoot :=
    { toFun := fun ⟨i, hi_ne, hi_lead⟩ ↦
        let hs := gap_step_of_ne T hi_ne; let hlv : T.beta (T.gapHead i) = i.1 := hi_lead
        ⟨T.gapHead i, hs.1, by omega⟩
      invFun := fun ⟨b, hb_ne, hprop⟩ ↦
        let hg := gapHead_betaVert_of_proper T hb_ne hprop; ⟨T.betaVert b, hg.1, hg.2.2⟩
      left_inv := fun ⟨_, _, hi_lead⟩ ↦ Subtype.ext (Subtype.ext hi_lead)
      right_inv := fun ⟨b, hb_ne, hprop⟩ ↦
        Subtype.ext (gapHead_betaVert_of_proper T hb_ne hprop).2.1 }
  have hcard_eq := Fintype.card_congr heq
  have hlead_split : T.lead = 1 + Fintype.card LeadingNR := by
    rw [lead]
    have hsplit : (Finset.univ.filter fun i : LabVert n ↦ T.isLeading i) =
        insert T.root (Finset.univ.filter fun i : LabVert n ↦ i ≠ T.root ∧ T.isLeading i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hi ↦ (eq_or_ne i T.root).elim Or.inl fun hne ↦ Or.inr ⟨hne, hi⟩,
        fun h ↦ h.elim (· ▸ T.isLeading_root) fun h2 ↦ h2.2⟩
    rw [hsplit, Finset.card_insert_of_notMem (by simp), Nat.add_comm, Fintype.card_subtype]
  have himpe_split : T.impe + Fintype.card ProperNonRoot = n - 1 := by
    rw [impe, Fintype.card_subtype]
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase T.root)
      (p := fun b : LabVert n ↦ T.beta b < (T.parent b).1)
    have h1 : (Finset.univ.erase T.root).filter (fun b : LabVert n ↦ T.beta b < (T.parent b).1) =
        Finset.univ.filter fun b : LabVert n ↦ b ≠ T.root ∧ T.beta b < (T.parent b).1 := by
      ext b; simp [and_comm]
    have h2 : (Finset.univ.erase T.root).filter
        (fun b : LabVert n ↦ ¬ (T.beta b < (T.parent b).1)) =
        Finset.univ.filter fun b : LabVert n ↦ b ≠ T.root ∧ (T.parent b).1 ≤ T.beta b := by
      ext b; simp [not_lt, and_comm]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_labVert] at hpart
    exact hpart
  have := T.one_le; have := T.impe_le_pred; omega

end CayleyTree

end CayleyTrees

end Papers.arxiv_1905_02083

end
