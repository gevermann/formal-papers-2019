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

import Mathlib.Data.List.Perm.Basic

/-!
# Core Tree Insertion and Extraction Operations for the Planar Tree Expansion

Ordered-tree surgery operations and single-step statistic specifications for the Guo–Zeng planar
tree expansion (Theorem 2.5) in Lucas Randazzo, *"Arboretum for a generalization of Ramanujan
polynomials"* (`arXiv:1905.02083v1`).

## Main declarations

- `impeListSet`, `impeChildrenSet`: improper-child label sets in a sibling list and ordered tree.
- `appendRightAt`, `mapChildAt`, `insertLeftOf`, `subdivideAt`, `splitImpeAt`: insertion
  operations with rewrite lemmas `mapChildAt_node_hit`, `splitImpeAt_node_hit` and specs
  `appendRightAt_spec`, `insertLeftOf_spec`, `subdivideAt_spec`, and `splitImpeAt_spec`.
- `ExtractTag`, `ValidTag`, `applyTag`, `extractMax`: tagged insertion choices and extraction.

## Source correspondence

- `greg.tex` (Section 2, Theorem 2.5).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_1905_02083

/-! ### 1. `minDesc` Algebra, List-Count Congruences, and Improper Child Sets -/

private theorem map_eq_self_of_forall {α : Type*} {l : List α} {f : α → α}
    (hf : ∀ x ∈ l, f x = x) : l.map f = l := by simpa using List.map_congr_left (g := id) hf
private theorem map_append_singleton_of_disj {α : Type*} (f : α → α) (pre : List α) (c : α)
    (suf : List α) (h : ∀ d ∈ pre ++ suf, f d = d) :
    (pre ++ c :: suf).map f = pre ++ f c :: suf := by
  simp only [List.map_append, List.map_cons,
    map_eq_self_of_forall fun d hd ↦ h d (List.mem_append_left _ hd),
    map_eq_self_of_forall fun d hd ↦ h d (List.mem_append_right _ hd)]
private theorem minDescAux_append (a : ℕ) (l₁ l₂ : List (OrderedTree ℕ)) :
    minDescAux a (l₁ ++ l₂) = minDescAux (minDescAux a l₁) l₂ := by
  induction l₁ generalizing a with | nil => rfl | cons _ _ ih => simp [minDescAux_cons, ih]
private theorem minDescAux_min (a b : ℕ) (cs : List (OrderedTree ℕ)) :
    minDescAux (min a b) cs = min a (minDescAux b cs) := by
  induction cs generalizing a b with
  | nil => rfl | cons _ _ ih => rw [minDescAux_cons, minDescAux_cons, Nat.min_assoc, ih]
private theorem minDescAux_le_acc' (acc : ℕ) (cs : List (OrderedTree ℕ)) :
    minDescAux acc cs ≤ acc := by simpa [minDesc_node] using minDesc_le_label (.node acc cs)
private theorem minDesc_node_singleton (c : OrderedTree ℕ) {x : ℕ} (h : minDesc c ≤ x) :
    minDesc (.node x [c]) = minDesc c := by simp [minDesc_node, minDescAux_cons, minDescAux_nil, h]
private theorem minDesc_split_swap {l x : ℕ} (hlx : l ≤ x) (pre : List (OrderedTree ℕ))
    (c : OrderedTree ℕ) (suf : List (OrderedTree ℕ)) (swap : Bool) :
    minDesc (.node x (pre ++ if swap then [.node l suf, c] else [c, .node l suf])) =
      minDesc (.node l (pre ++ c :: suf)) := by
  have h1 : min l (minDescAux x pre) = minDescAux l pre := by
    rw [← minDescAux_min, Nat.min_eq_left hlx]
  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, minDesc_node, minDescAux_append,
    minDescAux_cons, minDescAux_nil]
  · rw [← minDescAux_min, Nat.min_right_comm (minDescAux x pre) (minDesc c) l,
      Nat.min_comm (minDescAux x pre) l, h1]
  · rw [Nat.min_right_comm (minDescAux x pre) (minDescAux l suf) (minDesc c), ← minDescAux_min,
      Nat.min_right_comm (minDescAux x pre) (minDesc c) l, Nat.min_comm (minDescAux x pre) l, h1]
private theorem minDescAux_congr_map {a : ℕ} {cs₁ cs₂ : List (OrderedTree ℕ)}
    (h : cs₁.map minDesc = cs₂.map minDesc) : minDescAux a cs₁ = minDescAux a cs₂ := by
  induction cs₁ generalizing a cs₂ with
  | nil => cases cs₂ with | nil => rfl | cons => simp at h
  | cons _ _ ih => cases cs₂ with | nil => simp at h | cons _ _ =>
      simp only [List.map_cons, List.cons.injEq] at h; simp [minDescAux_cons, h.1, ih h.2]
private theorem forall_minDesc_le_iff_of_map_eq {cs₁ cs₂ : List (OrderedTree ℕ)}
    (h : cs₁.map minDesc = cs₂.map minDesc) (m : ℕ) :
    (∀ d ∈ cs₁, m ≤ minDesc d) ↔ (∀ d ∈ cs₂, m ≤ minDesc d) := by
  simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
    congrArg (fun l : List ℕ ↦ ∀ y ∈ l, m ≤ y) h |>.to_iff
private theorem exists_minDesc_lt_iff_of_map_eq {cs₁ cs₂ : List (OrderedTree ℕ)}
    (h : cs₁.map minDesc = cs₂.map minDesc) (m : ℕ) :
    (∃ d ∈ cs₁, minDesc d < m) ↔ (∃ d ∈ cs₂, minDesc d < m) := by
  simpa only [List.mem_map, exists_exists_and_eq_and] using
    congrArg (fun l : List ℕ ↦ ∃ y ∈ l, y < m) h |>.to_iff
private theorem listRec_congr_map {rec : List (OrderedTree ℕ) → ℕ}
    {P : OrderedTree ℕ → List (OrderedTree ℕ) → Prop} [∀ d cs, Decidable (P d cs)]
    (hc : ∀ d cs, rec (d :: cs) = (if P d cs then 1 else 0) + rec cs)
    (hP : ∀ c₁ c₂ cs₁ cs₂, minDesc c₁ = minDesc c₂ → cs₁.map minDesc = cs₂.map minDesc →
      (P c₁ cs₁ ↔ P c₂ cs₂))
    {cs₁ cs₂ : List (OrderedTree ℕ)} (h : cs₁.map minDesc = cs₂.map minDesc) :
    rec cs₁ = rec cs₂ := by
  induction cs₁ generalizing cs₂ with
  | nil => cases cs₂ with | nil => rfl | cons => simp at h
  | cons c₁ cs₁ ih => cases cs₂ with | nil => simp at h | cons c₂ cs₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [hc, hP c₁ c₂ cs₁ cs₂ h.1 h.2, ih h.2]
private theorem youngListCount_congr_map {cs₁ cs₂ : List (OrderedTree ℕ)}
    (h : cs₁.map minDesc = cs₂.map minDesc) : youngListCount cs₁ = youngListCount cs₂ :=
  listRec_congr_map youngListCount_cons
    (fun _ _ _ _ h1 h2 ↦ by simp only [h1, forall_minDesc_le_iff_of_map_eq h2]) h
private theorem elderListCount_congr_map {cs₁ cs₂ : List (OrderedTree ℕ)}
    (h : cs₁.map minDesc = cs₂.map minDesc) : elderListCount cs₁ = elderListCount cs₂ :=
  listRec_congr_map elderListCount_cons
    (fun _ _ _ _ h1 h2 ↦ by simp only [h1, exists_minDesc_lt_iff_of_map_eq h2]) h
private theorem impeListCount_congr_map (l : ℕ) {cs₁ cs₂ : List (OrderedTree ℕ)}
    (h : cs₁.map minDesc = cs₂.map minDesc) : impeListCount l cs₁ = impeListCount l cs₂ :=
  listRec_congr_map (impeListCount_cons l)
    (fun _ _ _ _ h1 h2 ↦ by simp only [h1, forall_minDesc_le_iff_of_map_eq h2]) h
private theorem listRec2_append_congr (P₁ P₂ : OrderedTree ℕ → List (OrderedTree ℕ) → Prop)
    [∀ d cs, Decidable (P₁ d cs)] [∀ d cs, Decidable (P₂ d cs)]
    (rec₁ rec₂ : List (OrderedTree ℕ) → ℕ)
    (hc₁ : ∀ d cs, rec₁ (d :: cs) = (if P₁ d cs then 1 else 0) + rec₁ cs)
    (hc₂ : ∀ d cs, rec₂ (d :: cs) = (if P₂ d cs then 1 else 0) + rec₂ cs)
    (pre tail₁ tail₂ : List (OrderedTree ℕ))
    (h : ∀ d ∈ pre, ∀ suf, P₁ d (suf ++ tail₁) ↔ P₂ d (suf ++ tail₂)) :
    rec₁ (pre ++ tail₁) + rec₂ tail₂ = rec₂ (pre ++ tail₂) + rec₁ tail₁ := by
  induction pre with
  | nil => simp [Nat.add_comm]
  | cons d pre ih =>
    have := ih fun e he ↦ h e (List.mem_cons_of_mem d he)
    simp only [List.cons_append, hc₁, hc₂, h d List.mem_cons_self pre]; omega
private theorem youngListCount_append_leaf (cs : List (OrderedTree ℕ)) {x : ℕ}
    (hx : ∀ d ∈ cs, minDesc d ≤ x) :
    youngListCount (cs ++ [.node x []]) = youngListCount cs + 1 := by
  have h := listRec2_append_congr _ _ youngListCount youngListCount youngListCount_cons
    youngListCount_cons cs [] [.node x []] fun d hd _ ↦ by simp [or_imp, forall_and, hx d hd]
  simp at h; omega
private theorem elderListCount_append_leaf (cs : List (OrderedTree ℕ)) {x : ℕ}
    (hx : ∀ d ∈ cs, minDesc d ≤ x) : elderListCount (cs ++ [.node x []]) = elderListCount cs := by
  have h := listRec2_append_congr _ _ elderListCount elderListCount elderListCount_cons
    elderListCount_cons cs [] [.node x []] fun d hd _ ↦ by
    simp only [List.mem_append, List.mem_singleton, List.append_nil]
    exact ⟨fun ⟨e, he, hlt⟩ ↦ ⟨e, Or.inl he, hlt⟩, fun ⟨e, he, hlt⟩ ↦ he.elim (⟨e, ·, hlt⟩)
      fun h ↦ absurd (h ▸ hlt) (by simp [not_lt.mpr (hx d hd)])⟩
  simp at h; exact h.symm
private theorem impeListCount_append_leaf (l : ℕ) (cs : List (OrderedTree ℕ)) {x : ℕ}
    (hlx : l ≤ x) (hx : ∀ d ∈ cs, minDesc d ≤ x) :
    impeListCount l (cs ++ [.node x []]) = impeListCount l cs := by
  have h := listRec2_append_congr _ _ (impeListCount l) (impeListCount l) (impeListCount_cons l)
    (impeListCount_cons l) cs [] [.node x []] fun d hd _ ↦ by simp [or_imp, forall_and, hx d hd]
  simp [show impeListCount l [.node x []] = 0 by simp [not_lt.mpr hlx]] at h; exact h.symm
private theorem youngListCount_insertLeft (pre : List (OrderedTree ℕ)) (c : OrderedTree ℕ)
    (suf : List (OrderedTree ℕ)) {x : ℕ} (hpre : ∀ d ∈ pre, minDesc d ≤ x) (hcx : minDesc c < x) :
    youngListCount (pre ++ .node x [] :: c :: suf) = youngListCount (pre ++ c :: suf) := by
  have h := listRec2_append_congr _ _ youngListCount youngListCount youngListCount_cons
    youngListCount_cons pre (c :: suf) (.node x [] :: c :: suf) fun d hd _ ↦ by
    simp [or_imp, forall_and, hpre d hd]
  rw [youngListCount_cons, ite_eq_right (by push Not; exact ⟨c, List.mem_cons_self, hcx⟩),
    zero_add] at h; omega
private theorem elderListCount_insertLeft (pre : List (OrderedTree ℕ)) (c : OrderedTree ℕ)
    (suf : List (OrderedTree ℕ)) {x : ℕ} (hpre : ∀ d ∈ pre, minDesc d ≤ x) (hcx : minDesc c < x) :
    elderListCount (pre ++ .node x [] :: c :: suf) = elderListCount (pre ++ c :: suf) + 1 := by
  have h := listRec2_append_congr _ _ elderListCount elderListCount elderListCount_cons
    elderListCount_cons pre (c :: suf) (.node x [] :: c :: suf) fun d hd _ ↦ by
    simp only [List.mem_append, List.mem_cons]
    exact ⟨fun ⟨e, he, hlt⟩ ↦ ⟨e, he.elim Or.inl (Or.inr ∘ Or.inr), hlt⟩,
      fun ⟨e, he, hlt⟩ ↦ he.elim (⟨e, Or.inl ·, hlt⟩) fun h ↦ h.elim
        (fun h' ↦ absurd (h' ▸ hlt) (by simp [not_lt.mpr (hpre d hd)])) (⟨e, Or.inr ·, hlt⟩)⟩
  rw [elderListCount_cons, ite_eq_left ⟨c, List.mem_cons_self, hcx⟩] at h; omega
private theorem impeListCount_insertLeft (l : ℕ) (pre : List (OrderedTree ℕ)) (c : OrderedTree ℕ)
    (suf : List (OrderedTree ℕ)) {x : ℕ} (hpre : ∀ d ∈ pre, minDesc d ≤ x) (hcx : minDesc c < x) :
    impeListCount l (pre ++ .node x [] :: c :: suf) = impeListCount l (pre ++ c :: suf) := by
  have h := listRec2_append_congr _ _ (impeListCount l) (impeListCount l) (impeListCount_cons l)
    (impeListCount_cons l) pre (c :: suf) (.node x [] :: c :: suf) fun d hd _ ↦ by
    simp [or_imp, forall_and, hpre d hd]
  rw [impeListCount_cons, ite_eq_right
    (by rintro ⟨h1, _⟩; have := h1 c List.mem_cons_self; simp at this; omega), zero_add] at h; omega
private theorem minDesc_le_node_of_lt {l : ℕ} {c : OrderedTree ℕ} {suf : List (OrderedTree ℕ)}
    (hcl : minDesc c < l) (hsuf : ∀ d ∈ suf, minDesc c ≤ minDesc d) :
    minDesc c ≤ minDesc (.node l suf) := by
  rcases OrderedTree.mem_preOrderLabels_node_iff.mp (minDesc_mem_preOrderLabels (.node l suf)) with
    h | ⟨d, hd, hmd⟩
  · rw [h]; exact le_of_lt hcl
  · exact le_trans (hsuf d hd) (minDesc_le_of_mem_preOrderLabels hmd)
private theorem elderListCount_split_swap {l : ℕ} (pre : List (OrderedTree ℕ)) (c : OrderedTree ℕ)
    (suf : List (OrderedTree ℕ)) (hsuf : ∀ d ∈ suf, minDesc c ≤ minDesc d)
    (hcn : minDesc c < minDesc (.node l suf)) (swap : Bool) :
    elderListCount (pre ++ if swap then [.node l suf, c] else [c, .node l suf]) +
        elderListCount suf = elderListCount (pre ++ c :: suf) + (if swap then 1 else 0) := by
  have hcn' : minDesc c < minDescAux l suf := by rwa [← minDesc_node]
  have ht : ∀ e, e ∈ (if swap then [.node l suf, c] else [c, .node l suf]) ↔
      e = c ∨ e = .node l suf := fun e ↦ by cases swap <;> simp [or_comm]
  have h := listRec2_append_congr _ _ elderListCount elderListCount elderListCount_cons
    elderListCount_cons pre (c :: suf) (if swap then [.node l suf, c] else [c, .node l suf])
    fun d _ _ ↦ by
    simp only [List.mem_append, ht, List.mem_cons]
    exact ⟨fun ⟨e, he, hlt⟩ ↦ he.elim (⟨e, Or.inl ·, hlt⟩) fun hcs ↦
        ⟨c, Or.inr (Or.inl rfl), hcs.elim (· ▸ hlt) fun hes ↦ lt_of_le_of_lt (hsuf e hes) hlt⟩,
      fun ⟨e, he, hlt⟩ ↦ he.elim (⟨e, Or.inl ·, hlt⟩) fun hcs ↦
        ⟨c, Or.inr (Or.inl rfl), hcs.elim (· ▸ hlt) fun hec ↦ lt_trans hcn (hec ▸ hlt)⟩⟩
  rw [show elderListCount (c :: suf) = elderListCount suf by
    rw [elderListCount_cons, ite_eq_right (by rintro ⟨e, he, _⟩; have := hsuf e he; omega),
      zero_add]] at h
  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, elderListCount_cons,
    elderListCount_nil] at h ⊢
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp)] at h; omega
  · rw [ite_eq_left ⟨c, List.mem_singleton.mpr rfl, hcn'⟩, ite_eq_right (by simp)] at h; omega
private theorem impeListCount_split_swap {l x : ℕ} (hlx : l < x) (pre : List (OrderedTree ℕ))
    (c : OrderedTree ℕ) (suf : List (OrderedTree ℕ)) (hcl : minDesc c < l)
    (hsuf : ∀ d ∈ suf, minDesc c ≤ minDesc d) (hcn : minDesc c < minDesc (.node l suf))
    (swap : Bool) : impeListCount x (pre ++ if swap then [.node l suf, c] else [c, .node l suf]) +
      impeListCount l suf = impeListCount l (pre ++ c :: suf) + (if swap then 0 else 1) := by
  have hnlx : minDesc (.node l suf) < x := lt_of_le_of_lt (minDesc_le_label _) hlx
  have hcn' : minDesc c < minDescAux l suf := by rwa [← minDesc_node]
  have ht : ∀ e, e ∈ (if swap then [.node l suf, c] else [c, .node l suf]) ↔
      e = c ∨ e = .node l suf := fun e ↦ by cases swap <;> simp [or_comm]
  have h := listRec2_append_congr _ _ (impeListCount l) (impeListCount x) (impeListCount_cons l)
    (impeListCount_cons x) pre (c :: suf) (if swap then [.node l suf, c] else [c, .node l suf])
    fun d _ _ ↦ by
    simp only [List.mem_append, ht, List.mem_cons]
    refine ⟨fun ⟨h1, _⟩ ↦ have hdc := h1 c (Or.inr (Or.inl rfl))
        ⟨fun e he ↦ he.elim (h1 e ∘ Or.inl) (·.elim (· ▸ hdc)
          fun h ↦ h ▸ le_trans hdc (le_of_lt hcn)), lt_of_le_of_lt hdc (lt_trans hcl hlx)⟩,
      fun ⟨h2, _⟩ ↦ have hdc := h2 c (Or.inr (Or.inl rfl))
        ⟨fun e he ↦ he.elim (h2 e ∘ Or.inl) (·.elim (· ▸ hdc)
          fun hes ↦ le_trans hdc (hsuf e hes)), lt_of_le_of_lt hdc hcl⟩⟩
  rw [show impeListCount l (c :: suf) = 1 + impeListCount l suf by
    rw [impeListCount_cons, ite_eq_left ⟨hsuf, hcl⟩]] at h
  cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, impeListCount_cons, impeListCount_nil,
    List.not_mem_nil, false_implies, forall_const, true_and] at h ⊢
  · rw [ite_eq_left ⟨by simp [le_of_lt hcn'], lt_trans hcl hlx⟩,
      ite_eq_left (by simpa using hnlx)] at h; omega
  · rw [ite_eq_right (by rintro ⟨hle, _⟩; simp at hle; omega),
      ite_eq_left (by simp [lt_trans hcl hlx])] at h; omega

/-- Labels of improper children of a node with label `l` across a sibling list `cs`. -/
def impeListSet (l : ℕ) : List (OrderedTree ℕ) → Finset ℕ
  | [] => ∅
  | c :: cs => (if (∀ d ∈ cs, minDesc c ≤ minDesc d) ∧ minDesc c < l then {c.label} else ∅) ∪
      impeListSet l cs

mutual
  /-- Labels of all improper children occurring anywhere inside an ordered tree. -/
  def impeChildrenSet : OrderedTree ℕ → Finset ℕ
    | .node l cs => impeListSet l cs ∪ impeChildrenSetList cs
  private def impeChildrenSetList : List (OrderedTree ℕ) → Finset ℕ
    | [] => ∅ | c :: cs => impeChildrenSet c ∪ impeChildrenSetList cs
end

@[simp] theorem impeListSet_nil (l : ℕ) : impeListSet l [] = ∅ := by rfl
@[simp] theorem impeListSet_cons (l : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    impeListSet l (c :: cs) = (if (∀ d ∈ cs, minDesc c ≤ minDesc d) ∧ minDesc c < l then
      {c.label} else ∅) ∪ impeListSet l cs := by rfl
private theorem impeChildrenSetList_eq_foldr (cs : List (OrderedTree ℕ)) :
    impeChildrenSetList cs = cs.foldr (fun c s ↦ impeChildrenSet c ∪ s) ∅ := by
  induction cs with | nil => rfl | cons c cs ih => simp [impeChildrenSetList, ih]
@[simp] theorem impeChildrenSet_node (l : ℕ) (cs : List (OrderedTree ℕ)) :
    impeChildrenSet (.node l cs) =
      impeListSet l cs ∪ cs.foldr (fun c s ↦ impeChildrenSet c ∪ s) ∅ := by
  rw [impeChildrenSet, impeChildrenSetList_eq_foldr]
/-- Membership in the union of `impeChildrenSet` folded over a sibling list `cs`. -/
theorem mem_foldr_impeChildrenSet_iff {v : ℕ} {cs : List (OrderedTree ℕ)} :
    v ∈ cs.foldr (fun c s ↦ impeChildrenSet c ∪ s) ∅ ↔ ∃ c ∈ cs, v ∈ impeChildrenSet c := by
  induction cs with | nil => simp | cons _ _ ih => simp [ih]
/-- Characterization of membership in `impeListSet l cs` via sibling decomposition. -/
theorem mem_impeListSet_iff {l v : ℕ} {cs : List (OrderedTree ℕ)} :
    v ∈ impeListSet l cs ↔ ∃ pre suf c, cs = pre ++ c :: suf ∧ c.label = v ∧
      (∀ d ∈ suf, minDesc c ≤ minDesc d) ∧ minDesc c < l := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [impeListSet_cons, Finset.mem_union]; refine ⟨?_, ?_⟩
    · rintro (h1 | h2)
      · split_ifs at h1 with hc
        · exact ⟨[], cs, c, rfl, (Finset.mem_singleton.mp h1).symm, hc.1, hc.2⟩
        · simp at h1
      · obtain ⟨pre, suf, d, hcs, hdl, hsuf, hlt⟩ := ih.mp h2
        exact ⟨c :: pre, suf, d, hcs ▸ rfl, hdl, hsuf, hlt⟩
    · rintro ⟨pre, suf, d, hcs, hdl, hsuf, hlt⟩; cases pre with
      | nil => simp only [List.nil_append, List.cons.injEq] at hcs; rcases hcs with ⟨rfl, rfl⟩
               exact Or.inl (by rw [ite_eq_left ⟨hsuf, hlt⟩, Finset.mem_singleton]; exact hdl.symm)
      | cons _ xs => simp only [List.cons_append, List.cons.injEq] at hcs
                     rcases hcs with ⟨rfl, rfl⟩
                     exact Or.inr (ih.mpr ⟨xs, suf, d, rfl, hdl, hsuf, hlt⟩)
/-- Every label in `impeListSet l cs` is the root label of some child in `cs`. -/
theorem mem_impeListSet_preOrderLabels {l v : ℕ} {cs : List (OrderedTree ℕ)}
    (hv : v ∈ impeListSet l cs) : ∃ c ∈ cs, c.label = v := by
  obtain ⟨_, _, c, rfl, rfl, _, _⟩ := mem_impeListSet_iff.mp hv; exact ⟨c, by simp, rfl⟩
/-- Every label in `impeChildrenSet t` belongs to `t.preOrderLabels`. -/
theorem mem_preOrderLabels_of_mem_impeChildrenSet {t : OrderedTree ℕ} {v : ℕ}
    (hv : v ∈ impeChildrenSet t) : v ∈ t.preOrderLabels := by
  induction t with | node l cs ih =>
    rcases Finset.mem_union.mp (impeChildrenSet_node l cs ▸ hv) with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := mem_impeListSet_preOrderLabels h1
      exact OrderedTree.label_mem_preOrderLabels_of_mem_children hc
    · obtain ⟨c, hc, hvc⟩ := mem_foldr_impeChildrenSet_iff.mp h2
      exact OrderedTree.mem_preOrderLabels_of_mem_children hc (ih c hc hvc)
/-- In a tree with distinct labels, the root label never belongs to `impeChildrenSet t`. -/
theorem label_notMem_impeChildrenSet {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    t.label ∉ impeChildrenSet t := by
  cases t with | node l cs =>
    obtain ⟨hl_not, _, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.label_node, impeChildrenSet_node, Finset.mem_union, not_or]
    exact ⟨fun h1 ↦ let ⟨c, hc, hcl⟩ := mem_impeListSet_preOrderLabels h1
        hl_not c hc (hcl ▸ c.label_mem_preOrderLabels),
      fun h2 ↦ let ⟨c, hc, hvc⟩ := mem_foldr_impeChildrenSet_iff.mp h2
        hl_not c hc (mem_preOrderLabels_of_mem_impeChildrenSet hvc)⟩
/-- Unique child-list decomposition around a label occurring in a pairwise disjoint child list. -/
theorem exists_split_of_mem_children_preOrder {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
    {v : ℕ} (hv : ∃ c ∈ cs, v ∈ c.preOrderLabels) :
    ∃ pre c suf, cs = pre ++ c :: suf ∧ v ∈ c.preOrderLabels ∧
      ∀ d ∈ pre ++ suf, v ∉ d.preOrderLabels := by
  obtain ⟨c, hc, hvc⟩ := hv; obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hc
  refine ⟨pre, c, suf, rfl, hvc, fun d hd hvd ↦ ?_⟩; rw [List.pairwise_append] at hpw
  rcases List.mem_append.mp hd with hdp | hds
  · exact hpw.2.2 d hdp c List.mem_cons_self hvd hvc
  · exact (List.pairwise_cons.mp hpw.2.1).1 d hds hvc hvd
/-- Replacing child `c` by `c'` with `c'.preOrderLabels.Perm (x :: c.preOrderLabels)` permutes the
parent node's `preOrderLabels` by prepending `x`. -/
theorem perm_node_replace_child {l x : ℕ} {pre suf : List (OrderedTree ℕ)}
    {c c' : OrderedTree ℕ} (hc : c'.preOrderLabels.Perm (x :: c.preOrderLabels)) :
    (OrderedTree.node l (pre ++ c' :: suf)).preOrderLabels.Perm
      (x :: (OrderedTree.node l (pre ++ c :: suf)).preOrderLabels) := by
  simp only [OrderedTree.preOrderLabels_node, List.map_append, List.map_cons,
    List.flatten_append, List.flatten_cons]
  exact ((((hc.append_right _).append_left _).trans List.perm_middle).cons l).trans
    (List.Perm.swap x l _)

/-! ### 2. Tree Edit Operations and Single-Step Specifications -/

mutual
  /-- Append a new rightmost leaf `.node x []` to the child list of the node with label `p`. -/
  def appendRightAt : OrderedTree ℕ → ℕ → ℕ → OrderedTree ℕ
    | .node l cs, p, x =>
      if l = p then .node l (cs ++ [.node x []]) else .node l (appendRightAtList cs p x)
  private def appendRightAtList : List (OrderedTree ℕ) → ℕ → ℕ → List (OrderedTree ℕ)
    | [], _, _ => [] | c :: cs, p, x => appendRightAt c p x :: appendRightAtList cs p x
end

private theorem appendRightAtList_eq_map (cs : List (OrderedTree ℕ)) (p x : ℕ) :
    appendRightAtList cs p x = cs.map fun c ↦ appendRightAt c p x := by
  induction cs with | nil => rfl | cons c cs ih => simp [appendRightAtList, ih]
@[simp] theorem label_appendRightAt (t : OrderedTree ℕ) (p x : ℕ) :
    (appendRightAt t p x).label = t.label := by
  cases t with | node => rw [appendRightAt]; split_ifs <;> rfl
@[simp] theorem appendRightAt_node_self (r : ℕ) (cs : List (OrderedTree ℕ)) (x : ℕ) :
    appendRightAt (.node r cs) r x = .node r (cs ++ [.node x []]) := by simp [appendRightAt]
private theorem appendRightAt_eq_self_of_notMem {t : OrderedTree ℕ} {p x : ℕ}
    (hp : p ∉ t.preOrderLabels) : appendRightAt t p x = t := by
  induction t with | node l cs ih =>
    rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hp
    rw [appendRightAt, ite_eq_right (Ne.symm hp.1), appendRightAtList_eq_map]; congr 1
    exact map_eq_self_of_forall fun c hc ↦ ih c hc fun hpc ↦ hp.2 ⟨c, hc, hpc⟩
/-- Recursing `appendRightAt` into the unique child `c` whose subtree contains `p`. -/
theorem appendRightAt_node_replace {r p x : ℕ} (hrp : r ≠ p)
    (pre : List (OrderedTree ℕ)) (c : OrderedTree ℕ) (suf : List (OrderedTree ℕ))
    (hdisj : ∀ d ∈ pre ++ suf, p ∉ d.preOrderLabels) :
    appendRightAt (.node r (pre ++ c :: suf)) p x =
      .node r (pre ++ appendRightAt c p x :: suf) := by
  rw [appendRightAt, ite_eq_right hrp, appendRightAtList_eq_map,
    map_append_singleton_of_disj (fun d ↦ appendRightAt d p x) pre c suf
      fun d hd ↦ appendRightAt_eq_self_of_notMem (hdisj d hd)]
private theorem minDesc_appendRightAt {t : OrderedTree ℕ} {x : ℕ}
    (hlt : ∀ y ∈ t.preOrderLabels, y ≤ x) (p : ℕ) : minDesc (appendRightAt t p x) = minDesc t := by
  induction t with | node l cs ih =>
    rw [appendRightAt]; split_ifs
    · simp only [minDesc_node, minDescAux_append, minDescAux_cons, minDescAux_nil]
      exact min_eq_left ((minDescAux_le_acc' l cs).trans (hlt l (by simp)))
    · rw [appendRightAtList_eq_map, minDesc_node, minDesc_node]
      refine minDescAux_congr_map ?_; rw [List.map_map]
      exact List.map_congr_left fun c hc ↦ ih c hc fun y hy ↦
        hlt y (OrderedTree.mem_preOrderLabels_of_mem_children hc hy)
private theorem minDesc_replace_child {l : ℕ} (pre suf : List (OrderedTree ℕ))
    {c c' : OrderedTree ℕ} (hm : minDesc c' = minDesc c) :
    minDesc (.node l (pre ++ c' :: suf)) = minDesc (.node l (pre ++ c :: suf)) := by
  simp only [minDesc_node]; exact minDescAux_congr_map (by simp [hm])
private theorem youngRoot_replace_child {l : ℕ} (pre suf : List (OrderedTree ℕ))
    {c c' : OrderedTree ℕ} (hm : minDesc c' = minDesc c) :
    youngRoot (.node l (pre ++ c' :: suf)) = youngRoot (.node l (pre ++ c :: suf)) := by
  simp only [youngRoot_node]; exact youngListCount_congr_map (by simp [hm])
private theorem eld_replace_child {l : ℕ} (pre suf : List (OrderedTree ℕ)) {c c' : OrderedTree ℕ}
    (hm : minDesc c' = minDesc c) : eld (.node l (pre ++ c' :: suf)) + eld c =
      eld (.node l (pre ++ c :: suf)) + eld c' := by
  simp only [eld_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    elderListCount_congr_map (show (pre ++ c' :: suf).map minDesc =
      (pre ++ c :: suf).map minDesc by simp [hm])]; omega
private theorem impe_replace_child {l : ℕ} (pre suf : List (OrderedTree ℕ)) {c c' : OrderedTree ℕ}
    (hm : minDesc c' = minDesc c) : impe (.node l (pre ++ c' :: suf)) + impe c =
      impe (.node l (pre ++ c :: suf)) + impe c' := by
  simp only [impe_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    impeListCount_congr_map l (show (pre ++ c' :: suf).map minDesc =
      (pre ++ c :: suf).map minDesc by simp [hm])]; omega
/-- Label-set permutation and `youngRoot` / `eld` / `impe` evolution for `appendRightAt`. -/
theorem appendRightAt_spec {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    {p x : ℕ} (hp : p ∈ t.preOrderLabels) (hlt : ∀ y ∈ t.preOrderLabels, y ≤ x) :
    (appendRightAt t p x).preOrderLabels.Perm (x :: t.preOrderLabels) ∧
    youngRoot (appendRightAt t p x) = (if p = t.label then youngRoot t + 1 else youngRoot t) ∧
    eld (appendRightAt t p x) = eld t ∧ impe (appendRightAt t p x) = impe t := by
  induction t with | node l cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.label_node]; by_cases hlp : l = p
    · subst hlp; rw [appendRightAt_node_self]
      have hle : ∀ d ∈ cs, minDesc d ≤ x := fun d hd' ↦ hlt _
        (OrderedTree.mem_preOrderLabels_of_mem_children hd' (minDesc_mem_preOrderLabels d))
      simp only [↓reduceIte, OrderedTree.preOrderLabels_node, List.map_append, List.map_singleton,
        List.map_nil, List.flatten_append, List.flatten_singleton, List.flatten_nil, youngRoot_node,
        eld_node, List.sum_append, List.sum_singleton, impe_node]
      exact ⟨(List.Perm.cons l (List.perm_append_comm (l₂ := [x]))).trans (List.Perm.swap x l _),
        youngListCount_append_leaf cs hle, by simp [elderListCount_append_leaf cs hle],
        by simp [impeListCount_append_leaf l cs (hlt l (by simp)) hle]⟩
    · rw [ite_eq_right (Ne.symm hlp)]
      rcases OrderedTree.mem_preOrderLabels_node_iff.mp hp with rfl | hmem
      · exact absurd rfl hlp
      · obtain ⟨pre, c, suf, rfl, hpc, hdisj⟩ := exists_split_of_mem_children_preOrder hpw hmem
        have hlt_c : ∀ y ∈ c.preOrderLabels, y ≤ x :=
          fun y hy ↦ hlt y (OrderedTree.mem_preOrderLabels_of_mem_children (by simp) hy)
        have hmc := minDesc_appendRightAt hlt_c p
        obtain ⟨ihp, _, ihe, ihi⟩ := ih c (by simp) (hcs_d c (by simp)) hpc hlt_c
        rw [appendRightAt_node_replace hlp pre c suf hdisj]
        refine ⟨perm_node_replace_child ihp, youngRoot_replace_child pre suf hmc, ?_, ?_⟩
        · have := eld_replace_child (l := l) pre suf hmc; omega
        · have := impe_replace_child (l := l) pre suf hmc; omega
mutual
  /-- Replace the unique non-root child with label `v` by the list of trees `f c`. -/
  def mapChildAt (f : OrderedTree ℕ → List (OrderedTree ℕ)) : OrderedTree ℕ → ℕ → OrderedTree ℕ
    | .node l cs, v => .node l (mapChildAtList f cs v)
  private def mapChildAtList (f : OrderedTree ℕ → List (OrderedTree ℕ)) :
      List (OrderedTree ℕ) → ℕ → List (OrderedTree ℕ)
    | [], _ => []
    | c :: cs, v => if c.label = v then f c ++ cs else mapChildAt f c v :: mapChildAtList f cs v
end
@[simp] theorem label_mapChildAt (f : OrderedTree ℕ → List (OrderedTree ℕ)) (t) (v : ℕ) :
    (mapChildAt f t v).label = t.label := by cases t; rfl
private theorem mapChildAtList_eq_self {f : OrderedTree ℕ → List (OrderedTree ℕ)} {v : ℕ}
    {cs : List (OrderedTree ℕ)} (h : ∀ c ∈ cs, v ∉ c.preOrderLabels ∧ mapChildAt f c v = c) :
    mapChildAtList f cs v = cs := by
  induction cs with | nil => rfl | cons c cs ih =>
    have hvc := h c List.mem_cons_self
    rw [mapChildAtList, ite_eq_right (show c.label ≠ v from fun heq ↦ hvc.1
        (heq ▸ c.label_mem_preOrderLabels)), hvc.2, ih fun d hd ↦ h d (List.mem_cons_of_mem c hd)]
private theorem mapChildAt_eq_self_of_notMem {f : OrderedTree ℕ → List (OrderedTree ℕ)}
    {t : OrderedTree ℕ} {v : ℕ} (hv : v ∉ t.preOrderLabels) : mapChildAt f t v = t := by
  induction t with | node l cs ih =>
    rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hv; rw [mapChildAt]; congr 1
    exact mapChildAtList_eq_self fun c hc ↦
      ⟨fun hvc ↦ hv.2 ⟨c, hc, hvc⟩, ih c hc fun hvc ↦ hv.2 ⟨c, hc, hvc⟩⟩
private theorem mapChildAtList_skip_pre (f : OrderedTree ℕ → List (OrderedTree ℕ))
    {pre rest : List (OrderedTree ℕ)} {v : ℕ} (hpre : ∀ d ∈ pre, v ∉ d.preOrderLabels) :
    mapChildAtList f (pre ++ rest) v = pre ++ mapChildAtList f rest v := by
  induction pre with | nil => rfl | cons d pre ih =>
    have hvd := hpre d List.mem_cons_self
    rw [List.cons_append, mapChildAtList, ite_eq_right (show d.label ≠ v from fun h ↦ hvd
        (h ▸ d.label_mem_preOrderLabels)), mapChildAt_eq_self_of_notMem hvd,
      ih fun e he ↦ hpre e (List.mem_cons_of_mem d he), List.cons_append]
/-- Direct child replacement rule for `mapChildAt` when `c.label = v`. -/
theorem mapChildAt_node_hit (f : OrderedTree ℕ → List (OrderedTree ℕ)) (r : ℕ)
    {pre suf : List (OrderedTree ℕ)} {c : OrderedTree ℕ} {v : ℕ}
    (hpre : ∀ d ∈ pre, v ∉ d.preOrderLabels) (hc : c.label = v) :
    mapChildAt f (.node r (pre ++ c :: suf)) v = .node r (pre ++ f c ++ suf) := by
  rw [mapChildAt, mapChildAtList_skip_pre f hpre, mapChildAtList, ite_eq_left hc, List.append_assoc]
/-- Recursive child replacement rule for `mapChildAt` when `v` lies strictly inside child `c`. -/
theorem mapChildAt_node_replace (f : OrderedTree ℕ → List (OrderedTree ℕ)) (r : ℕ)
    {pre suf : List (OrderedTree ℕ)} {c : OrderedTree ℕ} {v : ℕ}
    (hdisj : ∀ d ∈ pre ++ suf, v ∉ d.preOrderLabels) (hc : c.label ≠ v) :
    mapChildAt f (.node r (pre ++ c :: suf)) v = .node r (pre ++ mapChildAt f c v :: suf) := by
  rw [mapChildAt, mapChildAtList_skip_pre f fun d hd ↦ hdisj d (List.mem_append_left _ hd),
    mapChildAtList, ite_eq_right hc, mapChildAtList_eq_self fun d hd ↦
      ⟨hdisj d (List.mem_append_right _ hd),
        mapChildAt_eq_self_of_notMem (hdisj d (List.mem_append_right _ hd))⟩]
private theorem mapChildAt_spec (f : OrderedTree ℕ → List (OrderedTree ℕ)) (x dEld dImpe : ℕ)
    (hperm_f : ∀ c, ((f c).map OrderedTree.preOrderLabels).flatten.Perm (x :: c.preOrderLabels))
    (hmin_f : ∀ l pre suf c, l ≤ x → (∀ y ∈ c.preOrderLabels, y < x) →
      minDescAux l (pre ++ f c ++ suf) = minDescAux l (pre ++ c :: suf))
    (hyoung_f : ∀ pre suf c, (∀ d ∈ pre, minDesc d ≤ x) → (∀ y ∈ c.preOrderLabels, y < x) →
      youngListCount (pre ++ f c ++ suf) = youngListCount (pre ++ c :: suf))
    (held_f : ∀ pre suf c, (∀ d ∈ pre, minDesc d ≤ x) → (∀ y ∈ c.preOrderLabels, y < x) →
      elderListCount (pre ++ f c ++ suf) + ((f c).map eld).sum =
        elderListCount (pre ++ c :: suf) + eld c + dEld)
    (himpe_f : ∀ l pre suf c, l < x → (∀ d ∈ pre, minDesc d ≤ x) →
      (∀ y ∈ c.preOrderLabels, y < x) → impeListCount l (pre ++ f c ++ suf) +
        ((f c).map impe).sum = impeListCount l (pre ++ c :: suf) + impe c + dImpe)
    {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) {v : ℕ} (hv : v ∈ t.preOrderLabels)
    (hne : v ≠ t.label) (hlt : ∀ y ∈ t.preOrderLabels, y < x) :
    (mapChildAt f t v).preOrderLabels.Perm (x :: t.preOrderLabels) ∧
    minDesc (mapChildAt f t v) = minDesc t ∧ youngRoot (mapChildAt f t v) = youngRoot t ∧
    eld (mapChildAt f t v) = eld t + dEld ∧ impe (mapChildAt f t v) = impe t + dImpe := by
  induction t with | node l cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.label_node] at hne
    rcases OrderedTree.mem_preOrderLabels_node_iff.mp hv with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨pre, c, suf, rfl, hvc, hdisj⟩ := exists_split_of_mem_children_preOrder hpw hmem
      have hpre_le : ∀ d ∈ pre, minDesc d ≤ x := fun d hd' ↦ le_of_lt (hlt _
        (OrderedTree.mem_preOrderLabels_of_mem_children (by simp [hd'])
          (minDesc_mem_preOrderLabels d)))
      have hc_lt : ∀ y ∈ c.preOrderLabels, y < x :=
        fun y hy ↦ hlt y (OrderedTree.mem_preOrderLabels_of_mem_children (by simp) hy)
      by_cases hcl : c.label = v
      · rw [mapChildAt_node_hit f l (fun d hd' ↦ hdisj d (List.mem_append_left _ hd')) hcl]
        refine ⟨?_,
          by simpa [minDesc_node] using hmin_f l pre suf c (le_of_lt (hlt l (by simp))) hc_lt,
          by simpa [youngRoot_node] using hyoung_f pre suf c hpre_le hc_lt, ?_, ?_⟩
        · simp only [OrderedTree.preOrderLabels_node, List.map_append, List.map_cons,
            List.flatten_append, List.flatten_cons]; rw [List.append_assoc]
          exact (((((hperm_f c).append_right _).append_left _).trans List.perm_middle).cons l).trans
            (List.Perm.swap x l _)
        · simp only [eld_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have := held_f pre suf c hpre_le hc_lt; omega
        · simp only [impe_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have := himpe_f l pre suf c (hlt l (by simp)) hpre_le hc_lt; omega
      · obtain ⟨hp, hm, _, he, hi⟩ := ih c (by simp) (hcs_d c (by simp)) hvc (Ne.symm hcl) hc_lt
        rw [mapChildAt_node_replace f l hdisj hcl]
        refine ⟨perm_node_replace_child hp, minDesc_replace_child pre suf hm,
          youngRoot_replace_child pre suf hm, ?_, ?_⟩
        · have := eld_replace_child (l := l) pre suf hm; omega
        · have := impe_replace_child (l := l) pre suf hm; omega
/-- Insert a new leaf `.node x []` immediately to the left of the non-root vertex `v`. -/
def insertLeftOf (t : OrderedTree ℕ) (v x : ℕ) : OrderedTree ℕ :=
  mapChildAt (fun c ↦ [.node x [], c]) t v
/-- Definitional characterization of `insertLeftOf` via `mapChildAt`. -/
theorem insertLeftOf_def (t : OrderedTree ℕ) (v x : ℕ) :
    insertLeftOf t v x = mapChildAt (fun c ↦ [.node x [], c]) t v := by rfl
@[simp] theorem label_insertLeftOf (t) (v x : ℕ) : (insertLeftOf t v x).label = t.label :=
  label_mapChildAt _ t v
/-- Subdivide the incoming parent edge of the non-root vertex `v` by inserting `.node x [c]`. -/
def subdivideAt (t : OrderedTree ℕ) (v x : ℕ) : OrderedTree ℕ :=
  mapChildAt (fun c ↦ [.node x [c]]) t v
/-- Definitional characterization of `subdivideAt` via `mapChildAt`. -/
theorem subdivideAt_def (t : OrderedTree ℕ) (v x : ℕ) :
    subdivideAt t v x = mapChildAt (fun c ↦ [.node x [c]]) t v := by rfl
@[simp] theorem label_subdivideAt (t) (v x : ℕ) : (subdivideAt t v x).label = t.label :=
  label_mapChildAt _ t v
/-- Label-set permutation and statistic evolution for `insertLeftOf` (`eld` increases by `1`). -/
theorem insertLeftOf_spec {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) {v x : ℕ}
    (hv : v ∈ t.preOrderLabels) (hne : v ≠ t.label) (hlt : ∀ y ∈ t.preOrderLabels, y < x) :
    (insertLeftOf t v x).preOrderLabels.Perm (x :: t.preOrderLabels) ∧
    minDesc (insertLeftOf t v x) = minDesc t ∧ youngRoot (insertLeftOf t v x) = youngRoot t ∧
    eld (insertLeftOf t v x) = eld t + 1 ∧ impe (insertLeftOf t v x) = impe t :=
  mapChildAt_spec (fun c ↦ [.node x [], c]) x 1 0
    (fun c ↦ by simp [OrderedTree.preOrderLabels_node])
    (fun l pre suf c hlx _ ↦ by
      simp only [List.append_assoc, List.cons_append, List.nil_append, minDescAux_append,
        minDescAux_cons]
      change minDescAux (min (min (minDescAux l pre) x) (minDesc c)) suf =
        minDescAux (min (minDescAux l pre) (minDesc c)) suf
      rw [min_eq_left ((minDescAux_le_acc' l pre).trans hlx)])
    (fun pre suf c hpre hc_lt ↦ by
      simpa [List.append_assoc] using
        youngListCount_insertLeft pre c suf hpre (hc_lt _ (minDesc_mem_preOrderLabels c)))
    (fun pre suf c hpre hc_lt ↦ by
      have hel := elderListCount_insertLeft pre c suf hpre (hc_lt _ (minDesc_mem_preOrderLabels c))
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, show eld (.node x []) = 0 by simp, zero_add, add_zero]; omega)
    (fun l pre suf c _ hpre hc_lt ↦ by
      have him := impeListCount_insertLeft l pre c suf hpre (hc_lt _ (minDesc_mem_preOrderLabels c))
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, show impe (.node x []) = 0 by simp, zero_add, add_zero]; omega)
    hd hv hne hlt
/-- Label-set permutation and statistic evolution for `subdivideAt` (`impe` increases by `1`). -/
theorem subdivideAt_spec {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) {v x : ℕ}
    (hv : v ∈ t.preOrderLabels) (hne : v ≠ t.label) (hlt : ∀ y ∈ t.preOrderLabels, y < x) :
    (subdivideAt t v x).preOrderLabels.Perm (x :: t.preOrderLabels) ∧
    minDesc (subdivideAt t v x) = minDesc t ∧ youngRoot (subdivideAt t v x) = youngRoot t ∧
    eld (subdivideAt t v x) = eld t ∧ impe (subdivideAt t v x) = impe t + 1 :=
  mapChildAt_spec (fun c ↦ [.node x [c]]) x 0 1
    (fun c ↦ by simp [OrderedTree.preOrderLabels_node])
    (fun l pre suf c _ hc_lt ↦ by
      simpa [minDesc_node, List.append_assoc] using minDesc_replace_child (l := l) pre suf
        (minDesc_node_singleton c (le_of_lt (hc_lt _ (minDesc_mem_preOrderLabels c)))))
    (fun pre suf c _ hc_lt ↦ by
      simpa [youngRoot_node, List.append_assoc] using youngRoot_replace_child (l := 0) pre suf
        (minDesc_node_singleton c (le_of_lt (hc_lt _ (minDesc_mem_preOrderLabels c)))))
    (fun pre suf c _ hc_lt ↦ by
      have hel0 : eld (.node x [c]) = eld c := by simp [eld_node, elderListCount_cons]
      have hel := eld_replace_child (l := 0) pre suf
        (minDesc_node_singleton c (le_of_lt (hc_lt _ (minDesc_mem_preOrderLabels c))))
      simp only [eld_node, List.append_assoc, List.cons_append, List.nil_append, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        hel0] at hel ⊢; omega)
    (fun l pre suf c _ _ hc_lt ↦ by
      have hcx : minDesc c < x := hc_lt _ (minDesc_mem_preOrderLabels c)
      have him0 : impe (.node x [c]) = impe c + 1 := by
        simp only [impe_node, impeListCount_cons, impeListCount_nil, List.not_mem_nil,
          false_implies, forall_const, true_and, hcx, ↓reduceIte, add_zero, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil]; omega
      have him := impe_replace_child (l := l) pre suf (minDesc_node_singleton c (le_of_lt hcx))
      simp only [impe_node, List.append_assoc, List.cons_append, List.nil_append, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        him0] at him ⊢; omega)
    hd hv hne hlt

private def splitAtLabel (v : ℕ) :
    List (OrderedTree ℕ) → Option (List (OrderedTree ℕ) × OrderedTree ℕ × List (OrderedTree ℕ))
  | [] => none
  | c :: cs => if c.label = v then some ([], c, cs)
               else (splitAtLabel v cs).map fun p ↦ (c :: p.1, p.2.1, p.2.2)
private theorem splitAtLabel_eq_some_iff {v : ℕ} :
    ∀ {cs pre : List (OrderedTree ℕ)} {c : OrderedTree ℕ} {suf : List (OrderedTree ℕ)},
      splitAtLabel v cs = some (pre, c, suf) ↔ cs = pre ++ c :: suf ∧ c.label = v ∧
        ∀ d ∈ pre, d.label ≠ v
  | [], _, _, _ => by simp [splitAtLabel]
  | x :: xs, pre, c, suf => by
    rw [splitAtLabel]; by_cases hx : x.label = v
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨rfl, rfl, rfl⟩ ↦ ⟨rfl, hx, fun _ h ↦ nomatch h⟩, fun ⟨hcs, _, hpre⟩ ↦ ?_⟩
      cases pre with
      | nil => simp only [List.nil_append, List.cons.injEq] at hcs; exact ⟨rfl, hcs.1, hcs.2⟩
      | cons y _ => simp only [List.cons_append, List.cons.injEq] at hcs
                    exact absurd (hcs.1 ▸ hx) (hpre y List.mem_cons_self)
    · simp only [hx, ↓reduceIte, Option.map_eq_some_iff]
      refine ⟨fun ⟨p, hs1, hpeq⟩ ↦ ?_, fun ⟨hcs, hcv, hpre⟩ ↦ ?_⟩
      · rcases Prod.mk.inj hpeq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        obtain ⟨rfl, hcv, hp1⟩ := (splitAtLabel_eq_some_iff (cs := xs)).mp hs1
        exact ⟨rfl, hcv, fun d hd ↦ (List.mem_cons.mp hd).elim (· ▸ hx) (hp1 d)⟩
      · cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at hcs; exact absurd (hcs.1 ▸ hcv) hx
        | cons _ ys =>
          simp only [List.cons_append, List.cons.injEq] at hcs; rcases hcs with ⟨rfl, rfl⟩
          exact ⟨(ys, c, suf), (splitAtLabel_eq_some_iff (cs := ys ++ c :: suf)).mpr
            ⟨rfl, hcv, fun d hd ↦ hpre d (List.mem_cons_of_mem x hd)⟩, rfl⟩
private theorem splitAtLabel_eq_none_iff {v : ℕ} :
    ∀ {cs : List (OrderedTree ℕ)}, splitAtLabel v cs = none ↔ ∀ c ∈ cs, c.label ≠ v
  | [] => by simp [splitAtLabel]
  | x :: xs => by
    rw [splitAtLabel]; by_cases hx : x.label = v <;> simp [hx, splitAtLabel_eq_none_iff]
mutual
  /-- Split the parent of improper child `v` by introducing `.node x` with `swap` child order. -/
  def splitImpeAt : OrderedTree ℕ → ℕ → ℕ → Bool → OrderedTree ℕ
    | .node l cs, v, x, swap => match splitAtLabel v cs with
      | some (pre, c, suf) =>
        if swap then .node x (pre ++ [.node l suf, c]) else .node x (pre ++ [c, .node l suf])
      | none => .node l (splitImpeAtList cs v x swap)
  private def splitImpeAtList : List (OrderedTree ℕ) → ℕ → ℕ → Bool → List (OrderedTree ℕ)
    | [], _, _, _ => []
    | c :: cs, v, x, swap => splitImpeAt c v x swap :: splitImpeAtList cs v x swap
end
private theorem splitImpeAtList_eq_map (cs : List (OrderedTree ℕ)) (v x : ℕ) (swap : Bool) :
    splitImpeAtList cs v x swap = cs.map fun c ↦ splitImpeAt c v x swap := by
  induction cs with | nil => rfl | cons c cs ih => simp [splitImpeAtList, ih]
private theorem splitImpeAt_eq_self_of_notMem {t : OrderedTree ℕ} {v x : ℕ} {swap : Bool}
    (hv : v ∉ t.preOrderLabels) : splitImpeAt t v x swap = t := by
  induction t with | node l cs ih =>
    rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hv
    have hnone : splitAtLabel v cs = none := splitAtLabel_eq_none_iff.mpr fun c hc hcl ↦
      hv.2 ⟨c, hc, hcl ▸ c.label_mem_preOrderLabels⟩
    simp only [splitImpeAt, hnone, splitImpeAtList_eq_map]; congr 1
    exact map_eq_self_of_forall fun c hc ↦ ih c hc fun hvc ↦ hv.2 ⟨c, hc, hvc⟩
/-- Direct splitting rule for `splitImpeAt` at the parent node of child `c` with `c.label = v`. -/
theorem splitImpeAt_node_hit {l v x : ℕ} {pre suf : List (OrderedTree ℕ)} {c : OrderedTree ℕ}
    (hpre : ∀ d ∈ pre, d.label ≠ v) (hc : c.label = v) (swap : Bool) :
    splitImpeAt (.node l (pre ++ c :: suf)) v x swap =
      .node x (pre ++ if swap then [.node l suf, c] else [c, .node l suf]) := by
  rw [splitImpeAt, splitAtLabel_eq_some_iff.mpr ⟨rfl, hc, hpre⟩]; cases swap <;> rfl
/-- Recursive splitting rule for `splitImpeAt` when `v` lies strictly inside child `c`. -/
theorem splitImpeAt_node_replace {r v x : ℕ} {pre suf : List (OrderedTree ℕ)} {c : OrderedTree ℕ}
    (hc : c.label ≠ v) (hdisj : ∀ d ∈ pre ++ suf, v ∉ d.preOrderLabels) (swap : Bool) :
    splitImpeAt (.node r (pre ++ c :: suf)) v x swap =
      .node r (pre ++ splitImpeAt c v x swap :: suf) := by
  have hnone : splitAtLabel v (pre ++ c :: suf) = none := splitAtLabel_eq_none_iff.mpr fun d hd h ↦
    (List.mem_append.mp hd).elim
      (fun hp ↦ hdisj d (List.mem_append_left _ hp) (h ▸ d.label_mem_preOrderLabels))
      fun hcs ↦ (List.mem_cons.mp hcs).elim (fun hdc ↦ hc (hdc ▸ h))
        (fun hs ↦ hdisj d (List.mem_append_right _ hs) (h ▸ d.label_mem_preOrderLabels))
  rw [splitImpeAt, hnone, splitImpeAtList_eq_map,
    map_append_singleton_of_disj (fun d ↦ splitImpeAt d v x swap) pre c suf
      fun d hd ↦ splitImpeAt_eq_self_of_notMem (hdisj d hd)]
/-- Strict inequality `minDesc c < minDesc (.node l suf)` at an improper child `c`. -/
theorem splitImpe_minDesc_strict {l : ℕ} {pre suf : List (OrderedTree ℕ)}
    {c : OrderedTree ℕ} (hd : (OrderedTree.node l (pre ++ c :: suf)).IsDistinctLabels)
    (hsuf : ∀ d ∈ suf, minDesc c ≤ minDesc d) (hcl : minDesc c < l) :
    minDesc c < minDesc (.node l suf) := by
  obtain ⟨hl_not, _, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  refine lt_of_le_of_ne (minDesc_le_node_of_lt hcl hsuf) fun heq ↦ ?_
  have hmc := minDesc_mem_preOrderLabels c
  have hmn := minDesc_mem_preOrderLabels (.node l suf); rw [← heq] at hmn
  rcases OrderedTree.mem_preOrderLabels_node_iff.mp hmn with hml | ⟨d, hd', hmd⟩
  · exact hl_not c (by simp) (hml ▸ hmc)
  · rw [List.pairwise_append] at hpw; exact (List.pairwise_cons.mp hpw.2.1).1 d hd' hmc hmd
/-- Unique child decomposition when `v ∈ impeChildrenSet (.node l cs)` is not in `impeListSet`. -/
theorem exists_split_of_mem_impeChildrenSet {l v : ℕ} {cs : List (OrderedTree ℕ)}
    (hd : (OrderedTree.node l cs).IsDistinctLabels) (hv : v ∈ impeChildrenSet (.node l cs))
    (hnot : v ∉ impeListSet l cs) : ∃ pre c suf,
      cs = pre ++ c :: suf ∧ v ∈ impeChildrenSet c ∧ c.label ≠ v ∧
        ∀ d ∈ pre ++ suf, v ∉ d.preOrderLabels := by
  obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  rw [impeChildrenSet_node, Finset.mem_union] at hv
  obtain ⟨c₀, hc₀, hvc₀⟩ := mem_foldr_impeChildrenSet_iff.mp (hv.resolve_left hnot)
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hc₀
  refine ⟨pre, c₀, suf, rfl, hvc₀,
    fun hcl ↦ label_notMem_impeChildrenSet (hcs_d c₀ hc₀) (hcl ▸ hvc₀), fun d hd hvd ↦ ?_⟩
  rw [List.pairwise_append] at hpw; have hvc := mem_preOrderLabels_of_mem_impeChildrenSet hvc₀
  rcases List.mem_append.mp hd with hdp | hds
  · exact hpw.2.2 d hdp c₀ List.mem_cons_self hvd hvc
  · exact (List.pairwise_cons.mp hpw.2.1).1 d hds hvc hvd
/-- Label-set permutation and statistic evolution for `splitImpeAt`. -/
theorem splitImpeAt_spec {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    {v x : ℕ} (hv : v ∈ impeChildrenSet t) (hlt : ∀ y ∈ t.preOrderLabels, y < x) (swap : Bool) :
    (splitImpeAt t v x swap).preOrderLabels.Perm (x :: t.preOrderLabels) ∧
    minDesc (splitImpeAt t v x swap) = minDesc t ∧
    (v ∉ impeListSet t.label t.children →
      (splitImpeAt t v x swap).label = t.label ∧ youngRoot (splitImpeAt t v x swap) = youngRoot t) ∧
    eld (splitImpeAt t v x swap) = (if swap then eld t + 1 else eld t) ∧
    impe (splitImpeAt t v x swap) = (if swap then impe t else impe t + 1) := by
  induction t with | node l cs ih =>
    obtain ⟨_, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    by_cases hlist : v ∈ impeListSet l cs
    · obtain ⟨pre, suf, c, rfl, rfl, hsuf, hcl⟩ := mem_impeListSet_iff.mp hlist
      have hpre : ∀ d ∈ pre, d.label ≠ c.label := fun d hd' hdl ↦ by
        have hpw := (OrderedTree.isDistinctLabels_node_iff.mp hd).2.2
        rw [List.pairwise_append] at hpw
        exact hpw.2.2 d hd' c List.mem_cons_self (hdl ▸ d.label_mem_preOrderLabels)
          c.label_mem_preOrderLabels
      have hcn := splitImpe_minDesc_strict hd hsuf hcl; have hlx : l < x := hlt l (by simp)
      rw [splitImpeAt_node_hit hpre rfl swap]
      refine ⟨?_, minDesc_split_swap (le_of_lt hlx) pre c suf swap, fun hnot ↦ absurd hlist hnot,
        ?_, ?_⟩
      · cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, OrderedTree.preOrderLabels_node,
          List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil] <;> refine List.Perm.cons x ?_
        · simpa only [← List.append_assoc] using List.perm_middle
        · exact (List.Perm.append_left _ List.perm_append_comm).trans
            (by simpa only [← List.append_assoc] using List.perm_middle)
      · have hel := elderListCount_split_swap pre c suf hsuf hcn swap
        cases swap <;> (simp only [Bool.false_eq_true, ↓reduceIte, eld_node, List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          add_zero] at hel ⊢; omega)
      · have him := impeListCount_split_swap hlx pre c suf hcl hsuf hcn swap
        cases swap <;> (simp only [Bool.false_eq_true, ↓reduceIte, impe_node, List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          add_zero] at him ⊢; omega)
    · obtain ⟨pre, c, suf, rfl, hvc, hcl, hdisj⟩ := exists_split_of_mem_impeChildrenSet hd hv hlist
      obtain ⟨hp, hm, _, he, hi⟩ := ih c (by simp) (hcs_d c (by simp)) hvc
        fun y hy ↦ hlt y (OrderedTree.mem_preOrderLabels_of_mem_children (by simp) hy)
      rw [splitImpeAt_node_replace hcl hdisj swap]
      refine ⟨perm_node_replace_child hp, minDesc_replace_child pre suf hm,
        fun _ ↦ ⟨rfl, youngRoot_replace_child pre suf hm⟩, ?_, ?_⟩
      · have := eld_replace_child (l := l) pre suf hm
        cases swap <;> simp only [↓reduceIte, Bool.false_eq_true] at he ⊢ <;> omega
      · have := impe_replace_child (l := l) pre suf hm
        cases swap <;> simp only [↓reduceIte, Bool.false_eq_true] at hi ⊢ <;> omega

/-! ### 3. Insertion Tags (`ExtractTag`, `ValidTag`, `applyTag`) and Extraction (`extractMax`) -/

private def splitLastTwo {α : Type*} : List α → Option (List α × α × α)
  | [] | [_] => none
  | a :: b :: rest => match splitLastTwo (b :: rest) with
    | none => some ([], a, b) | some (pre, u, v) => some (a :: pre, u, v)
private theorem splitLastTwo_append {α : Type*} (pre : List α) (a b : α) :
    splitLastTwo (pre ++ [a, b]) = some (pre, a, b) := by
  induction pre with
  | nil => simp [splitLastTwo]
  | cons x pre ih => cases pre with
    | nil => simp [splitLastTwo]
    | cons y ys =>
      change splitLastTwo (x :: y :: (ys ++ [a, b])) = some (x :: y :: ys, a, b)
      rw [List.cons_append] at ih; rw [splitLastTwo.eq_3, ih]

/-- Five-way combinatorial tag classifying how a new maximum label `x` is inserted or extracted. -/
inductive ExtractTag : Type
  /-- Append leaf `x` as the rightmost child of vertex `p`. -/
  | append (p : ℕ)
  /-- Insert leaf `x` immediately to the left of non-root vertex `v`. -/
  | insertLeft (v : ℕ)
  /-- Subdivide the incoming parent edge of non-root vertex `v` by `x`. -/
  | subdivide (v : ℕ)
  /-- Split the parent of improper child `v` with `v` placed to the left (`impe` step). -/
  | splitLeft (v : ℕ)
  /-- Split the parent of improper child `v` with `v` placed to the right (`eld` step). -/
  | splitRight (v : ℕ)
  deriving DecidableEq

/-- Local extraction step when `c` is the child of `.node r` whose root label equals `x`. -/
def extractMaxHere (r : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    Option (List (OrderedTree ℕ) × ExtractTag) :=
  match splitLastTwo c.children with
  | some (ppre, a, b) => if minDesc a < minDesc b then
      some (.node b.label (ppre ++ a :: b.children) :: cs, .splitLeft a.label)
    else some (.node a.label (ppre ++ b :: a.children) :: cs, .splitRight b.label)
  | none => match c.children with
    | [] => match cs with | [] => some ([], .append r) | s :: _ => some (cs, .insertLeft s.label)
    | [d] => some (d :: cs, .subdivide d.label) | _ :: _ :: _ => none
@[simp] theorem extractMaxHere_leaf_nil (r x : ℕ) :
    extractMaxHere r (.node x []) [] = some ([], .append r) := by rfl
@[simp] theorem extractMaxHere_leaf_cons (r x : ℕ) (s : OrderedTree ℕ) (suf) :
    extractMaxHere r (.node x []) (s :: suf) = some (s :: suf, .insertLeft s.label) := by rfl
@[simp] theorem extractMaxHere_singleton (r x : ℕ) (d : OrderedTree ℕ) (cs) :
    extractMaxHere r (.node x [d]) cs = some (d :: cs, .subdivide d.label) := by rfl
/-- Evaluation of `extractMaxHere` when `c` has at least two children `ppre ++ [a, b]`. -/
theorem extractMaxHere_append_pair (r x : ℕ) (ppre : List (OrderedTree ℕ))
    (a b : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    extractMaxHere r (.node x (ppre ++ [a, b])) cs =
      if minDesc a < minDesc b then
        some (.node b.label (ppre ++ a :: b.children) :: cs, .splitLeft a.label)
      else some (.node a.label (ppre ++ b :: a.children) :: cs, .splitRight b.label) := by
  simp [extractMaxHere, splitLastTwo_append]
mutual
  /-- Extract non-root vertex `x` from an ordered tree, returning the reduced tree and tag. -/
  def extractMax : OrderedTree ℕ → ℕ → Option (OrderedTree ℕ × ExtractTag)
    | .node r cs, x => (extractMaxList r x cs).map fun p ↦ (.node r p.1, p.2)
  /-- Extract vertex `x` across the child list `cs` of a node with label `r`. -/
  def extractMaxList (r x : ℕ) :
      List (OrderedTree ℕ) → Option (List (OrderedTree ℕ) × ExtractTag)
    | [] => none
    | c :: cs => if c.label = x then extractMaxHere r c cs else match extractMax c x with
      | some (c', tag) => some (c' :: cs, tag)
      | none => (extractMaxList r x cs).map fun p ↦ (c :: p.1, p.2)
end
@[simp] theorem extractMax_node (r : ℕ) (cs) (x : ℕ) :
    extractMax (.node r cs) x = (extractMaxList r x cs).map fun p ↦ (.node r p.1, p.2) := by rfl
@[simp] theorem extractMaxList_nil (r x : ℕ) : extractMaxList r x [] = none := by rfl
/-- Step equation for `extractMaxList` on a nonempty sibling list `c :: cs`. -/
theorem extractMaxList_cons (r x : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    extractMaxList r x (c :: cs) = if c.label = x then extractMaxHere r c cs
      else match extractMax c x with
        | some (c', tag) => some (c' :: cs, tag)
        | none => (extractMaxList r x cs).map fun p ↦ (c :: p.1, p.2) := by rfl
/-- Apply the insertion operation encoded by `ExtractTag` with new vertex label `x`. -/
def applyTag (t : OrderedTree ℕ) (x : ℕ) : ExtractTag → OrderedTree ℕ
  | .append p => appendRightAt t p x | .insertLeft v => insertLeftOf t v x
  | .subdivide v => subdivideAt t v x | .splitLeft v => splitImpeAt t v x false
  | .splitRight v => splitImpeAt t v x true
@[simp] theorem applyTag_append (t) (x p : ℕ) :
    applyTag t x (.append p) = appendRightAt t p x := by rfl
@[simp] theorem applyTag_insertLeft (t) (x v : ℕ) :
    applyTag t x (.insertLeft v) = insertLeftOf t v x := by rfl
@[simp] theorem applyTag_subdivide (t) (x v : ℕ) :
    applyTag t x (.subdivide v) = subdivideAt t v x := by rfl
@[simp] theorem applyTag_splitLeft (t) (x v : ℕ) :
    applyTag t x (.splitLeft v) = splitImpeAt t v x false := by rfl
@[simp] theorem applyTag_splitRight (t) (x v : ℕ) :
    applyTag t x (.splitRight v) = splitImpeAt t v x true := by rfl
/-- Validity predicate characterizing which `ExtractTag` choices are admissible on tree `t`. -/
def ValidTag (t : OrderedTree ℕ) : ExtractTag → Prop
  | .append p => p ∈ t.preOrderLabels
  | .insertLeft v | .subdivide v => v ∈ t.preOrderLabels ∧ v ≠ t.label
  | .splitLeft v | .splitRight v => v ∈ impeChildrenSet t
@[simp] theorem validTag_append_iff (t) (p : ℕ) :
    ValidTag t (.append p) ↔ p ∈ t.preOrderLabels := by rfl
@[simp] theorem validTag_insertLeft_iff (t) (v : ℕ) :
    ValidTag t (.insertLeft v) ↔ v ∈ t.preOrderLabels ∧ v ≠ t.label := by rfl
@[simp] theorem validTag_subdivide_iff (t) (v : ℕ) :
    ValidTag t (.subdivide v) ↔ v ∈ t.preOrderLabels ∧ v ≠ t.label := by rfl
@[simp] theorem validTag_splitLeft_iff (t) (v : ℕ) :
    ValidTag t (.splitLeft v) ↔ v ∈ impeChildrenSet t := by rfl
@[simp] theorem validTag_splitRight_iff (t) (v : ℕ) :
    ValidTag t (.splitRight v) ↔ v ∈ impeChildrenSet t := by rfl

end Papers.arxiv_1905_02083
end
