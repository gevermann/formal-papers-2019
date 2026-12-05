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

public import Papers.arxiv_1905_02083.PlanarTheoremCore
public import Papers.arxiv_1905_02083.Polynomials

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Planar Tree Expansion for Generalized Ramanujan Polynomials

Proves the Guo–Zeng combinatorial interpretation (Theorem 2.5) of the four-variable generalized
Ramanujan polynomials $Q_n(x, y, z, t)$ in Lucas Randazzo, *"Arboretum for a generalization of
Ramanujan polynomials"* (`arXiv:1905.02083v1`), in terms of `PlanarTree (n + 1)` via the bijective
insertion/extraction correspondence `planarEquivSucc` between `PlanarTree (n + 1)` and
`PlanarTree (n + 2)`.

## Main declarations

- `extractMax_applyTag`, `extractMax_spec`: two-sided round-trip inversion theorems between
  `applyTag` and `extractMax` on `OrderedTree ℕ`.
- `planarWeight`, `PlanarChoice`, `planarChoiceEquivSum`, `planarEquivSucc`: monomial weight and
  bijection `((T : PlanarTree (n + 1)) × PlanarChoice n T) ≃ PlanarTree (n + 2)`.
- `genRamanujanPoly_eq_sum_planarTree`: Guo–Zeng planar tree expansion for $Q_n(x, y, z, t)$.

## Source correspondence

- `greg.tex` (Section 2, Theorem 2.5):
  `genRamanujanPoly_eq_sum_planarTree`.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_1905_02083
open Finset MvPolynomial

/-! ### 1. Improper-Child Cardinality and Two-Sided Extraction Round-Trips -/

private theorem impeListSet_eq_empty_of_forall_le {l : ℕ} {cs : List (OrderedTree ℕ)}
    (h : ∀ c ∈ cs, l ≤ minDesc c) : impeListSet l cs = ∅ := by
  induction cs with | nil => simp | cons c cs ih =>
    rw [impeListSet_cons, ite_eq_right (fun ⟨_, hlt⟩ ↦ absurd hlt
      (not_lt.mpr (h c List.mem_cons_self))), Finset.empty_union]
    exact ih fun d hd ↦ h d (List.mem_cons_of_mem c hd)
private theorem card_impeChildrenSet {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) :
    (impeChildrenSet t).card = impe t := by
  have hlist : ∀ l (cs : List (OrderedTree ℕ)), (cs.map OrderedTree.label).Nodup →
      (impeListSet l cs).card = impeListCount l cs := fun l cs hn ↦ by
    induction cs with | nil => simp | cons c cs ih =>
      rw [List.map_cons, List.nodup_cons] at hn; rw [impeListSet_cons, impeListCount_cons]
      have hdisj : c.label ∉ impeListSet l cs := fun h ↦
        let ⟨d, hd, hdl⟩ := mem_impeListSet_preOrderLabels h; hn.1 (List.mem_map.mpr ⟨d, hd, hdl⟩)
      split_ifs
      · rw [Finset.singleton_union, Finset.card_insert_of_notMem hdisj, ih hn.2]; omega
      · rw [Finset.empty_union, ih hn.2]; omega
  have hsub : ∀ (cs : List (OrderedTree ℕ)),
      (cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) →
      (∀ c ∈ cs, (impeChildrenSet c).card = impe c) →
      (cs.foldr (fun c s ↦ impeChildrenSet c ∪ s) ∅).card = (cs.map impe).sum :=
    fun cs hpw hcard ↦ by
      induction cs with | nil => simp | cons c cs ih =>
        rw [List.pairwise_cons] at hpw
        have hdisj : Disjoint (impeChildrenSet c) (cs.foldr (fun d s ↦ impeChildrenSet d ∪ s) ∅) :=
          Finset.disjoint_left.mpr fun v hvc hvcs ↦ by
            obtain ⟨d, hd, hvd⟩ := mem_foldr_impeChildrenSet_iff.mp hvcs
            exact hpw.1 d hd (mem_preOrderLabels_of_mem_impeChildrenSet hvc)
              (mem_preOrderLabels_of_mem_impeChildrenSet hvd)
        simp only [List.foldr_cons, Finset.card_union_of_disjoint hdisj, List.map_cons,
          List.sum_cons, hcard c List.mem_cons_self, ih hpw.2 fun d hd ↦ hcard d (by simp [hd])]
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    have hnodup : (cs.map OrderedTree.label).Nodup := by
      have aux : ∀ cs₁ : List (OrderedTree ℕ), (cs₁.Pairwise fun c₁ c₂ ↦
          c₁.preOrderLabels.Disjoint c₂.preOrderLabels) → (cs₁.map OrderedTree.label).Nodup := by
        intro cs₁; induction cs₁ with | nil => simp | cons c cs₁ ih₁ =>
          intro h; rw [List.pairwise_cons] at h; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm ↦ let ⟨d, hd', hdl⟩ := List.mem_map.mp hm
            h.1 d hd' c.label_mem_preOrderLabels (hdl ▸ d.label_mem_preOrderLabels), ih₁ h.2⟩
      exact aux cs hpw
    have hdisj : Disjoint (impeListSet r cs) (cs.foldr (fun c s ↦ impeChildrenSet c ∪ s) ∅) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        obtain ⟨c₁, hc₁, rfl⟩ := mem_impeListSet_preOrderLabels hv1
        obtain ⟨c₂, hc₂, hvc₂⟩ := mem_foldr_impeChildrenSet_iff.mp hv2
        by_cases heq : c₁ = c₂
        · subst heq; exact label_notMem_impeChildrenSet (hcs_d c₁ hc₁) hvc₂
        · exact hpw.forall hc₁ hc₂ heq c₁.label_mem_preOrderLabels
            (mem_preOrderLabels_of_mem_impeChildrenSet hvc₂)
    rw [impeChildrenSet_node, impe_node, Finset.card_union_of_disjoint hdisj,
      hlist r cs hnodup, hsub cs hpw (fun c hc ↦ ih c hc (hcs_d c hc))]
private theorem isDistinctLabels_replace_child {r : ℕ} {pre suf : List (OrderedTree ℕ)}
    {c u : OrderedTree ℕ} (hd : (OrderedTree.node r (pre ++ c :: suf)).IsDistinctLabels)
    (hu_d : u.IsDistinctLabels) (hsub : ∀ y ∈ u.preOrderLabels, y ∈ c.preOrderLabels) :
    (OrderedTree.node r (pre ++ u :: suf)).IsDistinctLabels := by
  obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  refine OrderedTree.isDistinctLabels_node_iff.mpr ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact hr_not e (by simp [h])
    · rcases List.mem_cons.mp h with rfl | hs
      · exact fun hru ↦ hr_not c (by simp) (hsub r hru)
      · exact hr_not e (by simp [hs])
  · rcases List.mem_append.mp he with h | h
    · exact hcs_d e (by simp [h])
    · exact (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ hu_d) (fun hs ↦ hcs_d e (by simp [hs]))
  · rw [List.pairwise_append] at hpw ⊢; have hcs_pw := List.pairwise_cons.mp hpw.2.1
    refine ⟨hpw.1, List.pairwise_cons.mpr ⟨fun e he y hyu hye ↦
        hcs_pw.1 e he (hsub y hyu) hye, hcs_pw.2⟩, fun a ha b hb ↦ ?_⟩
    exact (List.mem_cons.mp hb).elim (fun hb' y hya hyu ↦
      hpw.2.2 a ha c List.mem_cons_self hya (hsub y (hb' ▸ hyu)))
      (fun hs ↦ hpw.2.2 a ha b (List.mem_cons_of_mem c hs))
private theorem exists_append_two_of_two_cons {α : Type*} (d d₂ : α) (ds : List α) :
    ∃ ppre a b, d :: d₂ :: ds = ppre ++ [a, b] := by
  induction ds generalizing d d₂ with
  | nil => exact ⟨[], d, d₂, rfl⟩
  | cons d₃ r ih => obtain ⟨p, a, b, h⟩ := ih d₂ d₃; exact ⟨d :: p, a, b, congrArg (d :: ·) h⟩
private theorem extractMax_eq_none_of_notMem {t : OrderedTree ℕ} {x : ℕ}
    (hx : x ∉ t.preOrderLabels) : extractMax t x = none := by
  induction t with | node r cs ih =>
    rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hx
    rw [extractMax_node, Option.map_eq_none_iff]
    induction cs with | nil => exact extractMaxList_nil r x | cons c cs ihcs =>
      have hxc : x ∉ c.preOrderLabels := fun h ↦ hx.2 ⟨c, List.mem_cons_self, h⟩
      rw [extractMaxList_cons, ite_eq_right (show c.label ≠ x from fun h ↦ hxc
          (h ▸ c.label_mem_preOrderLabels)), ih c List.mem_cons_self hxc, ihcs (fun d hd ↦
            ih d (List.mem_cons_of_mem c hd)) ⟨hx.1, fun ⟨d, hd, hxd⟩ ↦ hx.2 ⟨d, .tail c hd,
              hxd⟩⟩]; rfl
private theorem extractMaxList_append_skip (r x : ℕ) {pre tail : List (OrderedTree ℕ)}
    (hpre : ∀ d ∈ pre, x ∉ d.preOrderLabels) : extractMaxList r x (pre ++ tail) =
      (extractMaxList r x tail).map fun p ↦ (pre ++ p.1, p.2) := by
  induction pre with | nil => simp | cons d pre ih =>
    have hxd := hpre d List.mem_cons_self
    rw [List.cons_append, extractMaxList_cons, ite_eq_right (show d.label ≠ x from fun h ↦ hxd
        (h ▸ d.label_mem_preOrderLabels)), extractMax_eq_none_of_notMem hxd,
      ih fun e he ↦ hpre e (List.mem_cons_of_mem d he)]
    cases extractMaxList r x tail <;> simp
private theorem extractMax_node_skip (r x : ℕ) {pre tail : List (OrderedTree ℕ)}
    (hpre : ∀ d ∈ pre, x ∉ d.preOrderLabels) : extractMax (.node r (pre ++ tail)) x =
      (extractMaxList r x tail).map fun p ↦ (.node r (pre ++ p.1), p.2) := by
  rw [extractMax_node, extractMaxList_append_skip r x hpre, Option.map_map]; rfl
private theorem validTag_lift {r : ℕ} {pre suf : List (OrderedTree ℕ)} {c : OrderedTree ℕ}
    {tag : ExtractTag} (hr : r ∉ c.preOrderLabels) (h : ValidTag c tag) :
    ValidTag (.node r (pre ++ c :: suf)) tag := by
  cases tag with
  | append p =>
    simp only [validTag_append_iff] at h ⊢
    exact OrderedTree.mem_preOrderLabels_of_mem_children (by simp) h
  | insertLeft v | subdivide v =>
    simp only [validTag_insertLeft_iff, validTag_subdivide_iff] at h ⊢
    exact ⟨OrderedTree.mem_preOrderLabels_of_mem_children (by simp) h.1,
      fun heq ↦ by rw [OrderedTree.label_node] at heq; exact hr (heq ▸ h.1)⟩
  | splitLeft v | splitRight v =>
    simp only [validTag_splitLeft_iff, validTag_splitRight_iff, impeChildrenSet_node,
      Finset.mem_union] at h ⊢
    exact Or.inr (mem_foldr_impeChildrenSet_iff.mpr ⟨c, by simp, h⟩)
private theorem extractMax_appendRightAt {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    {p x : ℕ} (hp : p ∈ t.preOrderLabels) (hx : x ∉ t.preOrderLabels) :
    extractMax (appendRightAt t p x) x = some (t, .append p) := by
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hx
    by_cases hrp : r = p
    · subst hrp
      rw [appendRightAt_node_self, extractMax_node_skip r x fun d hd' hxd ↦ hx.2 ⟨d, hd', hxd⟩,
        extractMaxList_cons]; simp
    · rcases OrderedTree.mem_preOrderLabels_node_iff.mp hp with rfl | hmem
      · exact absurd rfl hrp
      · obtain ⟨pre, c, suf, rfl, hpc, hdisj⟩ := exists_split_of_mem_children_preOrder hpw hmem
        have hxc : x ∉ c.preOrderLabels := fun h ↦ hx.2 ⟨c, by simp, h⟩
        have hcl : (appendRightAt c p x).label ≠ x := by
          rw [label_appendRightAt]; exact fun h ↦ hxc (h ▸ c.label_mem_preOrderLabels)
        rw [appendRightAt_node_replace hrp pre c suf hdisj,
          extractMax_node_skip r x fun d hd' hxd ↦ hx.2 ⟨d, by simp [hd'], hxd⟩,
          extractMaxList_cons, ite_eq_right hcl, ih c (by simp) (hcs_d c (by simp)) hpc hxc]; simp
private theorem extractMax_mapChildAt (f : OrderedTree ℕ → List (OrderedTree ℕ))
    (x : ℕ) (tag : ℕ → ExtractTag) (hstep : ∀ r suf c, c.label ≠ x →
      extractMaxList r x (f c ++ suf) = some (c :: suf, tag c.label))
    {t : OrderedTree ℕ} (hd : t.IsDistinctLabels) {v : ℕ} (hv : v ∈ t.preOrderLabels)
    (hne : v ≠ t.label) (hx : x ∉ t.preOrderLabels) :
    extractMax (mapChildAt f t v) x = some (t, tag v) := by
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.label_node] at hne; rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hx
    rcases OrderedTree.mem_preOrderLabels_node_iff.mp hv with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨pre, c, suf, rfl, hvc, hdisj⟩ := exists_split_of_mem_children_preOrder hpw hmem
      have hxc : x ∉ c.preOrderLabels := fun h ↦ hx.2 ⟨c, by simp, h⟩
      have hcx : c.label ≠ x := fun h ↦ hxc (h ▸ c.label_mem_preOrderLabels)
      by_cases hcl : c.label = v
      · rw [mapChildAt_node_hit f r (fun d hd' ↦ hdisj d (List.mem_append_left _ hd')) hcl,
          List.append_assoc, extractMax_node_skip r x fun d hd' hxd ↦ hx.2 ⟨d, by simp [hd'],
            hxd⟩, hstep r suf c hcx]; simp [hcl]
      · have hne_x : (mapChildAt f c v).label ≠ x := by rw [label_mapChildAt]; exact hcx
        rw [mapChildAt_node_replace f r hdisj hcl, extractMax_node_skip r x fun d hd' hxd ↦
            hx.2 ⟨d, by simp [hd'], hxd⟩, extractMaxList_cons, ite_eq_right hne_x,
          ih c (by simp) (hcs_d c (by simp)) hvc (Ne.symm hcl) hxc]; simp
private theorem label_splitImpeAt_of_notMem {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    {v x : ℕ} (hv : v ∈ impeChildrenSet t) (hnot : v ∉ impeListSet t.label t.children)
    (swap : Bool) : (splitImpeAt t v x swap).label = t.label := by
  cases t with | node l cs =>
    obtain ⟨pre, c, suf, rfl, _, hcl, hdisj⟩ := exists_split_of_mem_impeChildrenSet hd hv hnot
    rw [splitImpeAt_node_replace hcl hdisj swap, OrderedTree.label_node, OrderedTree.label_node]
private theorem extractMax_splitImpeAt {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    {v x : ℕ} (hv : v ∈ impeChildrenSet t) (hnot : v ∉ impeListSet t.label t.children)
    (hx : x ∉ t.preOrderLabels) (swap : Bool) : extractMax (splitImpeAt t v x swap) x =
      some (t, if swap then .splitRight v else .splitLeft v) := by
  induction t with | node r cs ih =>
    obtain ⟨_, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.mem_preOrderLabels_node_iff, not_or] at hx
    obtain ⟨pre, c₀, suf, rfl, hvc₀, hc₀_ne, hdisj⟩ :=
      exists_split_of_mem_impeChildrenSet hd hv hnot
    rw [splitImpeAt_node_replace hc₀_ne hdisj swap,
      extractMax_node_skip r x fun d hd' hxd ↦ hx.2 ⟨d, by simp [hd'], hxd⟩]
    have hxc₀ : x ∉ c₀.preOrderLabels := fun h ↦ hx.2 ⟨c₀, by simp, h⟩
    cases hsub : c₀ with | node l₁ cs₁ =>
      subst hsub; by_cases hlist₁ : v ∈ impeListSet l₁ cs₁
      · obtain ⟨ppre, psuf, c₁, rfl, hcl₁, hsuf₁, hlt₁⟩ := mem_impeListSet_iff.mp hlist₁
        have hc₁d := hcs_d (.node l₁ (ppre ++ c₁ :: psuf)) (by simp)
        have hpre₁ : ∀ d ∈ ppre, d.label ≠ v := fun d hd' hdl ↦ by
          have hpw := (OrderedTree.isDistinctLabels_node_iff.mp hc₁d).2.2
          rw [List.pairwise_append] at hpw; exact hpw.2.2 d hd' c₁ List.mem_cons_self
            (hdl ▸ d.label_mem_preOrderLabels) (hcl₁ ▸ c₁.label_mem_preOrderLabels)
        have hmin_lt := splitImpe_minDesc_strict hc₁d hsuf₁ hlt₁
        rw [splitImpeAt_node_hit hpre₁ hcl₁ swap]
        cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, extractMaxList_cons,
          OrderedTree.label_node, extractMaxHere_append_pair, OrderedTree.children_node,
          hmin_lt, not_lt.mpr (le_of_lt hmin_lt), hcl₁, Option.map_some]
      · have hlab : (splitImpeAt (.node l₁ cs₁) v x swap).label ≠ x := by
          rw [label_splitImpeAt_of_notMem (hcs_d _ (by simp)) hvc₀ hlist₁ swap,
            OrderedTree.label_node]
          exact fun h ↦ hxc₀ (h ▸ (OrderedTree.node l₁ cs₁).label_mem_preOrderLabels)
        rw [extractMaxList_cons, ite_eq_right hlab,
          ih (.node l₁ cs₁) (by simp) (hcs_d _ (by simp)) hvc₀ hlist₁ hxc₀]; simp

/-- Left-inverse round-trip: extracting `x` after `applyTag t x tag` recovers `(t, tag)`. -/
theorem extractMax_applyTag {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    {x : ℕ} (hx : x ∉ t.preOrderLabels) {tag : ExtractTag} (htag : ValidTag t tag)
    (hroot : ∀ c ∈ t.children, t.label ≤ minDesc c) :
    extractMax (applyTag t x tag) x = some (t, tag) := by
  have hnot : ∀ v, v ∉ impeListSet t.label t.children := fun v ↦ by
    rw [impeListSet_eq_empty_of_forall_le hroot]; simp
  cases tag with
  | append p => rw [applyTag_append]; exact extractMax_appendRightAt hd (by simpa using htag) hx
  | insertLeft v =>
    have hv := (validTag_insertLeft_iff t v).mp htag
    rw [applyTag_insertLeft, insertLeftOf_def]
    exact extractMax_mapChildAt (fun c ↦ [.node x [], c]) x .insertLeft
      (fun _ _ _ _ ↦ by rw [List.cons_append, extractMaxList_cons]; simp) hd hv.1 hv.2 hx
  | subdivide v =>
    have hv := (validTag_subdivide_iff t v).mp htag
    rw [applyTag_subdivide, subdivideAt_def]
    exact extractMax_mapChildAt (fun c ↦ [.node x [c]]) x .subdivide
      (fun _ _ _ _ ↦ by rw [List.cons_append, extractMaxList_cons]; simp) hd hv.1 hv.2 hx
  | splitLeft v =>
    rw [applyTag_splitLeft]
    exact extractMax_splitImpeAt hd ((validTag_splitLeft_iff t v).mp htag) (hnot v) hx false
  | splitRight v =>
    rw [applyTag_splitRight]
    exact extractMax_splitImpeAt hd ((validTag_splitRight_iff t v).mp htag) (hnot v) hx true

private theorem isDistinctLabels_drop_child {r : ℕ} {pre suf : List (OrderedTree ℕ)}
    {c : OrderedTree ℕ} (hd : (OrderedTree.node r (pre ++ c :: suf)).IsDistinctLabels) :
    (OrderedTree.node r (pre ++ suf)).IsDistinctLabels := by
  obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  exact OrderedTree.isDistinctLabels_node_iff.mpr ⟨fun e he ↦ hr_not e (by simp at he ⊢; tauto),
    fun e he ↦ hcs_d e (by simp at he ⊢; tauto),
    hpw.sublist (.append_left (List.sublist_cons_self _ _) _)⟩
private theorem perm_node_extract_single (r x : ℕ) (pre ds suf : List (OrderedTree ℕ)) :
    (x :: (OrderedTree.node r (pre ++ ds ++ suf)).preOrderLabels).Perm
      (OrderedTree.node r (pre ++ .node x ds :: suf)).preOrderLabels := by
  simp only [OrderedTree.preOrderLabels_node, List.map_append, List.map_cons,
    List.flatten_append, List.flatten_cons]
  exact (List.Perm.swap r x _).trans (.cons r (by
    simpa only [List.append_assoc, List.cons_append] using List.perm_middle.symm))
private theorem extractMax_split_branch {r x : ℕ} {pre suf ppre : List (OrderedTree ℕ)}
    {a b p q : OrderedTree ℕ} {swap : Bool}
    (hpq : (swap = false ∧ p = a ∧ q = b) ∨ (swap = true ∧ p = b ∧ q = a))
    (hlt : minDesc p < minDesc q)
    (hd : (OrderedTree.node r (pre ++ .node x (ppre ++ [a, b]) :: suf)).IsDistinctLabels)
    (hskip : ∀ d ∈ pre, x ∉ d.preOrderLabels) :
    ∃ t tag, extractMax (.node r (pre ++ .node x (ppre ++ [a, b]) :: suf)) x = some (t, tag) ∧
      t.label = r ∧ t.IsDistinctLabels ∧ (x :: t.preOrderLabels).Perm
        (OrderedTree.node r (pre ++ .node x (ppre ++ [a, b]) :: suf)).preOrderLabels ∧
      applyTag t x tag = .node r (pre ++ .node x (ppre ++ [a, b]) :: suf) ∧ ValidTag t tag := by
  let c := OrderedTree.node x (ppre ++ [a, b])
  let u₀ := OrderedTree.node q.label (ppre ++ p :: q.children)
  obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hcd : c.IsDistinctLabels := hcs_d c (by simp [c])
  obtain ⟨_, _, hds_pw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hcd
  have hu₀_perm :
      u₀.preOrderLabels.Perm ((ppre ++ [a, b]).map OrderedTree.preOrderLabels).flatten := by
    have hq : q.preOrderLabels = q.label :: (q.children.map OrderedTree.preOrderLabels).flatten :=
      by cases q; simp [OrderedTree.preOrderLabels_node]
    have h1 : u₀.preOrderLabels.Perm ((ppre ++ [p, q]).map OrderedTree.preOrderLabels).flatten := by
      simp only [u₀, OrderedTree.preOrderLabels_node, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, hq]
      simpa only [← List.append_assoc] using (List.perm_middle
        (l₁ := (ppre.map OrderedTree.preOrderLabels).flatten ++ p.preOrderLabels)
        (a := q.label) (l₂ := (q.children.map OrderedTree.preOrderLabels).flatten)).symm
    rcases hpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h1
    · exact h1.trans (by simpa only [List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using
          List.Perm.append_left _ List.perm_append_comm)
  have hu₀_d : u₀.IsDistinctLabels := by
    have hcb : c.preOrderLabels.Nodup := hcd
    rw [OrderedTree.preOrderLabels_node, List.nodup_cons] at hcb
    exact hu₀_perm.nodup_iff.mpr hcb.2
  have hu_sub : ∀ y ∈ u₀.preOrderLabels, y ∈ c.preOrderLabels := fun y hy ↦ by
    rw [hu₀_perm.mem_iff] at hy; rcases List.mem_flatten.mp hy with ⟨l, hl, hyl⟩
    rcases List.mem_map.mp hl with ⟨d, hd', rfl⟩
    exact OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨d, hd', hyl⟩)
  have hp_mem_c : p.label ∈ c.preOrderLabels := OrderedTree.mem_preOrderLabels_of_mem_children
    (by rcases hpq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp [c])
    (OrderedTree.label_mem_preOrderLabels _)
  have hdisj_u : ∀ e ∈ pre ++ suf, p.label ∉ e.preOrderLabels := fun e he hpe ↦ by
    rw [List.pairwise_append] at hpw
    rcases List.mem_append.mp he with he_pre | he_suf
    · exact hpw.2.2 e he_pre c List.mem_cons_self hpe hp_mem_c
    · exact (List.pairwise_cons.mp hpw.2.1).1 e he_suf hp_mem_c hpe
  have hu₀_ne : u₀.label ≠ p.label := fun hel ↦ by
    rw [List.pairwise_append] at hds_pw
    have hdis := (List.pairwise_cons.mp hds_pw.2.1).1 b (List.mem_singleton.mpr rfl)
    rcases hpq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact hdis p.label_mem_preOrderLabels (hel ▸ q.label_mem_preOrderLabels)
    · exact hdis q.label_mem_preOrderLabels (hel.symm ▸ p.label_mem_preOrderLabels)
  have hppre_ne : ∀ e ∈ ppre, e.label ≠ p.label := fun e he hel ↦ by
    rw [List.pairwise_append] at hds_pw
    exact hds_pw.2.2 e he p (by rcases hpq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp)
      (hel ▸ e.label_mem_preOrderLabels) p.label_mem_preOrderLabels
  refine ⟨.node r (pre ++ u₀ :: suf), if swap then .splitRight p.label else .splitLeft p.label,
    ?_, rfl, isDistinctLabels_replace_child hd hu₀_d hu_sub, (perm_node_replace_child (by
      rw [OrderedTree.preOrderLabels_node]; exact (List.Perm.cons x hu₀_perm).symm)).symm, ?_,
    validTag_lift (fun h ↦ hr_not c (by simp [c]) (hu_sub r h)) (by
      have him := mem_impeListSet_iff.mpr ⟨ppre, q.children, p, rfl, rfl,
        fun e he ↦ le_of_lt (lt_of_lt_of_le hlt (minDesc_le_of_mem_children he)),
        lt_of_lt_of_le hlt (minDesc_le_label q)⟩
      cases swap <;> simp only [↓reduceIte, Bool.false_eq_true, validTag_splitLeft_iff,
        validTag_splitRight_iff, u₀, impeChildrenSet_node] <;> exact Finset.mem_union_left _ him)⟩
  · rw [extractMax_node_skip r x hskip, extractMaxList_cons]
    rcases hpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [OrderedTree.label_node,
      extractMaxHere_append_pair, hlt, not_lt.mpr (le_of_lt hlt), u₀]
  · rcases hpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [↓reduceIte, Bool.false_eq_true, applyTag_splitLeft, applyTag_splitRight,
        splitImpeAt_node_replace hu₀_ne hdisj_u, u₀, splitImpeAt_node_hit hppre_ne rfl,
        OrderedTree.node_label_children]
private theorem applyTag_lift {r x : ℕ} {pre suf : List (OrderedTree ℕ)} {c c' : OrderedTree ℕ}
    {tag : ExtractTag} (hd : (OrderedTree.node r (pre ++ c :: suf)).IsDistinctLabels)
    (hc'_d : c'.IsDistinctLabels) (hcl' : c'.label = c.label)
    (hperm_c : (x :: c'.preOrderLabels).Perm c.preOrderLabels)
    (happ_c : applyTag c' x tag = c) (htag_c : ValidTag c' tag) :
    applyTag (.node r (pre ++ c' :: suf)) x tag = .node r (pre ++ c :: suf) := by
  obtain ⟨hr_not, _, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hdisj : ∀ y ∈ c'.preOrderLabels, y ∈ c.preOrderLabels :=
    fun y hy ↦ hperm_c.mem_iff.mp (List.mem_cons_of_mem x hy)
  have hnot_ps : ∀ v ∈ c'.preOrderLabels, ∀ e ∈ pre ++ suf, v ∉ e.preOrderLabels :=
    fun v hv e he h ↦ by
      rw [List.pairwise_append] at hpw
      exact (List.mem_append.mp he).elim
        (fun he_p ↦ hpw.2.2 e he_p c List.mem_cons_self h (hdisj v hv))
        (fun he_s ↦ (List.pairwise_cons.mp hpw.2.1).1 e he_s (hdisj v hv) h)
  cases tag with
  | append p =>
    have hp := (validTag_append_iff c' p).mp htag_c; simp only [applyTag_append] at happ_c ⊢
    rw [appendRightAt_node_replace (fun h : r = p ↦ hr_not c (by simp) (h.symm ▸ hdisj p hp))
      pre c' suf (hnot_ps p hp), happ_c]
  | insertLeft v | subdivide v =>
    simp only [validTag_insertLeft_iff, validTag_subdivide_iff] at htag_c
    simp only [applyTag_insertLeft, applyTag_subdivide, insertLeftOf_def,
      subdivideAt_def] at happ_c ⊢
    rw [mapChildAt_node_replace _ r (hnot_ps v htag_c.1) (hcl'.symm ▸ htag_c.2.symm), happ_c]
  | splitLeft v | splitRight v =>
    simp only [validTag_splitLeft_iff, validTag_splitRight_iff] at htag_c
    have hv_c := mem_preOrderLabels_of_mem_impeChildrenSet htag_c
    simp only [applyTag_splitLeft, applyTag_splitRight] at happ_c ⊢
    rw [splitImpeAt_node_replace (fun h ↦ label_notMem_impeChildrenSet hc'_d (h ▸ htag_c))
      (hnot_ps v hv_c), happ_c]

/-- Right-inverse specification of `extractMax`: on any distinct-label tree `t'` containing non-root
label `x`, `extractMax t' x` succeeds and yields `(t, tag)` with `applyTag t x tag = t'`. -/
theorem extractMax_spec {t' : OrderedTree ℕ} (hd : t'.IsDistinctLabels)
    {x : ℕ} (hx_mem : x ∈ t'.preOrderLabels) (hx_ne : x ≠ t'.label) :
    ∃ t tag, extractMax t' x = some (t, tag) ∧ t.label = t'.label ∧ t.IsDistinctLabels ∧
      (x :: t.preOrderLabels).Perm t'.preOrderLabels ∧ applyTag t x tag = t' ∧ ValidTag t tag := by
  induction t' with | node r cs ih =>
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [OrderedTree.label_node] at hx_ne
    rcases OrderedTree.mem_preOrderLabels_node_iff.mp hx_mem with rfl | hmem
    · exact absurd rfl hx_ne
    · obtain ⟨pre, c, suf, rfl, hxc, hdisj⟩ := exists_split_of_mem_children_preOrder hpw hmem
      have hskip : ∀ d ∈ pre, x ∉ d.preOrderLabels :=
        fun d hd' ↦ hdisj d (List.mem_append_left _ hd')
      by_cases hcl : c.label = x
      · rcases c with ⟨l, ds⟩; rw [OrderedTree.label_node] at hcl; subst l
        rcases ds with _ | ⟨d, _ | ⟨d₂, ds'⟩⟩
        · cases suf with
          | nil =>
            refine ⟨.node r pre, .append r, ?_, rfl,
              (by simpa using isDistinctLabels_drop_child hd),
              (by simpa using perm_node_extract_single r x pre [] []), by simp, by simp⟩
            rw [extractMax_node_skip r x hskip, extractMaxList_cons]; simp
          | cons s suf' =>
            refine ⟨.node r (pre ++ s :: suf'), .insertLeft s.label, ?_, rfl,
              isDistinctLabels_drop_child hd,
              (by simpa using perm_node_extract_single r x pre [] (s :: suf')), ?_,
              (validTag_insertLeft_iff _ _).mpr
                ⟨OrderedTree.mem_preOrderLabels_of_mem_children (by simp)
                  s.label_mem_preOrderLabels, fun heq ↦ by
                    rw [OrderedTree.label_node] at heq
                    exact hr_not s (by simp) (heq ▸ s.label_mem_preOrderLabels)⟩⟩
            · rw [extractMax_node_skip r x hskip, extractMaxList_cons]; simp
            · rw [applyTag_insertLeft, insertLeftOf_def, mapChildAt_node_hit _ r
                (fun e he hse ↦ by
                  rw [List.pairwise_append] at hpw
                  exact hpw.2.2 e he s (by simp) hse s.label_mem_preOrderLabels) rfl]; simp
        · have hdd : d.IsDistinctLabels := (OrderedTree.isDistinctLabels_node_iff.mp
            (hcs_d (.node x [d]) (by simp))).2.1 d List.mem_cons_self
          refine ⟨.node r (pre ++ d :: suf), .subdivide d.label, ?_, rfl,
            isDistinctLabels_replace_child hd hdd (fun y hy ↦
              OrderedTree.mem_preOrderLabels_of_mem_children (by simp) hy),
            (by simpa using perm_node_extract_single r x pre [d] suf), ?_,
            (validTag_subdivide_iff _ _).mpr
              ⟨OrderedTree.mem_preOrderLabels_of_mem_children (by simp) d.label_mem_preOrderLabels,
                fun heq ↦ by
                  rw [OrderedTree.label_node] at heq
                  exact hr_not (.node x [d]) (by simp)
                    (OrderedTree.mem_preOrderLabels_of_mem_children (by simp)
                      (heq ▸ d.label_mem_preOrderLabels))⟩⟩
          · rw [extractMax_node_skip r x hskip, extractMaxList_cons]; simp
          · rw [applyTag_subdivide, subdivideAt_def, mapChildAt_node_hit _ r (fun e he hde ↦ by
              rw [List.pairwise_append] at hpw
              exact hpw.2.2 e he (.node x [d]) List.mem_cons_self hde
                (OrderedTree.label_mem_preOrderLabels_of_mem_children (by simp))) rfl]; simp
        · obtain ⟨ppre, a, b, hds_eq⟩ := exists_append_two_of_two_cons d d₂ ds'; rw [hds_eq] at hd ⊢
          have hds_pw := (OrderedTree.isDistinctLabels_node_iff.mp
            ((OrderedTree.isDistinctLabels_node_iff.mp hd).2.1
              (OrderedTree.node x (ppre ++ [a, b])) (by simp))).2.2
          have hne_ab : minDesc a ≠ minDesc b := fun heq ↦ by
            rw [List.pairwise_append] at hds_pw
            exact (List.pairwise_cons.mp hds_pw.2.1).1 b (List.mem_singleton.mpr rfl)
              (minDesc_mem_preOrderLabels a) (heq ▸ minDesc_mem_preOrderLabels b)
          by_cases hlt_ab : minDesc a < minDesc b
          · exact extractMax_split_branch (Or.inl ⟨rfl, rfl, rfl⟩) hlt_ab hd hskip
          · exact extractMax_split_branch (Or.inr ⟨rfl, rfl, rfl⟩)
              (lt_of_le_of_ne (not_lt.mp hlt_ab) hne_ab.symm) hd hskip
      · obtain ⟨c', tag, hex, hcl', hc'_d, hperm_c, happ_c, htag_c⟩ :=
          ih c (by simp) (hcs_d c (by simp)) hxc (Ne.symm hcl)
        have hdisj_c' : ∀ y ∈ c'.preOrderLabels, y ∈ c.preOrderLabels :=
          fun y hy ↦ hperm_c.mem_iff.mp (List.mem_cons_of_mem x hy)
        refine ⟨.node r (pre ++ c' :: suf), tag, by rw [extractMax_node_skip r x hskip,
            extractMaxList_cons, ite_eq_right hcl, hex]; simp, rfl,
          isDistinctLabels_replace_child hd hc'_d hdisj_c', (perm_node_replace_child
            hperm_c.symm).symm, applyTag_lift hd hc'_d hcl' hperm_c happ_c htag_c,
          validTag_lift (fun h ↦ hr_not c (by simp) (hdisj_c' r h)) htag_c⟩

/-! ### 2. Bijection on `PlanarTree` and the $Q_n$ Expansion Theorem -/

/-- Monomial weight
$x^{\mathrm{youngRoot}(T)-1} t^{\mathrm{eld}(T)} y^{\mathrm{impe}(T)}
z^{n - \mathrm{youngRoot}(T) - \mathrm{eld}(T) - \mathrm{impe}(T)}$
attached to a planar tree $T \in \mathcal{O}_{n+1}$. -/
def planarWeight (n : ℕ) (t : OrderedTree ℕ) : MvPolynomial (Fin 4) ℤ :=
  X 0 ^ (youngRoot t - 1) * X 3 ^ eld t * X 1 ^ impe t * X 2 ^ (n - youngRoot t - eld t - impe t)

/-- Definitional characterization of `planarWeight`. -/
theorem planarWeight_def (n : ℕ) (t : OrderedTree ℕ) :
    planarWeight n t = X 0 ^ (youngRoot t - 1) * X 3 ^ eld t * X 1 ^ impe t *
      X 2 ^ (n - youngRoot t - eld t - impe t) := by rfl

/-- Subtype of valid insertion choices (`ExtractTag`) on a planar tree `T : PlanarTree (n + 1)`. -/
abbrev PlanarChoice (n : ℕ) (T : PlanarTree (n + 1)) : Type :=
  { tag : ExtractTag // ValidTag T.1 tag }

/-- Equivalence decomposing `PlanarChoice n T` into the five disjoint insertion sets on `T`. -/
def planarChoiceEquivSum (n : ℕ) (T : PlanarTree (n + 1)) :
    PlanarChoice n T ≃ T.1.vertexFinset ⊕ (T.1.vertexFinset.erase 1) ⊕
      (T.1.vertexFinset.erase 1) ⊕ (impeChildrenSet T.1) ⊕ (impeChildrenSet T.1) where
  toFun
    | ⟨.append p, h⟩ =>
      .inl ⟨p, OrderedTree.mem_vertexFinset_iff.mpr ((validTag_append_iff _ _).mp h)⟩
    | ⟨.insertLeft v, h⟩ =>
      let hv := (validTag_insertLeft_iff _ _).mp h
      .inr (.inl ⟨v, Finset.mem_erase.mpr ⟨T.2.1 ▸ hv.2,
        OrderedTree.mem_vertexFinset_iff.mpr hv.1⟩⟩)
    | ⟨.subdivide v, h⟩ =>
      let hv := (validTag_subdivide_iff _ _).mp h
      .inr (.inr (.inl ⟨v, Finset.mem_erase.mpr ⟨T.2.1 ▸ hv.2,
        OrderedTree.mem_vertexFinset_iff.mpr hv.1⟩⟩))
    | ⟨.splitLeft v, h⟩ => .inr (.inr (.inr (.inl ⟨v, (validTag_splitLeft_iff _ _).mp h⟩)))
    | ⟨.splitRight v, h⟩ => .inr (.inr (.inr (.inr ⟨v, (validTag_splitRight_iff _ _).mp h⟩)))
  invFun
    | .inl ⟨p, h⟩ =>
      ⟨.append p, (validTag_append_iff _ _).mpr (OrderedTree.mem_vertexFinset_iff.mp h)⟩
    | .inr (.inl ⟨v, h⟩) => ⟨.insertLeft v, (validTag_insertLeft_iff _ _).mpr
        ⟨OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_of_mem_erase h),
          T.2.1.symm ▸ (Finset.mem_erase.mp h).1⟩⟩
    | .inr (.inr (.inl ⟨v, h⟩)) => ⟨.subdivide v, (validTag_subdivide_iff _ _).mpr
        ⟨OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_of_mem_erase h),
          T.2.1.symm ▸ (Finset.mem_erase.mp h).1⟩⟩
    | .inr (.inr (.inr (.inl ⟨v, h⟩))) => ⟨.splitLeft v, (validTag_splitLeft_iff _ _).mpr h⟩
    | .inr (.inr (.inr (.inr ⟨v, h⟩))) => ⟨.splitRight v, (validTag_splitRight_iff _ _).mpr h⟩
  left_inv c := by rcases c with ⟨tag, _⟩; cases tag <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Finite-type instance on `PlanarChoice n T` via `planarChoiceEquivSum`. -/
noncomputable instance instFintypePlanarChoice (n : ℕ) (T : PlanarTree (n + 1)) :
    Fintype (PlanarChoice n T) := Fintype.ofEquiv _ (planarChoiceEquivSum n T).symm

private theorem planar_lt_succ_succ {n : ℕ} (T : PlanarTree (n + 1)) :
    ∀ y ∈ T.1.preOrderLabels, y < n + 2 := fun y hy ↦ by
  have h := OrderedTree.mem_vertexFinset_iff.mpr hy; rw [T.2.2.2, Finset.mem_Icc] at h; omega
private theorem planar_root_le_minDesc {n : ℕ} (T : PlanarTree (n + 1)) :
    ∀ c ∈ T.1.children, T.1.label ≤ minDesc c := fun c hc ↦ by
  have hm := OrderedTree.mem_vertexFinset_iff.mpr
    (OrderedTree.mem_preOrderLabels_of_mem_children hc (minDesc_mem_preOrderLabels c))
  rw [T.2.2.2, Finset.mem_Icc] at hm; rw [T.2.1]; exact hm.1
private theorem planarInsert_perm {n : ℕ} (T : PlanarTree (n + 1)) (c : PlanarChoice n T) :
    (applyTag T.1 (n + 2) c.1).preOrderLabels.Perm ((n + 2) :: T.1.preOrderLabels) := by
  rcases c with ⟨tag, htag⟩; have hlt := planar_lt_succ_succ T; cases tag with
  | append p =>
    rw [applyTag_append]
    exact (appendRightAt_spec T.2.2.1 ((validTag_append_iff _ _).mp htag)
      fun y hy ↦ le_of_lt (hlt y hy)).1
  | insertLeft v =>
    have hv := (validTag_insertLeft_iff _ _).mp htag; rw [applyTag_insertLeft]
    exact (insertLeftOf_spec T.2.2.1 hv.1 hv.2 hlt).1
  | subdivide v =>
    have hv := (validTag_subdivide_iff _ _).mp htag; rw [applyTag_subdivide]
    exact (subdivideAt_spec T.2.2.1 hv.1 hv.2 hlt).1
  | splitLeft v =>
    rw [applyTag_splitLeft]
    exact (splitImpeAt_spec T.2.2.1 ((validTag_splitLeft_iff _ _).mp htag) hlt false).1
  | splitRight v =>
    rw [applyTag_splitRight]
    exact (splitImpeAt_spec T.2.2.1 ((validTag_splitRight_iff _ _).mp htag) hlt true).1
private def planarInsertTree {n : ℕ} (T : PlanarTree (n + 1)) (c : PlanarChoice n T) :
    PlanarTree (n + 2) := by
  refine ⟨applyTag T.1 (n + 2) c.1, ?_, (planarInsert_perm T c).nodup_iff.mpr (List.nodup_cons.mpr
      ⟨fun h ↦ Nat.lt_irrefl _ (planar_lt_succ_succ T (n + 2) h), T.2.2.1⟩), ?_⟩
  · rcases c with ⟨tag, htag⟩; have hlt := planar_lt_succ_succ T
    have hnot : ∀ v, v ∉ impeListSet T.1.label T.1.children := fun v ↦ by
      rw [impeListSet_eq_empty_of_forall_le (planar_root_le_minDesc T)]; simp
    cases tag with
    | append _ | insertLeft _ | subdivide _ => simp [T.2.1]
    | splitLeft v =>
      rw [applyTag_splitLeft]
      exact ((splitImpeAt_spec T.2.2.1 ((validTag_splitLeft_iff _ _).mp htag) hlt false).2.2.1
        (hnot v)).1.trans T.2.1
    | splitRight v =>
      rw [applyTag_splitRight]
      exact ((splitImpeAt_spec T.2.2.1 ((validTag_splitRight_iff _ _).mp htag) hlt true).2.2.1
        (hnot v)).1.trans T.2.1
  · ext y; rw [OrderedTree.mem_vertexFinset_iff, (planarInsert_perm T c).mem_iff, List.mem_cons,
      ← OrderedTree.mem_vertexFinset_iff, T.2.2.2, Finset.mem_Icc, Finset.mem_Icc]; omega
private theorem planarTree_extract_vertexFinset {n : ℕ} {T' : PlanarTree (n + 2)}
    {t : OrderedTree ℕ} (hperm : ((n + 2) :: t.preOrderLabels).Perm T'.1.preOrderLabels) :
    t.vertexFinset = Finset.Icc 1 (n + 1) := by
  ext y; rw [OrderedTree.mem_vertexFinset_iff]
  have hnd : (n + 2) ∉ t.preOrderLabels := (List.nodup_cons.mp (hperm.nodup_iff.mpr T'.2.2.1)).1
  have hy_iff : y ∈ t.preOrderLabels ↔ y ∈ T'.1.preOrderLabels ∧ y ≠ n + 2 := by
    rw [← hperm.mem_iff, List.mem_cons]
    exact ⟨fun hy ↦ ⟨Or.inr hy, fun heq ↦ hnd (heq ▸ hy)⟩, fun ⟨hy, hne⟩ ↦ hy.resolve_left hne⟩
  rw [hy_iff, ← OrderedTree.mem_vertexFinset_iff, T'.2.2.2, Finset.mem_Icc, Finset.mem_Icc]; omega
private theorem planarExtractMax_spec {n : ℕ} (T' : PlanarTree (n + 2)) :
    ∃ t tag, extractMax T'.1 (n + 2) = some (t, tag) ∧ t.label = T'.1.label ∧ t.IsDistinctLabels ∧
      ((n + 2) :: t.preOrderLabels).Perm T'.1.preOrderLabels ∧
      applyTag t (n + 2) tag = T'.1 ∧ ValidTag t tag :=
  extractMax_spec T'.2.2.1 (OrderedTree.mem_vertexFinset_iff.mp
    (by rw [T'.2.2.2, Finset.mem_Icc]; omega)) (by rw [T'.2.1]; omega)

/-- Bijection between pairs `(T : PlanarTree (n + 1)) × PlanarChoice n T` and `PlanarTree (n + 2)`
given by inserting/extracting vertex `n + 2`. -/
noncomputable def planarEquivSucc (n : ℕ) :
    ((T : PlanarTree (n + 1)) × PlanarChoice n T) ≃ PlanarTree (n + 2) where
  toFun p := planarInsertTree p.1 p.2
  invFun T' :=
    let h := Classical.choose_spec (Classical.choose_spec (planarExtractMax_spec T'))
    ⟨⟨Classical.choose (planarExtractMax_spec T'), h.2.1.trans T'.2.1, h.2.2.1,
      planarTree_extract_vertexFinset h.2.2.2.1⟩,
     ⟨Classical.choose (Classical.choose_spec (planarExtractMax_spec T')), h.2.2.2.2.2⟩⟩
  left_inv := fun ⟨T, ⟨tag, htag⟩⟩ ↦ by
    dsimp only; have h := Classical.choose_spec (Classical.choose_spec
      (planarExtractMax_spec (planarInsertTree T ⟨tag, htag⟩)))
    have hex := extractMax_applyTag T.2.2.1
      (fun hm ↦ Nat.lt_irrefl _ (planar_lt_succ_succ T (n + 2) hm))
      htag (planar_root_le_minDesc T)
    rcases Prod.mk.inj (Option.some.inj (h.1.symm.trans hex)) with ⟨hT, htag'⟩
    have sigma_eq : ∀ {T₁ T₂ : PlanarTree (n + 1)} {c₁ : PlanarChoice n T₁}
        {c₂ : PlanarChoice n T₂}, T₁.1 = T₂.1 → c₁.1 = c₂.1 →
        (⟨T₁, c₁⟩ : (S : PlanarTree (n + 1)) × PlanarChoice n S) = ⟨T₂, c₂⟩ := by
      rintro T₁ T₂ c₁ c₂ h₁ h₂; obtain rfl : T₁ = T₂ := Subtype.ext h₁
      exact congrArg (Sigma.mk T₁) (Subtype.ext h₂)
    exact sigma_eq hT htag'
  right_inv T' :=
    Subtype.ext (Classical.choose_spec (Classical.choose_spec (planarExtractMax_spec T'))).2.2.2.2.1
@[simp] private theorem coe_planarEquivSucc (n : ℕ)
    (p : (T : PlanarTree (n + 1)) × PlanarChoice n T) :
    (planarEquivSucc n p).1 = (planarInsertTree p.1 p.2).1 := rfl
private theorem planarWeight_step {n : ℕ} {t t' : OrderedTree ℕ} (hy1 : 1 ≤ youngRoot t)
    (hle : youngRoot t + eld t + impe t ≤ n) (dy de di : ℕ) (hdy : dy + de + di ≤ 1)
    (hy' : youngRoot t' = youngRoot t + dy) (he' : eld t' = eld t + de)
    (hi' : impe t' = impe t + di) : planarWeight (n + 1) t' =
    X 0 ^ dy * X 3 ^ de * X 1 ^ di * X 2 ^ (1 - dy - de - di) * planarWeight n t := by
  simp only [planarWeight, hy', he', hi']
  rw [show youngRoot t + dy - 1 = (youngRoot t - 1) + dy by omega,
    show n + 1 - (youngRoot t + dy) - (eld t + de) - (impe t + di) =
      (n - youngRoot t - eld t - impe t) + (1 - dy - de - di) by omega,
    pow_add, pow_add, pow_add, pow_add]; ring
private theorem planarWeight_insertTree {n : ℕ} (hn : 1 ≤ n)
    (T : PlanarTree (n + 1)) (c : PlanarChoice n T) :
    planarWeight (n + 1) (planarInsertTree T c).1 = match c.1 with
      | .append v => (if v = 1 then X 0 else X 2) * planarWeight n T.1
      | .insertLeft _ | .splitRight _ => X 3 * planarWeight n T.1
      | .subdivide _ | .splitLeft _ => X 1 * planarWeight n T.1 := by
  have hy1 := PlanarTree.one_le_youngRoot hn T
  have hle := PlanarTree.youngRoot_add_eld_add_impe_le T; have hlt := planar_lt_succ_succ T
  have hnot : ∀ v, v ∉ impeListSet T.1.label T.1.children := fun v ↦ by
    rw [impeListSet_eq_empty_of_forall_le (planar_root_le_minDesc T)]; simp
  rcases c with ⟨tag, htag⟩; dsimp only [planarInsertTree]; cases tag with
  | append v =>
    rw [applyTag_append]
    have hsp := appendRightAt_spec T.2.2.1 ((validTag_append_iff _ _).mp htag)
      fun y hy ↦ le_of_lt (hlt y hy)
    by_cases hv1 : v = 1
    · subst hv1; simpa using planarWeight_step hy1 hle 1 0 0 (by omega)
        (by simpa [T.2.1] using hsp.2.1) hsp.2.2.1 hsp.2.2.2
    · simpa [hv1] using planarWeight_step hy1 hle 0 0 0 (by omega)
        (by simpa [T.2.1, hv1] using hsp.2.1) hsp.2.2.1 hsp.2.2.2
  | insertLeft v =>
    have hv := (validTag_insertLeft_iff _ _).mp htag; rw [applyTag_insertLeft]
    have hsp := insertLeftOf_spec T.2.2.1 hv.1 hv.2 hlt
    simpa using planarWeight_step hy1 hle 0 1 0 (by omega) hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
  | subdivide v =>
    have hv := (validTag_subdivide_iff _ _).mp htag; rw [applyTag_subdivide]
    have hsp := subdivideAt_spec T.2.2.1 hv.1 hv.2 hlt
    simpa using planarWeight_step hy1 hle 0 0 1 (by omega) hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2
  | splitLeft v =>
    rw [applyTag_splitLeft]
    have hsp := splitImpeAt_spec T.2.2.1 ((validTag_splitLeft_iff _ _).mp htag) hlt false
    simpa using planarWeight_step hy1 hle 0 0 1 (by omega)
      (hsp.2.2.1 (hnot v)).2 hsp.2.2.2.1 hsp.2.2.2.2
  | splitRight v =>
    rw [applyTag_splitRight]
    have hsp := splitImpeAt_spec T.2.2.1 ((validTag_splitRight_iff _ _).mp htag) hlt true
    simpa using planarWeight_step hy1 hle 0 1 0 (by omega)
      (hsp.2.2.1 (hnot v)).2 hsp.2.2.2.1 hsp.2.2.2.2
private theorem pderiv_one_X_pow (i : Fin 4) (hi : i ≠ 1) (k : ℕ) :
    pderiv 1 (X i ^ k : MvPolynomial (Fin 4) ℤ) = 0 := by
  rw [pderiv_pow, pderiv_X_of_ne hi, mul_zero]
private theorem X_mul_pderiv_one_planarWeight (n : ℕ) (t : OrderedTree ℕ) :
    X 1 * pderiv 1 (planarWeight n t) = C (impe t : ℤ) * planarWeight n t := by
  dsimp only [planarWeight]
  rw [pderiv_mul, pderiv_mul, pderiv_mul, pderiv_one_X_pow 0 (by decide),
    pderiv_one_X_pow 3 (by decide), pderiv_one_X_pow 2 (by decide), pderiv_pow, pderiv_X_self]
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, ← smul_eq_C_mul, zsmul_eq_mul]
  cases hc : impe t with
  | zero => simp | succ k => rw [Nat.add_sub_cancel]; push_cast; rw [pow_succ']; ring

private theorem sum_planarChoice_weight {n : ℕ} (hn : 1 ≤ n) (T : PlanarTree (n + 1)) :
    (∑ c : PlanarChoice n T, planarWeight (n + 1) (planarInsertTree T c).1) =
      (X 0 + C (n : ℤ) * X 2 + (X 1 + X 3) * C (n : ℤ)) * planarWeight n T.1 +
        (X 1 + X 3) * X 1 * pderiv 1 (planarWeight n T.1) := by
  rw [Fintype.sum_equiv (planarChoiceEquivSum n T) _ (fun s ↦ match s with
    | .inl v => (if v.1 = 1 then X 0 else X 2) * planarWeight n T.1
    | .inr (.inl _) | .inr (.inr (.inr (.inr _))) => X 3 * planarWeight n T.1
    | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) => X 1 * planarWeight n T.1)
    (fun ⟨tag, _⟩ ↦ by cases tag <;> simp [planarChoiceEquivSum, planarWeight_insertTree hn])]
  let v₁ : T.1.vertexFinset := ⟨1, by rw [T.2.2.2, Finset.mem_Icc]; omega⟩
  have hcard_erase : (Finset.univ.erase v₁).card = n := by rw [Finset.card_erase_of_mem
    (Finset.mem_univ v₁), Finset.card_univ, Fintype.card_coe, T.2.2.2, Nat.card_Icc]; omega
  have happ : (∑ v : T.1.vertexFinset, (if v.1 = 1 then X 0 else X 2) * planarWeight n T.1) =
      (X 0 + C (n : ℤ) * X 2) * planarWeight n T.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
      Finset.sum_congr rfl (g := fun _ ↦ X 2 * planarWeight n T.1) (fun v hv ↦ by
        have hne : v.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        simp [hne]),
      Finset.sum_const, hcard_erase, nsmul_eq_mul,
      show ((n : ℕ) : MvPolynomial (Fin 4) ℤ) = C (n : ℤ) by rw [← map_natCast C]]
    simp only [v₁, ↓reduceIte]; ring
  simp only [Fintype.sum_sum_type, happ, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    show (T.1.vertexFinset.erase 1).card = n by
      rw [Finset.card_erase_of_mem v₁.2, T.2.2.2, Nat.card_Icc]; omega,
    nsmul_eq_mul, card_impeChildrenSet T.2.2.1]
  rw [mul_assoc ((X 1 + X 3) : MvPolynomial (Fin 4) ℤ) (X 1) (pderiv 1 (planarWeight n T.1)),
    X_mul_pderiv_one_planarWeight, show ((n : ℕ) : MvPolynomial (Fin 4) ℤ) = C (n : ℤ) by
      rw [← map_natCast C], show ((impe T.1 : ℕ) : MvPolynomial (Fin 4) ℤ) = C (impe T.1 : ℤ) by
      rw [← map_natCast C]]; ring

private theorem planarTree_two_unique (T : PlanarTree 2) :
    T = ⟨.node 1 [.node 2 []], by decide⟩ := by
  rcases T with ⟨⟨l, cs⟩, hl, hd, hv⟩; rw [OrderedTree.label_node] at hl; subst hl
  have hcard := OrderedTree.card_vertexFinset_of_isDistinctLabels hd
  rw [hv, Nat.card_Icc, OrderedTree.nodeCount_node] at hcard
  rcases cs with _ | ⟨⟨lc, dsc⟩, _ | ⟨c2, _⟩⟩
  · simp at hcard
  · have hdsc : dsc = [] := by cases dsc with
      | nil => rfl | cons e _ => have := e.one_le_nodeCount; simp at hcard; omega
    subst hdsc
    have hmem : lc ∈ Finset.Icc 1 2 := hv ▸ OrderedTree.mem_vertexFinset_iff.mpr
      (OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inr ⟨.node lc [], List.mem_cons_self,
        OrderedTree.label_mem_preOrderLabels _⟩))
    have hne : lc ≠ 1 := fun heq ↦ (OrderedTree.isDistinctLabels_node_iff.mp hd).1
      (.node lc []) List.mem_cons_self (heq ▸ OrderedTree.label_mem_preOrderLabels _)
    have hlc : lc = 2 := by rw [Finset.mem_Icc] at hmem; omega
    subst hlc; rfl
  · have := (OrderedTree.node lc dsc).one_le_nodeCount; have := c2.one_le_nodeCount
    simp only [List.map_cons, List.sum_cons] at hcard; omega

/-- Guo–Zeng combinatorial interpretation of $Q_n(x, y, z, t)$ in terms of planar trees
(`PlanarTree (n + 1)`) for all $n \ge 1$. -/
theorem genRamanujanPoly_eq_sum_planarTree {n : ℕ} (hn : 1 ≤ n) :
    genRamanujanPoly n = ∑ T : PlanarTree (n + 1),
      X 0 ^ (youngRoot T.1 - 1) * X 3 ^ eld T.1 * X 1 ^ impe T.1 *
        X 2 ^ (n - youngRoot T.1 - eld T.1 - impe T.1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [genRamanujanPoly_one]; let t₂ : PlanarTree 2 := ⟨.node 1 [.node 2 []], by decide⟩
    rw [Fintype.sum_eq_single t₂ (fun T hT ↦ absurd (planarTree_two_unique T) hT)]
    have hval : youngRoot t₂.1 = 1 ∧ eld t₂.1 = 0 ∧ impe t₂.1 = 0 := by decide
    simp [hval]
  | succ n hn ih =>
    rw [genRamanujanPoly_succ hn, ih]; simp_rw [← planarWeight_def]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_sigma : (∑ T : PlanarTree (n + 1), ((X 0 + C (n : ℤ) * X 2 + (X 1 + X 3) * C (n : ℤ))
        * planarWeight n T.1 + (X 1 + X 3) * X 1 * pderiv 1 (planarWeight n T.1))) =
        ∑ p : (T : PlanarTree (n + 1)) × PlanarChoice n T,
          planarWeight (n + 1) (planarInsertTree p.1 p.2).1 := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun T _ ↦ (sum_planarChoice_weight hn T).symm
    rw [hsum_sigma]
    exact Fintype.sum_equiv (planarEquivSucc n)
      (fun p ↦ planarWeight (n + 1) (planarInsertTree p.1 p.2).1)
      (fun T' ↦ planarWeight (n + 1) T'.1) (fun p ↦ by rw [← coe_planarEquivSucc])

end Papers.arxiv_1905_02083
end
