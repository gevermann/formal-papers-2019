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

public import Papers.arxiv_1905_02083.PlanarBijectionCore

/-!
# Single-Step Laws and Commutativity for the Planar–Cayley Bijection

This module establishes the full single-step bijective package and pairwise commutativity for the
operations $\zeta_i$ (`zetaAt`) and $\zeta_i^{-1}$ (`zetaInvAt`) from Section 5 of Lucas Randazzo,
*"Arboretum for a generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`), supporting
`Papers/arxiv_1905_02083/PlanarBijection.lean`.

## Main declarations

- `TreeCtx.zetaAt_plug`, `TreeCtx.zetaInvAt_plug`: context congruence for `zetaAt` and `zetaInvAt`.
- `zetaAt_step_package`, `zetaInvAt_step_package`: master single-step invariants for `zetaAt` on
  `youngVerts t ∩ imppVerts t` and `zetaInvAt` on `eldVerts u`, with projection lemmas
  `eld_zetaAt`, `impe_zetaAt`, `zetaInvAt_zetaAt`, `eld_zetaInvAt`, `impe_zetaInvAt`,
  `zetaAt_zetaInvAt`, `PlanarTree.zetaAt`, and `PlanarTree.zetaInvAt`.
- `zetaAt_comm`, `zetaInvAt_comm`: pairwise commutativity of `zetaAt` and `zetaInvAt` on
  distinct-label ordered trees.

## Source correspondence

- `greg.tex` (Section 5, Definition 5.2, lines 456–472,
  `figures/{zetanal,zeta,zeta2}.tex`): single-step properties, reversibility, and commutativity
  $\zeta_i \circ \zeta_j = \zeta_j \circ \zeta_i$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Context Congruence and Single-Step `zetaAt` / `zetaInvAt` Laws -/

section StepLaws

private theorem list_map_eq_self {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private theorem nodup_children_of_pairwise {cs : List (OrderedTree ℕ)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels) :
    cs.Nodup :=
  hpw.imp (S := (· ≠ ·)) fun {a _} h hEq ↦
    h (OrderedTree.label_mem_preOrderLabels a) (hEq ▸ OrderedTree.label_mem_preOrderLabels _)

private theorem youngListVerts_subset_map_label :
    ∀ cs : List (OrderedTree ℕ), youngListVerts cs ⊆ (cs.map OrderedTree.label).toFinset
  | [], _ => by simp
  | c :: cs, x => by
    rw [youngListVerts_cons, Finset.mem_union]; rintro (hx1 | hx2)
    · split_ifs at hx1 <;> simp_all
    · have := youngListVerts_subset_map_label cs hx2; simp_all

private theorem TreeCtx.notMem_lr_of_plug {r : ℕ} {l rgt : List (OrderedTree ℕ)} {m : TreeCtx}
    {s : OrderedTree ℕ} {i : ℕ}
    (hd : (OrderedTree.node r (l ++ m.plug s :: rgt)).IsDistinctLabels)
    (his : i ∈ s.preOrderLabels) (hne : i ≠ s.label) :
    (∀ c ∈ l ++ rgt, i ∉ c.preOrderLabels) ∧ (m.plug s).label ≠ i := by
  obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have him : i ∈ (m.plug s).preOrderLabels := OrderedTree.mem_vertexFinset_iff.mp
    (TreeCtx.mem_vertexFinset_plug m (OrderedTree.mem_vertexFinset_iff.mpr his))
  refine ⟨fun c hc hic ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hc with h1 | h1
    · exact (List.pairwise_append.mp hpw).2.2 c h1 (m.plug s) List.mem_cons_self hic him
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 c h1 him hic
  · cases m with
    | hole => rw [TreeCtx.plug_hole]; exact hne.symm
    | node r' l' m' rgt' =>
      intro hEq; rw [TreeCtx.plug_node, OrderedTree.label_node] at hEq
      have hd_m := hcs_d (.node r' (l' ++ m'.plug s :: rgt')) (by simp)
      exact (OrderedTree.isDistinctLabels_node_iff.mp hd_m).1 (m'.plug s) (by simp)
        (hEq ▸ OrderedTree.mem_vertexFinset_iff.mp (TreeCtx.mem_vertexFinset_plug m'
          (OrderedTree.mem_vertexFinset_iff.mpr his)))

/-- `zetaAt i` descends into the hole of a `TreeCtx` when `i` lies strictly inside `s`. -/
theorem TreeCtx.zetaAt_plug (C : TreeCtx) {s : OrderedTree ℕ} {i : ℕ}
    (hd : (C.plug s).IsDistinctLabels) (his : i ∈ s.preOrderLabels) (hne : i ≠ s.label) :
    zetaAt i (C.plug s) = C.plug (zetaAt i s) := by
  induction C with
  | hole => simp
  | node r l m rgt ih =>
    rw [TreeCtx.plug_node] at hd
    have hcs_d := (OrderedTree.isDistinctLabels_node_iff.mp hd).2.1
    obtain ⟨hi_not_lr, him_ne⟩ := TreeCtx.notMem_lr_of_plug hd his hne
    have hnone_rgt : zetaAtChildList i rgt = none := (zetaAtChildList_eq_none_iff i rgt).mpr
      fun c hc hcl ↦ hi_not_lr c (by simp [hc]) (hcl ▸ c.label_mem_preOrderLabels)
    have hnone : zetaAtChildList i (l ++ m.plug s :: rgt) = none := by
      rw [zetaAtChildList_append_of_notMem i fun c hc hcl ↦
        hi_not_lr c (by simp [hc]) (hcl ▸ c.label_mem_preOrderLabels)]
      cases hm : m.plug s with | node lm csm =>
        have hne_lm : lm ≠ i := fun h ↦ him_ne (hm ▸ h)
        rw [zetaAtChildList_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hne_lm, hnone_rgt]; rfl
    have hmap_l : l.map (zetaAt i) = l := list_map_eq_self fun c hc ↦
      zetaAt_eq_self_of_notMem (hi_not_lr c (by simp [hc]))
    have hmap_r : rgt.map (zetaAt i) = rgt := list_map_eq_self fun c hc ↦
      zetaAt_eq_self_of_notMem (hi_not_lr c (by simp [hc]))
    rw [TreeCtx.plug_node, TreeCtx.plug_node, zetaAt_node, hnone]
    simp only [List.map_append, List.map_cons, hmap_l, hmap_r, ih (hcs_d _ (by simp))]

/-- `zetaInvAt i` descends into the hole of a `TreeCtx` when `i` lies strictly inside `s`. -/
theorem TreeCtx.zetaInvAt_plug (C : TreeCtx) {s : OrderedTree ℕ} {i : ℕ}
    (hd : (C.plug s).IsDistinctLabels) (his : i ∈ s.preOrderLabels) (hne : i ≠ s.label) :
    zetaInvAt i (C.plug s) = C.plug (zetaInvAt i s) := by
  induction C with
  | hole => simp
  | node r l m rgt ih =>
    rw [TreeCtx.plug_node] at hd
    have hcs_d := (OrderedTree.isDistinctLabels_node_iff.mp hd).2.1
    obtain ⟨hi_not_lr, him_ne⟩ := TreeCtx.notMem_lr_of_plug hd his hne
    have hnone_rgt : zetaInvAtChildList i rgt = none := (zetaInvAtChildList_eq_none_iff i rgt).mpr
      fun c hc hcl ↦ hi_not_lr c (by simp [hc]) (hcl ▸ c.label_mem_preOrderLabels)
    have hnone : zetaInvAtChildList i (l ++ m.plug s :: rgt) = none := by
      rw [zetaInvAtChildList_append_of_notMem i fun c hc hcl ↦
        hi_not_lr c (by simp [hc]) (hcl ▸ c.label_mem_preOrderLabels)]
      cases hm : m.plug s with | node lm csm =>
        have hne_lm : lm ≠ i := fun h ↦ him_ne (hm ▸ h)
        rw [zetaInvAtChildList_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hne_lm, hnone_rgt]; rfl
    have hmap_l : l.map (zetaInvAt i) = l := list_map_eq_self fun c hc ↦
      zetaInvAt_eq_self_of_notMem (hi_not_lr c (by simp [hc]))
    have hmap_r : rgt.map (zetaInvAt i) = rgt := list_map_eq_self fun c hc ↦
      zetaInvAt_eq_self_of_notMem (hi_not_lr c (by simp [hc]))
    rw [TreeCtx.plug_node, TreeCtx.plug_node, zetaInvAt_node, hnone]
    simp only [List.map_append, List.map_cons, hmap_l, hmap_r, ih (hcs_d _ (by simp))]

private theorem exists_ctx_of_mem_young_and_impp :
    ∀ {t : OrderedTree ℕ} {i : ℕ}, t.IsDistinctLabels → i ∈ youngVerts t → i ∈ imppVerts t →
      ∃ C : TreeCtx, ∃ (j : ℕ) (jpre jsuf ipre isuf : List (OrderedTree ℕ)) (k : OrderedTree ℕ),
        t = C.plug (.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf)) ∧
        (∀ d ∈ jsuf, minDesc (.node i (ipre ++ k :: isuf)) < minDesc d) ∧
        minDesc k = minDesc (.node i (ipre ++ k :: isuf)) ∧
        minDesc k < i ∧ (∀ e ∈ ipre ++ isuf, minDesc k < minDesc e)
  | .node r cs, i, hd, hiY, hiI => by
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [youngVerts_node, Finset.mem_union, Finset.mem_biUnion] at hiY
    rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hiI
    rcases hiI with hiI_root | ⟨c, hc, hic⟩
    · have hi_r : i = r := by split_ifs at hiI_root <;> simp_all
      subst hi_r
      rcases hiY with h1 | ⟨c, hc, hxc⟩
      · obtain ⟨d, hd_m, hdi⟩ := by simpa [List.mem_toFinset, List.mem_map] using
          youngListVerts_subset_map_label cs h1
        exact absurd (hdi ▸ d.label_mem_preOrderLabels) (hr_not d hd_m)
      · have hc' := List.mem_toFinset.mp hc
        have hsub := Finset.mem_erase.mp (youngVerts_subset_erase_label (hcs_d c hc') hxc)
        exact absurd (OrderedTree.mem_vertexFinset_iff.mp hsub.2) (hr_not c hc')
    have hc' := List.mem_toFinset.mp hc
    have hci : i ∈ c.preOrderLabels := OrderedTree.mem_vertexFinset_iff.mp
      (imppVerts_subset_vertexFinset c hic)
    rcases hiY with hiY_list | ⟨d, hd_m, hid⟩
    · obtain ⟨jpre, c', jsuf, hcs_eq, hcl, hyoung⟩ :=
        (mem_youngListVerts_iff_of_pairwise hpw).mp hiY_list
      have hc'c : c' = c := by
        by_contra hne
        exact hpw.forall (by rw [hcs_eq]; simp) hc' hne
          (hcl ▸ c'.label_mem_preOrderLabels) hci
      subst hc'c
      rcases c' with ⟨cl, ccs⟩; rw [OrderedTree.label_node] at hcl; subst cl
      have hc'_in : OrderedTree.node i ccs ∈ cs := hc'
      have hip : IsImproperParent (.node i ccs) := by
        rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hic
        rcases hic with h1 | ⟨e, he, hie⟩
        · split_ifs at h1 with h
          · exact h
          · simp at h1
        · exact absurd (OrderedTree.mem_vertexFinset_iff.mp (imppVerts_subset_vertexFinset e hie))
            ((OrderedTree.isDistinctLabels_node_iff.mp (hcs_d (.node i ccs) hc'_in)).1 e
              (List.mem_toFinset.mp he))
      obtain ⟨ipre, isuf, k, hccs_eq, hk_min, hk_lt_i, he_lt, _⟩ :=
        exists_splitMinChild_of_isImproperParent (hcs_d (.node i ccs) hc'_in) hip
      have hjsuf_lt : ∀ d ∈ jsuf, minDesc (.node i (ipre ++ k :: isuf)) < minDesc d := by
        intro d hd_j
        have hle := hccs_eq ▸ hyoung d hd_j
        have hpw' := hcs_eq ▸ hpw
        have hdisj : List.Disjoint (OrderedTree.node i (ipre ++ k :: isuf)).preOrderLabels
            d.preOrderLabels := by
          rw [← hccs_eq]
          exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw').2.1).1 d hd_j
        have hne : minDesc (OrderedTree.node i (ipre ++ k :: isuf)) ≠ minDesc d := fun hEq ↦
          hdisj (minDesc_mem_preOrderLabels _) (hEq ▸ minDesc_mem_preOrderLabels d)
        omega
      refine ⟨.hole, r, jpre, jsuf, ipre, isuf, k, ?_, hjsuf_lt, hccs_eq ▸ hk_min, hk_lt_i, he_lt⟩
      simp [hcs_eq, hccs_eq]
    · have hd' := List.mem_toFinset.mp hd_m
      have hdc : d = c := by
        by_contra hne
        exact hpw.forall hd' hc' hne
          (OrderedTree.mem_vertexFinset_iff.mp
            (Finset.mem_of_mem_erase (youngVerts_subset_erase_label (hcs_d d hd') hid))) hci
      subst hdc
      obtain ⟨l, rgt, hcs_eq⟩ := List.append_of_mem hc'
      obtain ⟨C', j, jpre, jsuf, ipre, isuf, k, hc_plug, h1, h2, h3, h4⟩ :=
        exists_ctx_of_mem_young_and_impp (hcs_d d hd') hid hic
      exact ⟨.node r l C' rgt, j, jpre, jsuf, ipre, isuf, k,
        by simp [hcs_eq, hc_plug], h1, h2, h3, h4⟩

private theorem exists_ctx_of_mem_eldVerts :
    ∀ {t : OrderedTree ℕ} {i : ℕ}, t.IsDistinctLabels → i ∈ eldVerts t →
      ∃ C : TreeCtx, ∃ (j : ℕ) (jpre jsuf ipre isuf : List (OrderedTree ℕ)) (k : OrderedTree ℕ),
        t = C.plug (.node j (jpre ++ (.node i isuf :: ipre ++ k :: jsuf))) ∧
        (∀ d ∈ jsuf, minDesc (.node i (ipre ++ k :: isuf)) < minDesc d) ∧
        minDesc k = minDesc (.node i (ipre ++ k :: isuf)) ∧
        minDesc k < i ∧ (∀ e ∈ ipre ++ isuf, minDesc k < minDesc e)
  | .node r cs, i, hd, hiE => by
    obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    rw [eldVerts_node, Finset.mem_union, Finset.mem_biUnion] at hiE
    rcases hiE with hiE_list | ⟨c, hc, hic⟩
    · obtain ⟨jpre, c, jsuf', hcs_eq, hcl, ⟨d₀, hd₀, hlt₀⟩⟩ :=
        (mem_elderListVerts_iff_of_pairwise hpw).mp hiE_list
      rcases c with ⟨cl, isuf⟩; rw [OrderedTree.label_node] at hcl; subst cl
      obtain ⟨ipre, jsuf, k, hjsuf'_eq, hjsuf_le, he_lt_le, hk_lt_c, _⟩ :=
        exists_splitFirstYounger_of_exists_lt ⟨d₀, hd₀, hlt₀⟩
      have hpw' : List.Pairwise (fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels)
          (jpre ++ OrderedTree.node i isuf :: (ipre ++ k :: jsuf)) := by
        rw [hcs_eq, hjsuf'_eq] at hpw; exact hpw
      have hk_lt_i : minDesc k < i := lt_of_lt_of_le hk_lt_c (minDesc_le_label (.node i isuf))
      have hpw_tail := (List.pairwise_append.mp hpw').2.1
      have hdisj_ki : ∀ e ∈ ipre, List.Disjoint k.preOrderLabels e.preOrderLabels := fun e he ↦
        ((List.pairwise_append.mp (List.pairwise_cons.mp hpw_tail).2).2.2 e he k
          List.mem_cons_self).symm
      have he_lt : ∀ e ∈ ipre ++ isuf, minDesc k < minDesc e := by
        intro e he; rcases List.mem_append.mp he with he1 | he2
        · have hne : minDesc k ≠ minDesc e := fun hEq ↦
            hdisj_ki e he1 (minDesc_mem_preOrderLabels k) (hEq ▸ minDesc_mem_preOrderLabels e)
          have := he_lt_le e he1; omega
        · exact lt_of_lt_of_le hk_lt_c (minDesc_le_of_mem_children he2)
      have hk_min : minDesc k = minDesc (.node i (ipre ++ k :: isuf)) := by
        refine (minDesc_eq_iff.mpr ⟨?_, fun x hx ↦ ?_⟩).symm
        · exact OrderedTree.mem_preOrderLabels_node_iff.mpr
            (Or.inr ⟨k, by simp, minDesc_mem_preOrderLabels k⟩)
        · rcases OrderedTree.mem_preOrderLabels_node_iff.mp hx with rfl | ⟨e, he, hxe⟩
          · exact le_of_lt hk_lt_i
          · rcases List.mem_append.mp he with he1 | he2
            · exact le_trans (le_of_lt (he_lt e (by simp [he1])))
                (minDesc_le_of_mem_preOrderLabels hxe)
            · rcases List.mem_cons.mp he2 with rfl | he3
              · exact minDesc_le_of_mem_preOrderLabels hxe
              · exact le_trans (le_of_lt (he_lt e (by simp [he3])))
                  (minDesc_le_of_mem_preOrderLabels hxe)
      have hjsuf_lt : ∀ d ∈ jsuf, minDesc (.node i (ipre ++ k :: isuf)) < minDesc d := by
        intro d hd_j
        have hdisj : List.Disjoint k.preOrderLabels d.preOrderLabels :=
          (List.pairwise_cons.mp (List.pairwise_append.mp
            (List.pairwise_cons.mp hpw_tail).2).2.1).1 d hd_j
        have hne : minDesc k ≠ minDesc d := fun hEq ↦
          hdisj (minDesc_mem_preOrderLabels k) (hEq ▸ minDesc_mem_preOrderLabels d)
        have hle := hjsuf_le d hd_j
        rw [← hk_min]; omega
      refine ⟨.hole, r, jpre, jsuf, ipre, isuf, k, ?_, hjsuf_lt, hk_min, hk_lt_i, he_lt⟩
      simp [hcs_eq, hjsuf'_eq]
    · have hc' := List.mem_toFinset.mp hc
      obtain ⟨l, rgt, hcs_eq⟩ := List.append_of_mem hc'
      obtain ⟨C', j, jpre, jsuf, ipre, isuf, k, hc_plug, h1, h2, h3, h4⟩ :=
        exists_ctx_of_mem_eldVerts (hcs_d c hc') hic
      exact ⟨.node r l C' rgt, j, jpre, jsuf, ipre, isuf, k,
        by simp [hcs_eq, hc_plug], h1, h2, h3, h4⟩

/-- Master single-step invariant package for `zetaAt i t` when `i ∈ youngVerts t ∩ imppVerts t`. -/
theorem zetaAt_step_package {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) :
    (zetaAt i t).label = t.label ∧
    (zetaAt i t).IsDistinctLabels ∧
    (zetaAt i t).vertexFinset = t.vertexFinset ∧
    youngRoot (zetaAt i t) = youngRoot t ∧
    eld (zetaAt i t) = eld t + 1 ∧
    impe (zetaAt i t) + 1 = impe t ∧
    eldVerts (zetaAt i t) = insert i (eldVerts t) ∧
    i ∉ eldVerts t ∧
    youngVerts (zetaAt i t) = (youngVerts t).erase i ∧
    (imppVerts (zetaAt i t)).erase i = (imppVerts t).erase i ∧
    zetaInvAt i (zetaAt i t) = t := by
  obtain ⟨C, j, jpre, jsuf, ipre, isuf, k, ht, hjsuf, hk_min, hk_lt_i, he_lt⟩ :=
    exists_ctx_of_mem_young_and_impp hd hiY hiI
  subst ht
  let A := OrderedTree.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf)
  let B := OrderedTree.node j (jpre ++ (.node i isuf :: ipre ++ k :: jsuf))
  have hdA : A.IsDistinctLabels := C.isDistinctLabels_of_plug hd
  obtain ⟨hlab, hperm, _, hy, held, himpe, hiA, heVA, hniE, hyVA, hiY', himpp, hiIA, hzetaA,
    hzetaInvB⟩ := redex_invariants (j := j) (jpre := jpre) (jsuf := jsuf)
      (ipre := ipre) (isuf := isuf) (k := k) hdA hjsuf hk_min hk_lt_i he_lt
  obtain ⟨hClab, hCperm, hCy, hCeld, hCimpe, _, hCeV, hCniE, hCyV, _, hCim, _⟩ :=
    C.plug_transfer hd hlab hperm hy held himpe hiA heVA hniE hyVA hiY' himpp hiIA
  have hd_B : (C.plug B).IsDistinctLabels := hCperm.nodup_iff.mp hd
  have hi_in_B : i ∈ B.preOrderLabels := by
    rw [OrderedTree.preOrderLabels_node]
    exact List.mem_cons_of_mem _ (by simp)
  have hi_ne_B : i ≠ B.label := fun h ↦ (Finset.mem_erase.mp hiA).1 (h.trans hlab.symm)
  have hzeta_plug : zetaAt i (C.plug A) = C.plug B := by
    rw [C.zetaAt_plug hd (OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_of_mem_erase hiA))
      (Finset.mem_erase.mp hiA).1, hzetaA]
  have hzetaInv_plug : zetaInvAt i (C.plug B) = C.plug A := by
    rw [C.zetaInvAt_plug hd_B hi_in_B hi_ne_B, hzetaInvB]
  rw [hzeta_plug]
  refine ⟨hClab.symm, hd_B, ?_, hCy.symm, hCeld, hCimpe, hCeV, hCniE, hCyV, hCim, hzetaInv_plug⟩
  ext x; simp only [OrderedTree.mem_vertexFinset_iff]; exact hCperm.symm.mem_iff

/-- Master single-step invariant package for `zetaInvAt i u` when `i ∈ eldVerts u`. -/
theorem zetaInvAt_step_package {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) :
    (zetaInvAt i u).label = u.label ∧
    (zetaInvAt i u).IsDistinctLabels ∧
    (zetaInvAt i u).vertexFinset = u.vertexFinset ∧
    youngRoot (zetaInvAt i u) = youngRoot u ∧
    eld (zetaInvAt i u) + 1 = eld u ∧
    impe (zetaInvAt i u) = impe u + 1 ∧
    eldVerts u = insert i (eldVerts (zetaInvAt i u)) ∧
    i ∉ eldVerts (zetaInvAt i u) ∧
    youngVerts (zetaInvAt i u) = insert i (youngVerts u) ∧
    i ∈ youngVerts (zetaInvAt i u) ∧
    i ∈ imppVerts (zetaInvAt i u) ∧
    (imppVerts (zetaInvAt i u)).erase i = (imppVerts u).erase i ∧
    zetaAt i (zetaInvAt i u) = u := by
  obtain ⟨C, j, jpre, jsuf, ipre, isuf, k, hu, hjsuf, hk_min, hk_lt_i, he_lt⟩ :=
    exists_ctx_of_mem_eldVerts hd hiE
  subst hu
  let A := OrderedTree.node j (jpre ++ .node i (ipre ++ k :: isuf) :: jsuf)
  let B := OrderedTree.node j (jpre ++ (.node i isuf :: ipre ++ k :: jsuf))
  have hperm_AB : A.preOrderLabels.Perm B.preOrderLabels := by
    have hp : ((ipre.map OrderedTree.preOrderLabels).flatten ++ k.preOrderLabels ++
          (isuf.map OrderedTree.preOrderLabels).flatten).Perm
        ((isuf.map OrderedTree.preOrderLabels).flatten ++
          ((ipre.map OrderedTree.preOrderLabels).flatten ++ k.preOrderLabels)) :=
      List.perm_append_comm
    simpa [A, B, OrderedTree.preOrderLabels_node, List.append_assoc] using
      List.Perm.cons j (List.Perm.append_left _ (List.Perm.cons i (List.Perm.append_right _ hp)))
  have hperm_plug : (C.plug A).preOrderLabels.Perm (C.plug B).preOrderLabels :=
    C.plug_preOrderLabels_perm hperm_AB
  have hd_CA : (C.plug A).IsDistinctLabels := hperm_plug.symm.nodup_iff.mp hd
  have hdA : A.IsDistinctLabels := C.isDistinctLabels_of_plug hd_CA
  obtain ⟨hlab, hperm, _, hy, held, himpe, hiA, heVA, hniE, hyVA, hiY', himpp, hiIA, hzetaA,
    hzetaInvB⟩ := redex_invariants (j := j) (jpre := jpre) (jsuf := jsuf)
      (ipre := ipre) (isuf := isuf) (k := k) hdA hjsuf hk_min hk_lt_i he_lt
  obtain ⟨hClab, hCperm, hCy, hCeld, hCimpe, _, hCeV, hCniE, hCyV, hCiY, hCim, hCiI⟩ :=
    C.plug_transfer hd_CA hlab hperm hy held himpe hiA heVA hniE hyVA hiY' himpp hiIA
  have hi_in_B : i ∈ B.preOrderLabels := by
    rw [OrderedTree.preOrderLabels_node]; exact List.mem_cons_of_mem _ (by simp)
  have hi_ne_B : i ≠ B.label := fun h ↦ (Finset.mem_erase.mp hiA).1 (h.trans hlab.symm)
  have hzetaInv_plug : zetaInvAt i (C.plug B) = C.plug A := by
    rw [C.zetaInvAt_plug hd hi_in_B hi_ne_B, hzetaInvB]
  have hzeta_plug : zetaAt i (C.plug A) = C.plug B := by
    rw [C.zetaAt_plug hd_CA (OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_of_mem_erase hiA))
      (Finset.mem_erase.mp hiA).1, hzetaA]
  rw [hzetaInv_plug]
  refine ⟨hClab, hd_CA, ?_, hCy, hCeld.symm, hCimpe.symm, hCeV, hCniE, ?_, hCiY, hCiI, hCim.symm,
    hzeta_plug⟩
  · ext x; simp only [OrderedTree.mem_vertexFinset_iff]; exact hCperm.mem_iff
  · rw [hCyV, Finset.insert_erase hCiY]

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `zetaAt i t` has `IsDistinctLabels`. -/
theorem isDistinctLabels_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) : (zetaAt i t).IsDistinctLabels :=
  (zetaAt_step_package hd hiY hiI).2.1

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `zetaAt i t` preserves `vertexFinset`. -/
theorem vertexFinset_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) :
    (zetaAt i t).vertexFinset = t.vertexFinset :=
  (zetaAt_step_package hd hiY hiI).2.2.1

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `zetaAt i t` preserves `youngRoot`. -/
theorem youngRoot_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) : youngRoot (zetaAt i t) = youngRoot t :=
  (zetaAt_step_package hd hiY hiI).2.2.2.1

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `eld (zetaAt i t) = eld t + 1`. -/
theorem eld_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) : eld (zetaAt i t) = eld t + 1 :=
  (zetaAt_step_package hd hiY hiI).2.2.2.2.1

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `impe (zetaAt i t) + 1 = impe t`. -/
theorem impe_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) : impe (zetaAt i t) + 1 = impe t :=
  (zetaAt_step_package hd hiY hiI).2.2.2.2.2.1

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `eldVerts (zetaAt i t) = insert i (eldVerts t)`. -/
theorem eldVerts_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) :
    eldVerts (zetaAt i t) = insert i (eldVerts t) :=
  (zetaAt_step_package hd hiY hiI).2.2.2.2.2.2.1

/-- When `i ∈ youngVerts t ∩ imppVerts t`, `youngVerts (zetaAt i t) = (youngVerts t).erase i`. -/
theorem youngVerts_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) :
    youngVerts (zetaAt i t) = (youngVerts t).erase i :=
  (zetaAt_step_package hd hiY hiI).2.2.2.2.2.2.2.2.1

/-- Away from `i`, `zetaAt i t` preserves `imppVerts`. -/
theorem erase_imppVerts_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) :
    (imppVerts (zetaAt i t)).erase i = (imppVerts t).erase i :=
  (zetaAt_step_package hd hiY hiI).2.2.2.2.2.2.2.2.2.1

/-- Left inverse: `zetaInvAt i (zetaAt i t) = t` for `i ∈ youngVerts t ∩ imppVerts t`. -/
theorem zetaInvAt_zetaAt {t : OrderedTree ℕ} {i : ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) : zetaInvAt i (zetaAt i t) = t :=
  (zetaAt_step_package hd hiY hiI).2.2.2.2.2.2.2.2.2.2

/-- When `i ∈ eldVerts u`, `zetaInvAt i u` has `IsDistinctLabels`. -/
theorem isDistinctLabels_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : (zetaInvAt i u).IsDistinctLabels :=
  (zetaInvAt_step_package hd hiE).2.1

/-- When `i ∈ eldVerts u`, `zetaInvAt i u` preserves `vertexFinset`. -/
theorem vertexFinset_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : (zetaInvAt i u).vertexFinset = u.vertexFinset :=
  (zetaInvAt_step_package hd hiE).2.2.1

/-- When `i ∈ eldVerts u`, `zetaInvAt i u` preserves `youngRoot`. -/
theorem youngRoot_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : youngRoot (zetaInvAt i u) = youngRoot u :=
  (zetaInvAt_step_package hd hiE).2.2.2.1

/-- When `i ∈ eldVerts u`, `eld (zetaInvAt i u) + 1 = eld u`. -/
theorem eld_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : eld (zetaInvAt i u) + 1 = eld u :=
  (zetaInvAt_step_package hd hiE).2.2.2.2.1

/-- When `i ∈ eldVerts u`, `impe (zetaInvAt i u) = impe u + 1`. -/
theorem impe_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : impe (zetaInvAt i u) = impe u + 1 :=
  (zetaInvAt_step_package hd hiE).2.2.2.2.2.1

/-- When `i ∈ eldVerts u`, `eldVerts (zetaInvAt i u) = (eldVerts u).erase i`. -/
theorem eldVerts_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : eldVerts (zetaInvAt i u) = (eldVerts u).erase i := by
  have hst := zetaInvAt_step_package hd hiE
  rw [hst.2.2.2.2.2.2.1, Finset.erase_insert hst.2.2.2.2.2.2.2.1]

/-- When `i ∈ eldVerts u`, `youngVerts (zetaInvAt i u) = insert i (youngVerts u)`. -/
theorem youngVerts_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : youngVerts (zetaInvAt i u) = insert i (youngVerts u) :=
  (zetaInvAt_step_package hd hiE).2.2.2.2.2.2.2.2.1

/-- Away from `i`, `zetaInvAt i u` preserves `imppVerts`. -/
theorem erase_imppVerts_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : (imppVerts (zetaInvAt i u)).erase i = (imppVerts u).erase i :=
  (zetaInvAt_step_package hd hiE).2.2.2.2.2.2.2.2.2.2.2.1

/-- Right inverse: `zetaAt i (zetaInvAt i u) = u` for `i ∈ eldVerts u`. -/
theorem zetaAt_zetaInvAt {u : OrderedTree ℕ} {i : ℕ} (hd : u.IsDistinctLabels)
    (hiE : i ∈ eldVerts u) : zetaAt i (zetaInvAt i u) = u :=
  (zetaInvAt_step_package hd hiE).2.2.2.2.2.2.2.2.2.2.2.2

/-- Applying `zetaAt i` to a `PlanarTree n` yields a `PlanarTree n` preserving `1` as root. -/
def PlanarTree.zetaAt {n : ℕ} (i : ℕ) (t : PlanarTree n)
    (hiY : i ∈ youngVerts t.1) (hiI : i ∈ imppVerts t.1) : PlanarTree n :=
  ⟨Papers.arxiv_1905_02083.zetaAt i t.1,
    by rw [label_zetaAt, t.2.1],
    isDistinctLabels_zetaAt t.2.2.1 hiY hiI,
    by rw [vertexFinset_zetaAt t.2.2.1 hiY hiI, t.2.2.2]⟩

/-- Applying `zetaInvAt i` to a `PlanarTree n` yields a `PlanarTree n` preserving `1` as root. -/
def PlanarTree.zetaInvAt {n : ℕ} (i : ℕ) (u : PlanarTree n) (hiE : i ∈ eldVerts u.1) :
    PlanarTree n :=
  ⟨Papers.arxiv_1905_02083.zetaInvAt i u.1,
    by rw [label_zetaInvAt, u.2.1],
    isDistinctLabels_zetaInvAt u.2.2.1 hiE,
    by rw [vertexFinset_zetaInvAt u.2.2.1 hiE, u.2.2.2]⟩

end StepLaws

/-! ### 2. Pairwise Commutativity of `zetaAt` and `zetaInvAt` -/

section Commutativity

private theorem perm_of_splitMinChild {m : ℕ} :
    ∀ {cs pre suf : List (OrderedTree ℕ)} {k : OrderedTree ℕ},
      splitMinChild m cs = some (pre, k, suf) → cs = pre ++ k :: suf ∧ minDesc k = m
  | [], _, _, _, h => by simp at h
  | c :: cs, pre, suf, k, h => by
    rw [splitMinChild_cons] at h; split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, hc⟩
    · cases hs : splitMinChild m cs with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨pre', k', suf'⟩
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have ih := perm_of_splitMinChild hs; exact ⟨by simp [ih.1], ih.2⟩

private theorem zetaAtChildList_eq_none_or_some_of_notMem_inter {r i : ℕ} :
    ∀ {cs : List (OrderedTree ℕ)}, (OrderedTree.node r cs).IsDistinctLabels →
      (i ∉ youngListVerts cs ∨ i ∉ cs.toFinset.biUnion imppVerts) →
      zetaAtChildList i cs = none ∨ zetaAtChildList i cs = some cs
  | [], _, _ => Or.inl (by simp)
  | .node l csl :: rest, hd, hnot => by
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    have hrest_d : (OrderedTree.node r rest).IsDistinctLabels :=
      OrderedTree.isDistinctLabels_node_iff.mpr
        ⟨fun c hc ↦ hr_not c (List.mem_cons_of_mem _ hc),
         fun c hc ↦ hcs_d c (List.mem_cons_of_mem _ hc),
         (List.pairwise_cons.mp hpw).2⟩
    have hl_d := hcs_d (.node l csl) List.mem_cons_self
    rw [zetaAtChildList_cons]
    by_cases hli : l = i
    · subst hli
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hy : ∀ d ∈ rest, minDesc (.node l csl) ≤ minDesc d
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
        cases hsp : splitMinChild (minDesc (.node l csl)) csl with
        | none => exact Or.inr rfl
        | some p =>
          rcases p with ⟨pre, k, suf⟩
          obtain ⟨hcsl_eq, hk_min⟩ := perm_of_splitMinChild hsp
          exfalso
          have hmemY : l ∈ youngListVerts (.node l csl :: rest) := by
            rw [youngListVerts_cons, OrderedTree.label_node,
              ite_eq_left_iff.mpr fun h ↦ absurd hy h]; simp
          have hne_min : minDesc (.node l csl) ≠ l := fun hEq ↦ by
            have hdisj := (OrderedTree.isDistinctLabels_node_iff.mp hl_d).1 k
              (by rw [hcsl_eq]; simp)
            exact hdisj (hEq ▸ hk_min ▸ minDesc_mem_preOrderLabels k)
          have hip : IsImproperParent (.node l csl) :=
            (isImproperParent_iff (.node l csl)).mpr hne_min
          have hmemI : l ∈ (.node l csl :: rest).toFinset.biUnion imppVerts := by
            rw [Finset.mem_biUnion]; refine ⟨.node l csl, by simp, ?_⟩
            rw [imppVerts_node, Finset.mem_union]; apply Or.inl
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hip h, Finset.mem_singleton]
          rcases hnot with h1 | h2
          exacts [h1 hmemY, h2 hmemI]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]; exact Or.inr rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hli]
      have hnot_rest : i ∉ youngListVerts rest ∨ i ∉ rest.toFinset.biUnion imppVerts := by
        rcases hnot with h1 | h2
        · exact Or.inl fun hmem ↦ h1 (by
            rw [youngListVerts_cons]; exact Finset.mem_union_right _ hmem)
        · exact Or.inr fun hmem ↦ h2 (by
            rw [List.toFinset_cons, Finset.biUnion_insert]; exact Finset.mem_union_right _ hmem)
      rcases zetaAtChildList_eq_none_or_some_of_notMem_inter hrest_d hnot_rest with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])

/-- When `i ∉ youngVerts t ∩ imppVerts t` on a distinct-label tree `t`, `zetaAt i t = t`. -/
theorem zetaAt_eq_self_of_notMem_inter {i : ℕ} :
    ∀ {t : OrderedTree ℕ}, t.IsDistinctLabels → (i ∉ youngVerts t ∨ i ∉ imppVerts t) →
      zetaAt i t = t
  | .node r cs, hd, hnot => by
    obtain ⟨_, hcs_d, _⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    have hnot_cs : i ∉ youngListVerts cs ∨ i ∉ cs.toFinset.biUnion imppVerts := by
      rcases hnot with h1 | h2
      · exact Or.inl fun hmem ↦ h1 (by rw [youngVerts_node]; exact Finset.mem_union_left _ hmem)
      · exact Or.inr fun hmem ↦ h2 (by rw [imppVerts_node]; exact Finset.mem_union_right _ hmem)
    rcases zetaAtChildList_eq_none_or_some_of_notMem_inter hd hnot_cs with hnone | hsome
    · rw [zetaAt_node, hnone]; dsimp only; congr 1
      refine list_map_eq_self fun c hc ↦ zetaAt_eq_self_of_notMem_inter (hcs_d c hc) ?_
      rcases hnot with h1 | h2
      · exact Or.inl fun hmem ↦ h1 (by
          rw [youngVerts_node, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨c, List.mem_toFinset.mpr hc, hmem⟩)
      · exact Or.inr fun hmem ↦ h2 (by
          rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨c, List.mem_toFinset.mpr hc, hmem⟩)
    · rw [zetaAt_node, hsome]

private theorem zetaInvAtChildList_eq_none_or_some_of_notMem_elderListVerts {i : ℕ} :
    ∀ {cs : List (OrderedTree ℕ)}, i ∉ elderListVerts cs →
      zetaInvAtChildList i cs = none ∨ zetaInvAtChildList i cs = some cs
  | [], _ => Or.inl (by simp)
  | .node l cs_i :: rest, hnot => by
    rw [zetaInvAtChildList_cons]
    by_cases hli : l = i
    · subst hli; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hno : ¬ ∃ d ∈ rest, minDesc d < minDesc (.node l cs_i) := fun hex ↦
        hnot (by rw [elderListVerts_cons, OrderedTree.label_node,
          ite_eq_left_iff.mpr fun h ↦ absurd hex h]; simp)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno]; exact Or.inr rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hli]
      have hnot_rest : i ∉ elderListVerts rest := fun hmem ↦
        hnot (by rw [elderListVerts_cons]; exact Finset.mem_union_right _ hmem)
      rcases zetaInvAtChildList_eq_none_or_some_of_notMem_elderListVerts hnot_rest with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])

/-- When `i ∉ eldVerts u`, `zetaInvAt i u = u`. -/
theorem zetaInvAt_eq_self_of_notMem_eld {i : ℕ} :
    ∀ {u : OrderedTree ℕ}, i ∉ eldVerts u → zetaInvAt i u = u
  | .node r cs, hnot => by
    have hnot_e : i ∉ elderListVerts cs := fun h ↦
      hnot (by rw [eldVerts_node]; exact Finset.mem_union_left _ h)
    rcases zetaInvAtChildList_eq_none_or_some_of_notMem_elderListVerts hnot_e with hnone | hsome
    · rw [zetaInvAt_node, hnone]; dsimp only; congr 1
      refine list_map_eq_self fun c hc ↦ zetaInvAt_eq_self_of_notMem_eld fun hmem ↦ hnot ?_
      rw [eldVerts_node, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨c, List.mem_toFinset.mpr hc, hmem⟩
    · rw [zetaInvAt_node, hsome]

private theorem minDesc_zetaAt_eq {i : ℕ} {t : OrderedTree ℕ} (hd : t.IsDistinctLabels)
    (hiY : i ∈ youngVerts t) (hiI : i ∈ imppVerts t) :
    minDesc (zetaAt i t) = minDesc t := by
  have hv := vertexFinset_zetaAt hd hiY hiI
  have hm : ∀ x, x ∈ (zetaAt i t).preOrderLabels ↔ x ∈ t.preOrderLabels := fun x ↦ by
    rw [← OrderedTree.mem_vertexFinset_iff, ← OrderedTree.mem_vertexFinset_iff, hv]
  exact (minDesc_eq_iff.mpr ⟨(hm _).mp (minDesc_mem_preOrderLabels _),
    fun _ hx ↦ minDesc_le_of_mem_preOrderLabels ((hm _).mpr hx)⟩).symm

private theorem minDesc_zetaAt_eq_of_distinct {i : ℕ} {t : OrderedTree ℕ}
    (hd : t.IsDistinctLabels) : minDesc (zetaAt i t) = minDesc t := by
  by_cases h : i ∈ youngVerts t ∧ i ∈ imppVerts t
  · exact minDesc_zetaAt_eq hd h.1 h.2
  · rw [zetaAt_eq_self_of_notMem_inter hd (not_and_or.mp h)]

private theorem list_split_two_eq {α : Type*} {p₁ s₁ p₂ s₂ : List α} {x y : α}
    (h1 : p₁ ++ x :: s₁ = p₂ ++ y :: s₂) :
    (∃ mid, p₂ = p₁ ++ x :: mid ∧ s₁ = mid ++ y :: s₂) ∨
    (p₁ = p₂ ∧ x = y ∧ s₁ = s₂) ∨
    (∃ mid, p₁ = p₂ ++ y :: mid ∧ s₂ = mid ++ x :: s₁) := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at h1; exact Or.inr (Or.inl ⟨rfl, h1⟩)
    | cons z p₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
      exact Or.inl ⟨p₂', by rw [h1.1]; rfl, h1.2⟩
  | cons z p₁' ih =>
    cases p₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
      exact Or.inr (Or.inr ⟨p₁', by rw [h1.1]; rfl, h1.2.symm⟩)
    | cons w p₂' =>
      simp only [List.cons_append, List.cons.injEq] at h1
      rcases ih h1.2 with ⟨mid, hm1, hm2⟩ | ⟨rfl, rfl, rfl⟩ | ⟨mid, hm1, hm2⟩
      · exact Or.inl ⟨mid, by rw [h1.1, hm1]; rfl, hm2⟩
      · exact Or.inr (Or.inl ⟨by rw [h1.1], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨mid, by rw [h1.1, hm1]; rfl, hm2⟩)

private theorem list_split_two_distinct_eq {α : Type*} {p₁ s₁ p₂ s₂ : List α} {x y : α}
    (hne : x ≠ y) (h1 : p₁ ++ x :: s₁ = p₂ ++ y :: s₂) :
    (∃ mid, p₂ = p₁ ++ x :: mid ∧ s₁ = mid ++ y :: s₂) ∨
    (∃ mid, p₁ = p₂ ++ y :: mid ∧ s₂ = mid ++ x :: s₁) := by
  rcases list_split_two_eq h1 with h | ⟨_, rfl, _⟩ | h
  · exact Or.inl h
  · exact absurd rfl hne
  · exact Or.inr h

private theorem zetaAt_comm_top_top_ordered {r a b : ℕ}
    {pre mid suf ipa isa ipb isb : List (OrderedTree ℕ)} {ka kb : OrderedTree ℕ}
    (hab : a ≠ b)
    (hd : (OrderedTree.node r (pre ++ .node a (ipa ++ ka :: isa) :: mid ++
      .node b (ipb ++ kb :: isb) :: suf)).IsDistinctLabels)
    (hsa_lt : ∀ d ∈ mid ++ .node b (ipb ++ kb :: isb) :: suf,
      minDesc (.node a (ipa ++ ka :: isa)) < minDesc d)
    (hsb_lt : ∀ d ∈ suf, minDesc (.node b (ipb ++ kb :: isb)) < minDesc d)
    (hka_min : minDesc ka = minDesc (.node a (ipa ++ ka :: isa)))
    (hkb_min : minDesc kb = minDesc (.node b (ipb ++ kb :: isb)))
    (hea_lt : ∀ e ∈ ipa ++ isa, minDesc ka < minDesc e)
    (heb_lt : ∀ e ∈ ipb ++ isb, minDesc kb < minDesc e) :
    let t := OrderedTree.node r (pre ++ .node a (ipa ++ ka :: isa) :: mid ++
      .node b (ipb ++ kb :: isb) :: suf)
    zetaAt a (zetaAt b t) = zetaAt b (zetaAt a t) := by
  intro t
  obtain ⟨_, _, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hpw1 := (List.pairwise_append.mp hpw).1
  have hpw12 := (List.pairwise_append.mp hpw).2.2
  have hnot_a_pre : ∀ c ∈ pre, c.label ≠ a := fun c hc hEq ↦
    (List.pairwise_append.mp hpw1).2.2 c hc (.node a (ipa ++ ka :: isa)) List.mem_cons_self
      (hEq ▸ c.label_mem_preOrderLabels) (OrderedTree.label_mem_preOrderLabels _)
  have hnot_b_pre : ∀ c ∈ pre, c.label ≠ b := fun c hc hEq ↦
    hpw12 c (List.mem_append_left _ hc) (.node b (ipb ++ kb :: isb)) List.mem_cons_self
      (hEq ▸ c.label_mem_preOrderLabels) (OrderedTree.label_mem_preOrderLabels _)
  have hnot_b_mid : ∀ c ∈ mid, c.label ≠ b := fun c hc hEq ↦
    hpw12 c (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
      (.node b (ipb ++ kb :: isb)) List.mem_cons_self
      (hEq ▸ c.label_mem_preOrderLabels) (OrderedTree.label_mem_preOrderLabels _)
  have hnot_b_a : ∀ c ∈ ipa ++ ka :: isa, c.label ≠ b := fun c hc hEq ↦
    hpw12 (.node a (ipa ++ ka :: isa)) (List.mem_append_right _ List.mem_cons_self)
      (.node b (ipb ++ kb :: isb)) List.mem_cons_self
      (OrderedTree.mem_preOrderLabels_of_mem_children hc (hEq ▸ c.label_mem_preOrderLabels))
      (OrderedTree.label_mem_preOrderLabels _)
  have hsp_a : splitMinChild (minDesc (.node a (ipa ++ ka :: isa))) (ipa ++ ka :: isa) =
      some (ipa, ka, isa) :=
    splitMinChild_of_mem hka_min fun d hd' ↦ ne_of_gt (hka_min ▸ hea_lt d (by simp [hd']))
  have hsp_b : splitMinChild (minDesc (.node b (ipb ++ kb :: isb))) (ipb ++ kb :: isb) =
      some (ipb, kb, isb) :=
    splitMinChild_of_mem hkb_min fun d hd' ↦ ne_of_gt (hkb_min ▸ heb_lt d (by simp [hd']))
  have hza : zetaAt a t = OrderedTree.node r (pre ++ .node a isa :: ipa ++ ka :: mid ++
      .node b (ipb ++ kb :: isb) :: suf) := by
    dsimp only [t]
    have hrw : pre ++ .node a (ipa ++ ka :: isa) :: mid ++ .node b (ipb ++ kb :: isb) :: suf =
        pre ++ .node a (ipa ++ ka :: isa) :: (mid ++ .node b (ipb ++ kb :: isb) :: suf) := by
      simp [List.append_assoc]
    rw [zetaAt_node, hrw, zetaAtChildList_append_of_notMem a hnot_a_pre, zetaAtChildList_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd' ↦ le_of_lt (hsa_lt d hd')) h, hsp_a]
    simp [List.append_assoc]
  have hzb : zetaAt b t = OrderedTree.node r (pre ++ .node a (ipa ++ ka :: isa) :: mid ++
      .node b isb :: ipb ++ kb :: suf) := by
    dsimp only [t]
    have hpre_mid : ∀ c ∈ pre ++ .node a (ipa ++ ka :: isa) :: mid, c.label ≠ b := by
      intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hnot_b_pre c h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hab
        · exact hnot_b_mid c h3
    rw [zetaAt_node, zetaAtChildList_append_of_notMem b hpre_mid, zetaAtChildList_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd' ↦ le_of_lt (hsb_lt d hd')) h, hsp_b]
    simp [List.append_assoc]
  have hy_a_in_b : ∀ d ∈ mid ++ (.node b isb :: ipb ++ kb :: suf),
      minDesc (.node a (ipa ++ ka :: isa)) ≤ minDesc d := by
    intro d hd_m
    rcases List.mem_append.mp hd_m with h1 | h2
    · exact le_of_lt (hsa_lt d (by simp [h1]))
    · simp only [List.mem_append, List.mem_cons] at h2
      rcases h2 with (rfl | h4) | h5 | h6
      · refine le_trans (le_of_lt (hsa_lt (.node b (ipb ++ kb :: isb)) (by simp))) ?_
        refine minDesc_le_of_mem_preOrderLabels ?_
        rcases OrderedTree.mem_preOrderLabels_node_iff.mp
            (minDesc_mem_preOrderLabels (.node b isb)) with hmin_b | ⟨e, he, hxe⟩
        · rw [hmin_b]; exact OrderedTree.label_mem_preOrderLabels _
        · exact OrderedTree.mem_preOrderLabels_of_mem_children (by simp [he]) hxe
      · exact le_trans (le_of_lt (hsa_lt (.node b (ipb ++ kb :: isb)) (by simp)))
          (minDesc_le_of_mem_children (by simp [h4]))
      · rw [h5]
        exact le_trans (le_of_lt (hsa_lt (.node b (ipb ++ kb :: isb)) (by simp)))
          (minDesc_le_of_mem_children (by simp))
      · exact le_of_lt (hsa_lt d (by simp [h6]))
  have hzba : zetaAt b (zetaAt a t) = OrderedTree.node r (pre ++ .node a isa :: ipa ++ ka :: mid ++
      .node b isb :: ipb ++ kb :: suf) := by
    rw [hza]
    have hpre_mid' : ∀ c ∈ pre ++ .node a isa :: ipa ++ ka :: mid, c.label ≠ b := by
      intro c hc; simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with ((h1 | rfl | h4) | h5 | h6)
      · exact hnot_b_pre c h1
      · exact hab
      · exact hnot_b_a c (by simp [h4])
      · subst h5; exact hnot_b_a c (by simp)
      · exact hnot_b_mid c h6
    rw [zetaAt_node, zetaAtChildList_append_of_notMem b hpre_mid', zetaAtChildList_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd' ↦ le_of_lt (hsb_lt d hd')) h, hsp_b]
    simp [List.append_assoc]
  have hzab : zetaAt a (zetaAt b t) = OrderedTree.node r (pre ++ .node a isa :: ipa ++ ka :: mid ++
      .node b isb :: ipb ++ kb :: suf) := by
    have hrw : pre ++ .node a (ipa ++ ka :: isa) :: mid ++ .node b isb :: ipb ++ kb :: suf =
        pre ++ .node a (ipa ++ ka :: isa) :: (mid ++ (.node b isb :: ipb ++ kb :: suf)) := by
      simp [List.append_assoc]
    rw [hzb, zetaAt_node, hrw, zetaAtChildList_append_of_notMem a hnot_a_pre, zetaAtChildList_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd hy_a_in_b h, hsp_a]
    simp [List.append_assoc]
  rw [hzab, hzba]

private theorem zetaAt_comm_top_deep {r a b : ℕ}
    {pre ipa isa suf : List (OrderedTree ℕ)} {ka : OrderedTree ℕ}
    (hab : a ≠ b)
    (hd : (OrderedTree.node r (pre ++ .node a (ipa ++ ka :: isa) :: suf)).IsDistinctLabels)
    (hsa_lt : ∀ d ∈ suf, minDesc (.node a (ipa ++ ka :: isa)) < minDesc d)
    (hka_min : minDesc ka = minDesc (.node a (ipa ++ ka :: isa)))
    (hka_lt : minDesc ka < a)
    (hea_lt : ∀ e ∈ ipa ++ isa, minDesc ka < minDesc e)
    {cb : OrderedTree ℕ} (hcb : cb ∈ pre ++ .node a (ipa ++ ka :: isa) :: suf)
    (hbY_c : b ∈ youngVerts cb) (hbI_c : b ∈ imppVerts cb)
    (hb_other : ∀ d ∈ pre ++ .node a (ipa ++ ka :: isa) :: suf, d ≠ cb → b ∉ d.preOrderLabels)
    (hcb_ne : cb.label ≠ b) :
    let t := OrderedTree.node r (pre ++ .node a (ipa ++ ka :: isa) :: suf)
    zetaAt a (zetaAt b t) = zetaAt b (zetaAt a t) := by
  intro t
  obtain ⟨_, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
  have hnot_a_pre : ∀ c ∈ pre, c.label ≠ a := fun c hc hEq ↦
    (List.pairwise_append.mp hpw).2.2 c hc (.node a (ipa ++ ka :: isa)) List.mem_cons_self
      (hEq ▸ c.label_mem_preOrderLabels) (OrderedTree.label_mem_preOrderLabels _)
  have hsp_a : splitMinChild (minDesc (.node a (ipa ++ ka :: isa))) (ipa ++ ka :: isa) =
      some (ipa, ka, isa) :=
    splitMinChild_of_mem hka_min fun d hd' ↦ ne_of_gt (hka_min ▸ hea_lt d (by simp [hd']))
  have hza : zetaAt a t = OrderedTree.node r (pre ++ .node a isa :: ipa ++ ka :: suf) := by
    dsimp only [t]; rw [zetaAt_node, zetaAtChildList_append_of_notMem a hnot_a_pre,
      zetaAtChildList_cons, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (fun d hd' ↦ le_of_lt (hsa_lt d hd')) h, hsp_a]
    simp [List.append_assoc]
  have hnone_b : zetaAtChildList b (pre ++ .node a (ipa ++ ka :: isa) :: suf) = none := by
    rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
    by_cases hcc : c = cb
    · subst hcc; exact hcb_ne hEq
    · exact hb_other c hc hcc (hEq ▸ c.label_mem_preOrderLabels)
  have hzb : zetaAt b t = OrderedTree.node r ((pre ++ .node a (ipa ++ ka :: isa) :: suf).map
      (zetaAt b)) := by
    dsimp only [t]; rw [zetaAt_node, hnone_b]
  have hstep_b : (zetaAt b cb).label = cb.label ∧
      (zetaAt b cb).IsDistinctLabels ∧
      (zetaAt b cb).vertexFinset = cb.vertexFinset ∧
      minDesc (zetaAt b cb) = minDesc cb := by
    have hst := zetaAt_step_package (hcs_d cb hcb) hbY_c hbI_c
    exact ⟨hst.1, hst.2.1, hst.2.2.1, minDesc_zetaAt_eq (hcs_d cb hcb) hbY_c hbI_c⟩
  have hnodup_cs := nodup_children_of_pairwise hpw
  rcases List.mem_append.mp hcb with hcb_pre | hcb_tail
  · obtain ⟨pre1, pre2, hpre_eq⟩ := List.append_of_mem hcb_pre
    have hnd_pre : (pre1 ++ cb :: pre2).Nodup := hpre_eq ▸ (List.nodup_append.mp hnodup_cs).1
    have hdisj_pre_tail := (List.nodup_append.mp hnodup_cs).2.2
    have hcb_not_suf : cb ∉ suf := fun h ↦
      hdisj_pre_tail cb hcb_pre cb (List.mem_cons_of_mem _ h) rfl
    have hcb_not_a : cb ≠ .node a (ipa ++ ka :: isa) := fun h ↦
      hdisj_pre_tail cb hcb_pre _ List.mem_cons_self h
    have hb_not_a : b ∉ (OrderedTree.node a (ipa ++ ka :: isa)).preOrderLabels :=
      hb_other _ (by simp) hcb_not_a.symm
    have h1 : cb ∉ pre1 := fun h ↦
      (List.nodup_append.mp hnd_pre).2.2 cb h cb List.mem_cons_self rfl
    have h2 : cb ∉ pre2 := (List.nodup_cons.mp (List.nodup_append.mp hnd_pre).2.1).1
    have hmap_pre : pre.map (zetaAt b) = pre1 ++ zetaAt b cb :: pre2 := by
      rw [hpre_eq]
      simp only [List.map_append, List.map_cons,
        list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
          (hb_other d (by rw [hpre_eq]; simp [hd']) fun h ↦ h1 (h ▸ hd')),
        list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
          (hb_other d (by rw [hpre_eq]; simp [hd']) fun h ↦ h2 (h ▸ hd'))]
    have hmap_suf : suf.map (zetaAt b) = suf :=
      list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
        (hb_other d (by simp [hd']) fun h ↦ hcb_not_suf (h ▸ hd'))
    have hnot_a_pre' : ∀ c ∈ pre1 ++ zetaAt b cb :: pre2, c.label ≠ a := by
      intro c hc hEq
      have : c ∈ pre.map (zetaAt b) := hmap_pre ▸ hc
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp this
      rw [label_zetaAt] at hEq; exact hnot_a_pre d hd' hEq
    have hsuf_lt' : ∀ d ∈ suf, minDesc (.node a (ipa ++ ka :: isa)) ≤ minDesc d :=
      fun d hd' ↦ le_of_lt (hsa_lt d hd')
    rw [hzb, hza]
    simp only [List.map_append, List.map_cons, hmap_pre, hmap_suf,
      zetaAt_eq_self_of_notMem hb_not_a]
    rw [zetaAt_node, zetaAtChildList_append_of_notMem a hnot_a_pre', zetaAtChildList_cons,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd hsuf_lt' h, hsp_a]
    have hnone_b' : zetaAtChildList b (pre ++ .node a isa :: ipa ++ ka :: suf) = none := by
      rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with ((h1' | rfl | h4) | h5 | h6)
      · by_cases hcc : c = cb
        · subst hcc; exact hcb_ne hEq
        · exact hb_other c (List.mem_append_left _ h1') hcc (hEq ▸ c.label_mem_preOrderLabels)
      · rw [OrderedTree.label_node] at hEq
        exact hb_not_a (OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inl hEq.symm))
      · exact hb_not_a (OrderedTree.mem_preOrderLabels_of_mem_children (by simp [h4])
          (hEq ▸ c.label_mem_preOrderLabels))
      · subst h5; exact hb_not_a (OrderedTree.mem_preOrderLabels_of_mem_children (by simp)
          (hEq ▸ c.label_mem_preOrderLabels))
      · exact hb_other c (by simp [h6]) (fun h ↦ hcb_not_suf (h ▸ h6))
          (hEq ▸ c.label_mem_preOrderLabels)
    rw [zetaAt_node, hnone_b']
    simp only [List.map_append, List.map_cons, hmap_pre, hmap_suf,
      zetaAt_eq_self_of_notMem (show b ∉ (OrderedTree.node a isa).preOrderLabels from fun h ↦
        hb_not_a (by
          rcases OrderedTree.mem_preOrderLabels_node_iff.mp h with rfl | ⟨e, he, hxe⟩
          · exact OrderedTree.label_mem_preOrderLabels _
          · exact OrderedTree.mem_preOrderLabels_of_mem_children (by simp [he]) hxe)),
      list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem fun h ↦ hb_not_a
        (OrderedTree.mem_preOrderLabels_of_mem_children (List.mem_append_left _ hd') h),
      zetaAt_eq_self_of_notMem fun h ↦
        hb_not_a (OrderedTree.mem_preOrderLabels_of_mem_children
          (List.mem_append_right _ List.mem_cons_self) h)]
    simp [List.append_assoc]
  · rcases List.mem_cons.mp hcb_tail with rfl | hcb_suf
    · have hcb_not_pre : .node a (ipa ++ ka :: isa) ∉ pre := fun h ↦
        (List.nodup_append.mp hnodup_cs).2.2 _ h _ List.mem_cons_self rfl
      have hcb_not_suf : .node a (ipa ++ ka :: isa) ∉ suf := fun h ↦
        (List.nodup_cons.mp (List.nodup_append.mp hnodup_cs).2.1).1 h
      have hmap_pre : pre.map (zetaAt b) = pre :=
        list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
          (hb_other d (by simp [hd']) fun h ↦ hcb_not_pre (h ▸ hd'))
      have hmap_suf : suf.map (zetaAt b) = suf :=
        list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
          (hb_other d (by simp [hd']) fun h ↦ hcb_not_suf (h ▸ hd'))
      rw [hzb, hza]
      simp only [List.map_append, List.map_cons, hmap_pre, hmap_suf]
      have ha_d : (OrderedTree.node a (ipa ++ ka :: isa)).IsDistinctLabels := hcs_d _ (by simp)
      obtain ⟨_, hca_d, hpwa⟩ := OrderedTree.isDistinctLabels_node_iff.mp ha_d
      cases hcb_ch : zetaAtChildList b (ipa ++ ka :: isa) with
      | none =>
        have hzb_a : zetaAt b (OrderedTree.node a (ipa ++ ka :: isa)) =
            .node a ((ipa ++ ka :: isa).map (zetaAt b)) := by
          rw [zetaAt_node, hcb_ch]
        have hnot_b_child : ∀ c ∈ ipa ++ ka :: isa, c.label ≠ b :=
          (zetaAtChildList_eq_none_iff b _).mp hcb_ch
        have hcb_ch_isa : zetaAtChildList b isa = none :=
          (zetaAtChildList_eq_none_iff b isa).mpr fun c hc ↦ hnot_b_child c (by simp [hc])
        have hzb_isa : zetaAt b (.node a isa) = .node a (isa.map (zetaAt b)) := by
          rw [zetaAt_node, hcb_ch_isa]
        have hmin_map : minDesc (.node a ((ipa ++ ka :: isa).map (zetaAt b))) =
            minDesc (.node a (ipa ++ ka :: isa)) := by
          rw [← hzb_a, hstep_b.2.2.2]
        have hsp_map : splitMinChild (minDesc (.node a ((ipa ++ ka :: isa).map (zetaAt b))))
            ((ipa ++ ka :: isa).map (zetaAt b)) =
            some (ipa.map (zetaAt b), zetaAt b ka, isa.map (zetaAt b)) := by
          rw [hmin_map, List.map_append, List.map_cons]
          refine splitMinChild_of_mem ?_ fun d hd' ↦ ?_
          · rw [minDesc_zetaAt_eq_of_distinct (hca_d ka (by simp)), hka_min]
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
            rw [minDesc_zetaAt_eq_of_distinct (hca_d e (by simp [he])), ← hka_min]
            exact ne_of_gt (hea_lt e (by simp [he]))
        have hnone_b' : zetaAtChildList b (pre ++ .node a isa :: ipa ++ ka :: suf) = none := by
          rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
          simp only [List.mem_append, List.mem_cons] at hc
          rcases hc with ((h1 | rfl | h4) | h5 | h6)
          · exact hb_other c (List.mem_append_left _ h1) (fun h ↦ hcb_not_pre (h ▸ h1))
              (hEq ▸ c.label_mem_preOrderLabels)
          · rw [OrderedTree.label_node] at hEq; exact hab hEq
          · exact hnot_b_child c (by simp [h4]) hEq
          · subst h5; exact hnot_b_child c (by simp) hEq
          · exact hb_other c (by simp [h6]) (fun h ↦ hcb_not_suf (h ▸ h6))
              (hEq ▸ c.label_mem_preOrderLabels)
        have hsuf_lt' : ∀ d ∈ suf,
            minDesc (.node a ((ipa ++ ka :: isa).map (zetaAt b))) ≤ minDesc d :=
          fun d hd' ↦ by rw [hmin_map]; exact le_of_lt (hsa_lt d hd')
        rw [hzb_a, zetaAt_node, zetaAtChildList_append_of_notMem a hnot_a_pre,
          zetaAtChildList_cons, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_left_iff.mpr fun h ↦ absurd hsuf_lt' h, hsp_map]
        rw [zetaAt_node, hnone_b']
        simp only [Option.map_some, List.map_append, List.map_cons, hmap_pre, hmap_suf, hzb_isa,
          List.append_assoc]
      | some cs_b =>
        rw [youngVerts_node, Finset.mem_union, Finset.mem_biUnion] at hbY_c
        rcases hbY_c with hbY_l | ⟨d, hd_m, hbd⟩
        swap
        · exfalso
          have hsome := (zetaAtChildList_eq_none_iff b _).not.mp (by rw [hcb_ch]; simp)
          push Not at hsome; obtain ⟨c, hc, hcb_l⟩ := hsome
          have hd' := List.mem_toFinset.mp hd_m
          have hcd : c = d := by
            by_contra hne
            exact hpwa.forall hc hd' hne (hcb_l ▸ c.label_mem_preOrderLabels)
              (OrderedTree.mem_vertexFinset_iff.mp
                (Finset.mem_of_mem_erase (youngVerts_subset_erase_label (hca_d d hd') hbd)))
          subst hcd
          exact (Finset.mem_erase.mp (youngVerts_subset_erase_label (hca_d c hc) hbd)).1
            hcb_l.symm
        obtain ⟨pb, cb', sb, hcsa_eq, hcl_b, hyoung_b⟩ :=
          (mem_youngListVerts_iff_of_pairwise hpwa).mp hbY_l
        rcases cb' with ⟨clb, csb⟩; rw [OrderedTree.label_node] at hcl_b; subst clb
        have hcb'_d : (OrderedTree.node b csb).IsDistinctLabels :=
          hca_d _ (by rw [hcsa_eq]; simp)
        have hip_b : IsImproperParent (.node b csb) := by
          rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hbI_c
          rcases hbI_c with h1 | ⟨e, he, hbe⟩
          · exfalso; split_ifs at h1 with h
            · simp only [Finset.mem_singleton] at h1; exact hcb_ne (by simp [h1])
            · simp at h1
          · have he' := List.mem_toFinset.mp he
            have hce : OrderedTree.node b csb = e := by
              by_contra hne
              exact hpwa.forall (by rw [hcsa_eq]; simp) he' hne
                (OrderedTree.label_mem_preOrderLabels _)
                (OrderedTree.mem_vertexFinset_iff.mp (imppVerts_subset_vertexFinset e hbe))
            subst hce
            rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hbe
            rcases hbe with h1 | ⟨g, hg, hbg⟩
            · split_ifs at h1 with h
              · exact h
              · simp at h1
            · exfalso
              have hdisj := (OrderedTree.isDistinctLabels_node_iff.mp hcb'_d).1 g
                (List.mem_toFinset.mp hg)
              exact hdisj (OrderedTree.mem_vertexFinset_iff.mp
                (imppVerts_subset_vertexFinset g hbg))
        obtain ⟨ipb, isb, kb, hcsb_eq, hkb_min, hkb_lt, heb_lt, hsp_b⟩ :=
          exists_splitMinChild_of_isImproperParent hcb'_d hip_b
        have hpwa_pb : List.Pairwise (fun c₁ c₂ ↦ c₁.preOrderLabels.Disjoint c₂.preOrderLabels)
            (pb ++ .node b csb :: sb) := hcsa_eq ▸ hpwa
        have hnot_pb : ∀ c ∈ pb, c.label ≠ b := fun c hc hEq ↦
          (List.pairwise_append.mp hpwa_pb).2.2 c hc (.node b csb) List.mem_cons_self
            (hEq ▸ c.label_mem_preOrderLabels) (OrderedTree.label_mem_preOrderLabels _)
        have hcs_b_eq : cs_b = pb ++ .node b isb :: ipb ++ kb :: sb := by
          rw [hcsa_eq, zetaAtChildList_append_of_notMem b hnot_pb, zetaAtChildList_cons,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd hyoung_b h, hsp_b] at hcb_ch
          simp only [Option.map_some, Option.some.injEq] at hcb_ch
          simpa [List.append_assoc] using hcb_ch.symm
        have hzb_a : zetaAt b (.node a (ipa ++ ka :: isa)) =
            .node a (pb ++ .node b isb :: ipb ++ kb :: sb) := by
          rw [zetaAt_node, hcb_ch, hcs_b_eq]
        rcases list_split_two_eq hcsa_eq with ⟨mid, hpb_eq, hisa_eq⟩ | ⟨rfl, hka_eq, rfl⟩ |
            ⟨mid, hipa_eq, hsb_eq⟩
        · have hnot_pre_mid : ∀ c ∈ mid, c.label ≠ b := fun c hc hEq ↦
            hnot_pb c (by rw [hpb_eq]; simp [hc]) hEq
          have hzb_a' : zetaAt b (.node a (ipa ++ ka :: isa)) =
              .node a (ipa ++ ka :: mid ++ .node b isb :: ipb ++ kb :: sb) := by
            rw [hzb_a, hpb_eq]
          have hsp_b' : splitMinChild (minDesc (.node a (ipa ++ ka :: mid ++ .node b isb :: ipb ++
              kb :: sb))) (ipa ++ ka :: mid ++ .node b isb :: ipb ++ kb :: sb) =
              some (ipa, ka, mid ++ .node b isb :: ipb ++ kb :: sb) := by
            have hmin_eq : minDesc (.node a (ipa ++ ka :: mid ++ .node b isb :: ipb ++ kb :: sb)) =
                minDesc ka := by
              rw [← hzb_a', hstep_b.2.2.2, ← hka_min]
            rw [hmin_eq]
            have h1 : ∀ d ∈ ipa, minDesc d ≠ minDesc ka := fun d hd' hEq ↦
              absurd hEq (ne_of_gt (hea_lt d (by simp [hd'])))
            have := splitMinChild_of_mem (pre := ipa)
              (suf := mid ++ .node b isb :: ipb ++ kb :: sb) rfl h1
            simpa [List.append_assoc] using this
          have hsuf_lt' : ∀ d ∈ suf, minDesc (.node a (ipa ++ ka :: mid ++ .node b isb :: ipb ++
              kb :: sb)) ≤ minDesc d := fun d hd' ↦ by
            rw [← hzb_a', hstep_b.2.2.2]; exact le_of_lt (hsa_lt d hd')
          have h_lhs : zetaAt a (OrderedTree.node r (pre ++ zetaAt b (.node a (ipa ++ ka :: isa)) ::
              suf)) = OrderedTree.node r (pre ++ .node a (mid ++ .node b isb :: ipb ++ kb :: sb) ::
              ipa ++ ka :: suf) := by
            rw [hzb_a']
            simp only [List.append_assoc, List.cons_append] at hsp_b' hsuf_lt' ⊢
            rw [zetaAt_node, zetaAtChildList_append_of_notMem a hnot_a_pre, zetaAtChildList_cons,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_left_iff.mpr fun h ↦ absurd hsuf_lt' h, hsp_b']
            simp
          have hnone_b' : zetaAtChildList b (pre ++ .node a isa :: ipa ++ ka :: suf) = none := by
            rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
            simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with ((h1 | rfl | h4) | h5 | h6)
            · exact hb_other c (List.mem_append_left _ h1) (fun h ↦ hcb_not_pre (h ▸ h1))
                (hEq ▸ c.label_mem_preOrderLabels)
            · rw [OrderedTree.label_node] at hEq; exact hab hEq
            · exact hnot_pb c (by rw [hpb_eq]; simp [h4]) hEq
            · subst h5; exact hnot_pb c (by rw [hpb_eq]; simp) hEq
            · exact hb_other c (by simp [h6]) (fun h ↦ hcb_not_suf (h ▸ h6))
                (hEq ▸ c.label_mem_preOrderLabels)
          have hzb_isa : zetaAt b (.node a isa) =
              .node a (mid ++ .node b isb :: ipb ++ kb :: sb) := by
            rw [hisa_eq, zetaAt_node, zetaAtChildList_append_of_notMem b hnot_pre_mid,
              zetaAtChildList_cons, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_left_iff.mpr fun h ↦ absurd hyoung_b h, hsp_b]
            simp [List.append_assoc]
          have hpwa' : List.Pairwise (fun c₁ c₂ ↦ c₁.preOrderLabels.Disjoint c₂.preOrderLabels)
              (ipa ++ ka :: (mid ++ .node b csb :: sb)) := hisa_eq ▸ hpwa
          have hnot_b_ipa : ∀ d ∈ ipa, b ∉ d.preOrderLabels := fun d hd' hmem ↦
            (List.pairwise_append.mp hpwa').2.2 d hd' (.node b csb)
              (List.mem_cons_of_mem _ (by simp)) hmem (OrderedTree.label_mem_preOrderLabels _)
          have hnot_b_ka : b ∉ ka.preOrderLabels := fun hmem ↦
            (List.pairwise_cons.mp (List.pairwise_append.mp hpwa').2.1).1
              (.node b csb) (by simp) hmem (OrderedTree.label_mem_preOrderLabels _)
          have h_rhs : zetaAt b (OrderedTree.node r (pre ++ .node a isa :: ipa ++ ka :: suf)) =
              OrderedTree.node r (pre ++ .node a (mid ++ .node b isb :: ipb ++ kb :: sb) ::
              ipa ++ ka :: suf) := by
            rw [zetaAt_node, hnone_b']
            simp only [List.map_append, List.map_cons, hmap_pre, hmap_suf, hzb_isa,
              list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem (hnot_b_ipa d hd'),
              zetaAt_eq_self_of_notMem hnot_b_ka]
          rw [h_lhs, h_rhs]
        · have hmin_kb_eq : minDesc kb = minDesc ka := by rw [hkb_min, ← hka_eq]
          have hmin_isb_gt : minDesc ka < minDesc (.node b isb) := by
            rcases OrderedTree.mem_preOrderLabels_node_iff.mp
                (minDesc_mem_preOrderLabels (.node b isb)) with h1 | ⟨e, he, hxe⟩
            · rw [h1, ← hmin_kb_eq]; exact hkb_lt
            · exact lt_of_lt_of_le (hmin_kb_eq ▸ heb_lt e (by simp [he]))
                (minDesc_le_of_mem_preOrderLabels hxe)
          have hsp_b' : splitMinChild (minDesc (zetaAt b (.node a (ipa ++ ka :: isa))))
              (ipa ++ .node b isb :: ipb ++ kb :: isa) =
              some (ipa ++ .node b isb :: ipb, kb, isa) := by
            rw [hstep_b.2.2.2, ← hka_min]
            have h1 : ∀ d ∈ ipa ++ .node b isb :: ipb, minDesc d ≠ minDesc ka := by
              intro d hd' hEq
              rcases List.mem_append.mp hd' with h1 | h2
              · exact absurd hEq (ne_of_gt (hea_lt d (by simp [h1])))
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact absurd hEq (ne_of_gt hmin_isb_gt)
                · exact absurd hEq (ne_of_gt (hmin_kb_eq ▸ heb_lt d (by simp [h3])))
            have := splitMinChild_of_mem (pre := ipa ++ .node b isb :: ipb) (suf := isa)
              hmin_kb_eq h1
            simpa [List.append_assoc] using this
          have hsuf_lt' : ∀ d ∈ suf, minDesc (zetaAt b (.node a (ipa ++ ka :: isa))) ≤ minDesc d :=
            fun d hd' ↦ by rw [hstep_b.2.2.2]; exact le_of_lt (hsa_lt d hd')
          have hnot_pre_k : ∀ c ∈ pre ++ .node a isa :: ipa, c.label ≠ b := by
            intro c hc hEq
            rcases List.mem_append.mp hc with h1 | h2
            · exact hb_other c (List.mem_append_left _ h1) (fun h ↦ hcb_not_pre (h ▸ h1))
                (hEq ▸ c.label_mem_preOrderLabels)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hab hEq
              · exact hnot_pb c h3 hEq
          have h_lhs : zetaAt a (OrderedTree.node r (pre ++ zetaAt b (.node a (ipa ++ ka :: isa)) ::
              suf)) = OrderedTree.node r (pre ++ .node a isa :: ipa ++ .node b isb :: ipb ++ kb ::
              suf) := by
            have hsp_b'' : splitMinChild (minDesc (.node a (ipa ++ .node b isb :: ipb ++ kb ::
                isa))) (ipa ++ .node b isb :: ipb ++ kb :: isa) =
                some (ipa ++ .node b isb :: ipb, kb, isa) := by
              rw [← hzb_a]; exact hsp_b'
            rw [hzb_a, zetaAt_node, zetaAtChildList_append_of_notMem a hnot_a_pre,
              zetaAtChildList_cons, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_left_iff.mpr fun h ↦ absurd (hzb_a ▸ hsuf_lt') h]
            simp only [List.append_assoc] at hsp_b'' ⊢
            rw [hsp_b'']; simp [List.append_assoc]
          have hy_ka_in_suf : ∀ d ∈ suf, minDesc (.node b csb) ≤ minDesc d := by
            intro d hd'; rw [← hka_eq, hka_min]; exact le_of_lt (hsa_lt d hd')
          have h_rhs : zetaAt b (OrderedTree.node r (pre ++ .node a isa :: ipa ++ ka :: suf)) =
              OrderedTree.node r
                (pre ++ .node a isa :: ipa ++ .node b isb :: ipb ++ kb :: suf) := by
            rw [hka_eq, zetaAt_node, zetaAtChildList_append_of_notMem b hnot_pre_k,
              zetaAtChildList_cons, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_left_iff.mpr fun h ↦ absurd hy_ka_in_suf h, hsp_b]
            simp [List.append_assoc]
          rw [h_lhs, h_rhs]
        · exfalso
          have hmem_ka : ka ∈ sb := by rw [hsb_eq]; simp
          have hlt := hea_lt (.node b csb) (by rw [hipa_eq]; simp)
          exact absurd (hyoung_b ka hmem_ka) (not_le.mpr (hcsb_eq ▸ hlt))
    · obtain ⟨suf1, suf2, hsuf_eq⟩ := List.append_of_mem hcb_suf
      have hcb_not_pre : cb ∉ pre := fun h ↦
        (List.nodup_append.mp hnodup_cs).2.2 cb h cb (by simp [hcb_suf]) rfl
      have hcb_not_a : cb ≠ .node a (ipa ++ ka :: isa) := fun h ↦
        (List.nodup_cons.mp (List.nodup_append.mp hnodup_cs).2.1).1 (h ▸ hcb_suf)
      have hb_not_a : b ∉ (OrderedTree.node a (ipa ++ ka :: isa)).preOrderLabels :=
        hb_other _ (by simp) hcb_not_a.symm
      have hmap_pre : pre.map (zetaAt b) = pre :=
        list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
          (hb_other d (by simp [hd']) fun h ↦ hcb_not_pre (h ▸ hd'))
      have hnd_suf : (suf1 ++ cb :: suf2).Nodup :=
        hsuf_eq ▸ (List.nodup_cons.mp (List.nodup_append.mp hnodup_cs).2.1).2
      have h1 : cb ∉ suf1 := fun h ↦
        (List.nodup_append.mp hnd_suf).2.2 cb h cb List.mem_cons_self rfl
      have h2 : cb ∉ suf2 := (List.nodup_cons.mp (List.nodup_append.mp hnd_suf).2.1).1
      have hmap_suf : suf.map (zetaAt b) = suf1 ++ zetaAt b cb :: suf2 := by
        rw [hsuf_eq]
        simp only [List.map_append, List.map_cons,
          list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
            (hb_other d (by rw [hsuf_eq]; simp [hd']) fun h ↦ h1 (h ▸ hd')),
          list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem
            (hb_other d (by rw [hsuf_eq]; simp [hd']) fun h ↦ h2 (h ▸ hd'))]
      have hsuf_lt' : ∀ d ∈ suf1 ++ zetaAt b cb :: suf2,
          minDesc (.node a (ipa ++ ka :: isa)) ≤ minDesc d := by
        intro d hd'
        rcases List.mem_append.mp hd' with h1' | h2'
        · exact le_of_lt (hsa_lt d (by rw [hsuf_eq]; simp [h1']))
        · rcases List.mem_cons.mp h2' with rfl | h3
          · rw [hstep_b.2.2.2]; exact le_of_lt (hsa_lt cb hcb_suf)
          · exact le_of_lt (hsa_lt d (by rw [hsuf_eq]; simp [h3]))
      rw [hzb, hza]
      simp only [List.map_append, List.map_cons, hmap_pre, hmap_suf,
        zetaAt_eq_self_of_notMem hb_not_a]
      rw [zetaAt_node, zetaAtChildList_append_of_notMem a hnot_a_pre, zetaAtChildList_cons,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd hsuf_lt' h, hsp_a]
      have hnone_b' : zetaAtChildList b (pre ++ .node a isa :: ipa ++ ka :: suf) = none := by
        rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with ((h1' | rfl | h4) | h5 | h6)
        · exact hb_other c (List.mem_append_left _ h1') (fun h ↦ hcb_not_pre (h ▸ h1'))
            (hEq ▸ c.label_mem_preOrderLabels)
        · rw [OrderedTree.label_node] at hEq
          exact hb_not_a (OrderedTree.mem_preOrderLabels_node_iff.mpr (Or.inl hEq.symm))
        · exact hb_not_a (OrderedTree.mem_preOrderLabels_of_mem_children (by simp [h4])
            (hEq ▸ c.label_mem_preOrderLabels))
        · subst h5; exact hb_not_a (OrderedTree.mem_preOrderLabels_of_mem_children (by simp)
            (hEq ▸ c.label_mem_preOrderLabels))
        · by_cases hcc : c = cb
          · subst hcc; exact hcb_ne hEq
          · exact hb_other c (by simp [h6]) hcc (hEq ▸ c.label_mem_preOrderLabels)
      rw [zetaAt_node, hnone_b']
      simp only [List.map_append, List.map_cons, hmap_pre, hmap_suf,
        zetaAt_eq_self_of_notMem (show b ∉ (OrderedTree.node a isa).preOrderLabels from fun h ↦
          hb_not_a (by
            rcases OrderedTree.mem_preOrderLabels_node_iff.mp h with rfl | ⟨e, he, hxe⟩
            · exact OrderedTree.label_mem_preOrderLabels _
            · exact OrderedTree.mem_preOrderLabels_of_mem_children (by simp [he]) hxe)),
        list_map_eq_self fun d hd' ↦ zetaAt_eq_self_of_notMem fun h ↦ hb_not_a
          (OrderedTree.mem_preOrderLabels_of_mem_children (List.mem_append_left _ hd') h),
        zetaAt_eq_self_of_notMem (show b ∉ ka.preOrderLabels from fun h ↦ hb_not_a
          (OrderedTree.mem_preOrderLabels_of_mem_children
            (List.mem_append_right _ List.mem_cons_self) h))]
      simp [List.append_assoc]

/-- For any distinct-label tree `t` and any `a, b : ℕ`, `zetaAt a` and `zetaAt b` commute on `t`. -/
theorem zetaAt_comm :
    ∀ {t : OrderedTree ℕ} {a b : ℕ}, t.IsDistinctLabels →
      zetaAt a (zetaAt b t) = zetaAt b (zetaAt a t)
  | .node r cs, a, b, hd => by
    by_cases hab : a = b
    · subst hab; rfl
    by_cases ha : a ∈ youngVerts (.node r cs) ∧ a ∈ imppVerts (.node r cs)
    swap
    · have ha_not : a ∉ youngVerts (.node r cs) ∨ a ∉ imppVerts (.node r cs) := not_and_or.mp ha
      rw [zetaAt_eq_self_of_notMem_inter hd ha_not]
      by_cases hb : b ∈ youngVerts (.node r cs) ∧ b ∈ imppVerts (.node r cs)
      · have hstep_b := zetaAt_step_package hd hb.1 hb.2
        have ha_not_b : a ∉ youngVerts (zetaAt b (.node r cs)) ∨
            a ∉ imppVerts (zetaAt b (.node r cs)) := by
          rcases ha_not with h1 | h2
          · left; rw [hstep_b.2.2.2.2.2.2.2.2.1]; exact fun h ↦ h1 (Finset.mem_of_mem_erase h)
          · right; intro hmem
            have hmem' : a ∈ (imppVerts (zetaAt b (.node r cs))).erase b :=
              Finset.mem_erase.mpr ⟨hab, hmem⟩
            rw [hstep_b.2.2.2.2.2.2.2.2.2.1] at hmem'
            exact h2 (Finset.mem_of_mem_erase hmem')
        rw [zetaAt_eq_self_of_notMem_inter hstep_b.2.1 ha_not_b]
      · have hb_not : b ∉ youngVerts (.node r cs) ∨ b ∉ imppVerts (.node r cs) := not_and_or.mp hb
        rw [zetaAt_eq_self_of_notMem_inter hd hb_not, zetaAt_eq_self_of_notMem_inter hd ha_not]
    by_cases hb : b ∈ youngVerts (.node r cs) ∧ b ∈ imppVerts (.node r cs)
    swap
    · have hb_not : b ∉ youngVerts (.node r cs) ∨ b ∉ imppVerts (.node r cs) := not_and_or.mp hb
      have hstep_a := zetaAt_step_package hd ha.1 ha.2
      have hb_not_a : b ∉ youngVerts (zetaAt a (.node r cs)) ∨
           b ∉ imppVerts (zetaAt a (.node r cs)) := by
        rcases hb_not with h1 | h2
        · left; rw [hstep_a.2.2.2.2.2.2.2.2.1]; exact fun h ↦ h1 (Finset.mem_of_mem_erase h)
        · right; intro hmem
          have hmem' : b ∈ (imppVerts (zetaAt a (.node r cs))).erase a :=
            Finset.mem_erase.mpr ⟨Ne.symm hab, hmem⟩
          rw [hstep_a.2.2.2.2.2.2.2.2.2.1] at hmem'
          exact h2 (Finset.mem_of_mem_erase hmem')
      rw [zetaAt_eq_self_of_notMem_inter hd hb_not,
        zetaAt_eq_self_of_notMem_inter hstep_a.2.1 hb_not_a]
    obtain ⟨hr_not, hcs_d, hpw⟩ := OrderedTree.isDistinctLabels_node_iff.mp hd
    have hcases : ∀ x : ℕ, x ∈ youngVerts (.node r cs) → x ∈ imppVerts (.node r cs) →
        (∃ pre ipre isuf suf k, cs = pre ++ .node x (ipre ++ k :: isuf) :: suf ∧
          (∀ d ∈ suf, minDesc (.node x (ipre ++ k :: isuf)) < minDesc d) ∧
          minDesc k = minDesc (.node x (ipre ++ k :: isuf)) ∧
          minDesc k < x ∧ (∀ e ∈ ipre ++ isuf, minDesc k < minDesc e)) ∨
        (∃ c ∈ cs, x ∈ youngVerts c ∧ x ∈ imppVerts c ∧
          (∀ d ∈ cs, d ≠ c → x ∉ d.preOrderLabels) ∧ c.label ≠ x) := by
      intro x hxY hxI
      rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hxI
      rcases hxI with h1 | ⟨c, hc, hxc⟩
      · have hxr : x = r := by split_ifs at h1 <;> simp_all
        subst hxr; exfalso
        rw [youngVerts_node, Finset.mem_union, Finset.mem_biUnion] at hxY
        rcases hxY with h1' | ⟨c, hc, hxc⟩
        · obtain ⟨d, hd_m, hdi⟩ := by simpa [List.mem_toFinset, List.mem_map] using
            youngListVerts_subset_map_label cs h1'
          exact hr_not d hd_m (hdi ▸ d.label_mem_preOrderLabels)
        · have hc' := List.mem_toFinset.mp hc
          exact hr_not c hc' (OrderedTree.mem_vertexFinset_iff.mp
            (Finset.mem_of_mem_erase (youngVerts_subset_erase_label (hcs_d c hc') hxc)))
      have hc' := List.mem_toFinset.mp hc
      have hxc_pre : x ∈ c.preOrderLabels :=
        OrderedTree.mem_vertexFinset_iff.mp (imppVerts_subset_vertexFinset c hxc)
      rw [youngVerts_node, Finset.mem_union, Finset.mem_biUnion] at hxY
      rcases hxY with hxY_l | ⟨d, hd_m, hxd⟩
      · obtain ⟨pre, c', suf, hcs_eq, hcl, hyoung⟩ :=
          (mem_youngListVerts_iff_of_pairwise hpw).mp hxY_l
        have hc'c : c' = c := by
          by_contra hne
          exact hpw.forall (by rw [hcs_eq]; simp) hc' hne
            (hcl ▸ c'.label_mem_preOrderLabels) hxc_pre
        subst hc'c
        rcases c' with ⟨cl, ccs⟩; rw [OrderedTree.label_node] at hcl; subst cl
        have hc'_in : OrderedTree.node x ccs ∈ cs := hc'
        have hip : IsImproperParent (.node x ccs) := by
          rw [imppVerts_node, Finset.mem_union, Finset.mem_biUnion] at hxc
          rcases hxc with h1 | ⟨e, he, hxe⟩
          · split_ifs at h1 with h
            · exact h
            · simp at h1
          · exact absurd (OrderedTree.mem_vertexFinset_iff.mp (imppVerts_subset_vertexFinset e hxe))
              ((OrderedTree.isDistinctLabels_node_iff.mp (hcs_d (.node x ccs) hc'_in)).1 e
                (List.mem_toFinset.mp he))
        obtain ⟨ipre, isuf, k, hccs_eq, hk_min, hk_lt_x, he_lt, _⟩ :=
          exists_splitMinChild_of_isImproperParent (hcs_d (.node x ccs) hc'_in) hip
        have hsuf_lt : ∀ d ∈ suf, minDesc (.node x (ipre ++ k :: isuf)) < minDesc d := by
          intro d hd_j
          have hle := hccs_eq ▸ hyoung d hd_j
          have hpw' := hcs_eq ▸ hpw
          have hdisj : List.Disjoint (OrderedTree.node x (ipre ++ k :: isuf)).preOrderLabels
              d.preOrderLabels := by
            rw [← hccs_eq]
            exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw').2.1).1 d hd_j
          have hne : minDesc (OrderedTree.node x (ipre ++ k :: isuf)) ≠ minDesc d := fun hEq ↦
            hdisj (minDesc_mem_preOrderLabels _) (hEq ▸ minDesc_mem_preOrderLabels d)
          omega
        exact Or.inl ⟨pre, ipre, isuf, suf, k, by rw [hcs_eq, hccs_eq], hsuf_lt,
          hccs_eq ▸ hk_min, hk_lt_x, he_lt⟩
      · have hd' := List.mem_toFinset.mp hd_m
        have hdc : d = c := by
          by_contra hne
          exact hpw.forall hd' hc' hne
            (OrderedTree.mem_vertexFinset_iff.mp
              (Finset.mem_of_mem_erase (youngVerts_subset_erase_label (hcs_d d hd') hxd))) hxc_pre
        subst hdc
        refine Or.inr ⟨d, hd', hxd, hxc, fun e he hne hxe ↦ hpw.forall he hd' hne hxe hxc_pre, ?_⟩
        intro hEq
        exact (Finset.mem_erase.mp (youngVerts_subset_erase_label (hcs_d d hd') hxd)).1 hEq.symm
    rcases hcases a ha.1 ha.2 with
        ⟨pa, ipa, isa, sa, ka, hcs_a, hsa_lt, hka_min, hka_lt, hea_lt⟩ |
        ⟨ca, hca, haY_c, haI_c, ha_other, hca_ne⟩
    · rcases hcases b hb.1 hb.2 with
          ⟨pb, ipb, isb, sb, kb, hcs_b, hsb_lt, hkb_min, hkb_lt, heb_lt⟩ |
          ⟨cb, hcb, hbY_c, hbI_c, hb_other, hcb_ne⟩
      · have hne_ab_node : OrderedTree.node a (ipa ++ ka :: isa) ≠
            OrderedTree.node b (ipb ++ kb :: isb) := fun h ↦ hab (OrderedTree.node.inj h).1
        rcases list_split_two_distinct_eq hne_ab_node (hcs_a.symm.trans hcs_b) with
            ⟨mid, _, hsa_eq⟩ | ⟨mid, _, hsb_eq⟩
        · have hcs_eq : cs = pa ++ .node a (ipa ++ ka :: isa) :: mid ++
              .node b (ipb ++ kb :: isb) :: sb := by
            rw [hcs_a, hsa_eq]; simp only [List.append_assoc, List.cons_append]
          rw [hcs_eq] at hd ⊢
          exact zetaAt_comm_top_top_ordered hab hd (hsa_eq ▸ hsa_lt) hsb_lt
            hka_min hkb_min hea_lt heb_lt
        · have hcs_eq : cs = pb ++ .node b (ipb ++ kb :: isb) :: mid ++
              .node a (ipa ++ ka :: isa) :: sa := by
            rw [hcs_b, hsb_eq]; simp only [List.append_assoc, List.cons_append]
          rw [hcs_eq] at hd ⊢
          exact (zetaAt_comm_top_top_ordered (Ne.symm hab) hd (hsb_eq ▸ hsb_lt)
            hsa_lt hkb_min hka_min heb_lt hea_lt).symm
      · subst hcs_a
        exact zetaAt_comm_top_deep hab hd hsa_lt hka_min hka_lt hea_lt hcb hbY_c hbI_c
          hb_other hcb_ne
    · rcases hcases b hb.1 hb.2 with
          ⟨pb, ipb, isb, sb, kb, hcs_b, hsb_lt, hkb_min, hkb_lt, heb_lt⟩ |
          ⟨cb, hcb, hbY_c, hbI_c, hb_other, hcb_ne⟩
      · subst hcs_b
        exact (zetaAt_comm_top_deep (Ne.symm hab) hd hsb_lt hkb_min hkb_lt heb_lt
          hca haY_c haI_c ha_other hca_ne).symm
      · have hnone_a : zetaAtChildList a cs = none := by
          rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
          by_cases hcc : c = ca
          · subst hcc; exact hca_ne hEq
          · exact ha_other c hc hcc (hEq ▸ c.label_mem_preOrderLabels)
        have hnone_b : zetaAtChildList b cs = none := by
          rw [zetaAtChildList_eq_none_iff]; intro c hc hEq
          by_cases hcc : c = cb
          · subst hcc; exact hcb_ne hEq
          · exact hb_other c hc hcc (hEq ▸ c.label_mem_preOrderLabels)
        have hnone_ab : zetaAtChildList a (cs.map (zetaAt b)) = none := by
          rw [zetaAtChildList_eq_none_iff]; intro c' hc' hEq
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'; rw [label_zetaAt] at hEq
          by_cases hcc : c = ca
          · subst hcc; exact hca_ne hEq
          · exact ha_other c hc hcc (hEq ▸ c.label_mem_preOrderLabels)
        have hnone_ba : zetaAtChildList b (cs.map (zetaAt a)) = none := by
          rw [zetaAtChildList_eq_none_iff]; intro c' hc' hEq
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'; rw [label_zetaAt] at hEq
          by_cases hcc : c = cb
          · subst hcc; exact hcb_ne hEq
          · exact hb_other c hc hcc (hEq ▸ c.label_mem_preOrderLabels)
        have hzb : zetaAt b (.node r cs) = .node r (cs.map (zetaAt b)) := by
          rw [zetaAt_node, hnone_b]
        have hza : zetaAt a (.node r cs) = .node r (cs.map (zetaAt a)) := by
          rw [zetaAt_node, hnone_a]
        rw [hzb, hza, zetaAt_node, hnone_ab]; dsimp only
        rw [zetaAt_node, hnone_ba]; dsimp only
        congr 1; simp only [List.map_map]
        exact List.map_congr_left fun c hc ↦ zetaAt_comm (hcs_d c hc)

/-- For any distinct-label tree `u` and any `a, b : ℕ`, `zetaInvAt a` and `zetaInvAt b` commute on
`u`. -/
theorem zetaInvAt_comm {u : OrderedTree ℕ} {a b : ℕ} (hd : u.IsDistinctLabels) :
    zetaInvAt a (zetaInvAt b u) = zetaInvAt b (zetaInvAt a u) := by
  by_cases hab : a = b
  · subst hab; rfl
  by_cases ha : a ∈ eldVerts u
  swap
  · rw [zetaInvAt_eq_self_of_notMem_eld ha]
    by_cases hb : b ∈ eldVerts u
    · exact zetaInvAt_eq_self_of_notMem_eld
        (by rw [eldVerts_zetaInvAt hd hb]; exact fun h ↦ ha (Finset.mem_of_mem_erase h))
    · rw [zetaInvAt_eq_self_of_notMem_eld hb, zetaInvAt_eq_self_of_notMem_eld ha]
  by_cases hb : b ∈ eldVerts u
  swap
  · rw [zetaInvAt_eq_self_of_notMem_eld hb]
    exact (zetaInvAt_eq_self_of_notMem_eld
      (by rw [eldVerts_zetaInvAt hd ha]; exact fun h ↦ hb (Finset.mem_of_mem_erase h))).symm
  set u₁ := zetaInvAt b u
  have hst_b := zetaInvAt_step_package hd hb
  have hd_u₁ : u₁.IsDistinctLabels := hst_b.2.1
  have hb_Y₁ : b ∈ youngVerts u₁ := hst_b.2.2.2.2.2.2.2.2.2.1
  have hb_I₁ : b ∈ imppVerts u₁ := hst_b.2.2.2.2.2.2.2.2.2.2.1
  have hz_bu₁ : zetaAt b u₁ = u := hst_b.2.2.2.2.2.2.2.2.2.2.2.2
  have ha_E₁ : a ∈ eldVerts u₁ := by
    rw [eldVerts_zetaInvAt hd hb]; exact Finset.mem_erase.mpr ⟨hab, ha⟩
  set t₂ := zetaInvAt a u₁
  have hst_a := zetaInvAt_step_package hd_u₁ ha_E₁
  have hd_t₂ : t₂.IsDistinctLabels := hst_a.2.1
  have ha_Y₂ : a ∈ youngVerts t₂ := hst_a.2.2.2.2.2.2.2.2.2.1
  have ha_I₂ : a ∈ imppVerts t₂ := hst_a.2.2.2.2.2.2.2.2.2.2.1
  have hz_at₂ : zetaAt a t₂ = u₁ := hst_a.2.2.2.2.2.2.2.2.2.2.2.2
  have hb_Y₂ : b ∈ youngVerts t₂ := by
    rw [youngVerts_zetaInvAt hd_u₁ ha_E₁]; exact Finset.mem_insert_of_mem hb_Y₁
  have hb_I₂ : b ∈ imppVerts t₂ := by
    have hmem : b ∈ (imppVerts u₁).erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb_I₁⟩
    rw [← erase_imppVerts_zetaInvAt hd_u₁ ha_E₁] at hmem
    exact Finset.mem_of_mem_erase hmem
  set v₁ := zetaAt b t₂
  have hz_av₁ : zetaAt a v₁ = u := by
    dsimp only [v₁]; rw [zetaAt_comm hd_t₂, hz_at₂, hz_bu₁]
  have hd_v₁ : v₁.IsDistinctLabels := isDistinctLabels_zetaAt hd_t₂ hb_Y₂ hb_I₂
  have ha_Yv₁ : a ∈ youngVerts v₁ := by
    dsimp only [v₁]; rw [youngVerts_zetaAt hd_t₂ hb_Y₂ hb_I₂]
    exact Finset.mem_erase.mpr ⟨hab, ha_Y₂⟩
  have ha_Iv₁ : a ∈ imppVerts v₁ := by
    have hmem : a ∈ (imppVerts t₂).erase b := Finset.mem_erase.mpr ⟨hab, ha_I₂⟩
    rw [← erase_imppVerts_zetaAt hd_t₂ hb_Y₂ hb_I₂] at hmem
    exact Finset.mem_of_mem_erase hmem
  have h_au : zetaInvAt a u = v₁ := by
    rw [← hz_av₁, zetaInvAt_zetaAt hd_v₁ ha_Yv₁ ha_Iv₁]
  rw [h_au, zetaInvAt_zetaAt hd_t₂ hb_Y₂ hb_I₂]

end Commutativity

end Papers.arxiv_1905_02083

end
