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

public import Papers.arxiv_1905_02083.GregInsertionCore

/-!
# Raw Greg Insertion Operations and Partition Bijection

This module completes the raw insertion machinery for Section 3 of
`greg.tex` (`greg.tex:275-318`), defining edge subdivision
(`rawSubdivideEdge`, covering `f_5, f_6`), edge branching with a new unlabelled vertex
(`rawBranchEdge`, covering `f_7, f_8`), the combined raw dispatcher `rawInsert` on `RawChoice`,
isomorphism transport (`rawInsert_iso_of_iso`), rigidity injectivity (`rawInsert_eq_of_iso`), and
surjective extraction (`exists_rawInsert_iso`).

## Main declarations

- `rawSubdivideEdge`, `rawSubdivideEquiv`, `rawSubdivideEdge_props`
- `rawBranchEdge`, `rawBranchEquiv`, `rawBranchEdge_props`
- `RawChoice`, `mapChoice`, `rawInsert`, `rawInsert_def`, `rawInsert_props`
- `rawInsert_iso_of_iso`, `rawInsert_eq_of_iso`, `exists_rawInsert_iso_of_raw`,
  `exists_rawInsert_iso`

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Edge Subdivision (`rawSubdivideEdge`) and Edge Branching (`rawBranchEdge`) -/

section SubdivideAndBranch

private noncomputable def subdivideParent {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    GregVert (n + 2) R.unl → GregVert (n + 2) R.unl :=
  onGregVert (fun v ↦ if v = w.1 then .inl (lastLab (n + 1)) else embedGregVert (R.parent v))
    (embedGregVert (R.parent w.1))

/-- Subdivide the parent edge of `w` in `R` with the new labelled vertex `n + 2`. -/
noncomputable def rawSubdivideEdge {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) : RawGregTree (n + 2) :=
  RawGregTree.ofParentMap (Nat.le_add_left 1 (n + 1)) R.unl (subdivideParent R w)
    (by have h1 : (.inl (rootVert R.one_le) : GregVert (n + 1) R.unl) ≠ w.1 := by
          rw [← R.root_eq_inl]; exact w.2.symm
        have h2 : R.parent (.inl (rootVert R.one_le)) = .inl (rootVert R.one_le) := by
          rw [← R.root_eq_inl, R.parent_root]
        rw [subdivideParent, ← castLabSucc_rootVert R.one_le, ← embedGregVert_inl,
          onGregVert_embed, ite_eq_right_iff.mpr fun h ↦ absurd h h1, h2,
          embedGregVert_inl, castLabSucc_rootVert])
    (exists_iterate_eq_of_rank
      (onGregVert (fun v ↦ 2 * R.graph.dist R.root v)
        (2 * R.graph.dist R.root (R.parent w.1) + 1))
      (gregVert_cases_embed (fun v hv ↦ by
        have hv' : v ≠ R.root := fun h ↦ hv (by rw [h, R.root_eq_inl, embedGregVert_inl]; rfl)
        have hd := R.dist_root_parent_add_one hv'
        rw [subdivideParent, onGregVert_embed, onGregVert_embed]; split_ifs with hvw
        · subst hvw; rw [onGregVert_lastLab]; omega
        · rw [onGregVert_embed]; omega)
      fun _ ↦ by
        rw [subdivideParent, onGregVert_lastLab, onGregVert_lastLab, onGregVert_embed]; omega))
    (fun k ↦ two_le_preimage_modify (R.two_le_card_children_inr k) embedGregVert
      embedGregVert_injective w.1 (.inl (lastLab (n + 1))) embedGregVert_ne_lastLab
      (fun hw ↦ ⟨fun h ↦ lastLab_ne_rootVert n (Sum.inl.inj h), by
        rw [R.mem_children_iff_parent] at hw
        rw [subdivideParent, onGregVert_lastLab, hw.2, embedGregVert_inr]⟩)
      (fun u hu huw ↦ by
        rw [R.mem_children_iff_parent] at hu
        exact ⟨fun h ↦ hu.1 (embedGregVert_injective
            (h.trans (by rw [R.root_eq_inl, embedGregVert_inl]; rfl))),
          by rw [subdivideParent, onGregVert_embed]; simp [huw, hu.2]⟩))

@[simp] theorem rawSubdivideEdge_unl {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) : (rawSubdivideEdge R w).unl = R.unl := by
  rw [rawSubdivideEdge, RawGregTree.ofParentMap_unl]

/-- Canonical identification between `Fin R.unl` and `Fin (rawSubdivideEdge R w).unl`. -/
noncomputable def rawSubdivideUnlEquiv {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    Fin R.unl ≃ Fin (rawSubdivideEdge R w).unl :=
  RawGregTree.ofParentMapUnlEquiv ..

/-- Canonical vertex-type equivalence for `rawSubdivideEdge`. -/
noncomputable def rawSubdivideEquiv {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    GregVert (n + 2) R.unl ≃ GregVert (n + 2) (rawSubdivideEdge R w).unl :=
  RawGregTree.ofParentMapEquiv ..

@[simp] theorem rawSubdivideEquiv_inl {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (j : LabVert (n + 2)) :
    rawSubdivideEquiv R w (.inl j) = .inl j :=
  RawGregTree.ofParentMapEquiv_inl _ _ (subdivideParent R w) _ _ _ j

@[simp] theorem rawSubdivideEquiv_inr {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (k : Fin R.unl) :
    rawSubdivideEquiv R w (.inr k) = .inr (rawSubdivideUnlEquiv R w k) :=
  RawGregTree.ofParentMapEquiv_inr _ _ (subdivideParent R w) _ _ _ k

theorem rawSubdivideEquiv_root {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    rawSubdivideEquiv R w (embedGregVert R.root) = (rawSubdivideEdge R w).root := by
  rw [R.root_eq_inl, (rawSubdivideEdge R w).root_eq_inl, embedGregVert_inl, rawSubdivideEquiv_inl]
  rfl

theorem rawSubdivideEdge_parent_embed {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (v : GregVert (n + 1) R.unl) :
    (rawSubdivideEdge R w).parent (rawSubdivideEquiv R w (embedGregVert v)) =
      if v = w.1 then .inl (lastLab (n + 1))
      else rawSubdivideEquiv R w (embedGregVert (R.parent v)) := by
  have h : (rawSubdivideEdge R w).parent (rawSubdivideEquiv R w (embedGregVert v)) =
      rawSubdivideEquiv R w (subdivideParent R w (embedGregVert v)) :=
    RawGregTree.ofParentMap_parent_equiv _ _ (subdivideParent R w) _ _ _ (embedGregVert v)
  rw [h, subdivideParent, onGregVert_embed]
  split_ifs <;> simp

theorem rawSubdivideEdge_parent_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawSubdivideEdge R w).parent (.inl (lastLab (n + 1))) =
      rawSubdivideEquiv R w (embedGregVert (R.parent w.1)) := by
  have h : (rawSubdivideEdge R w).parent (rawSubdivideEquiv R w (.inl (lastLab (n + 1)))) =
      rawSubdivideEquiv R w (subdivideParent R w (.inl (lastLab (n + 1)))) :=
    RawGregTree.ofParentMap_parent_equiv _ _ (subdivideParent R w) _ _ _ (.inl (lastLab (n + 1)))
  rw [← rawSubdivideEquiv_inl R w (lastLab (n + 1)), h, subdivideParent, onGregVert_lastLab]

theorem rawSubdivideEdge_children_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawSubdivideEdge R w).children (.inl (lastLab (n + 1))) =
      {rawSubdivideEquiv R w (embedGregVert w.1)} := by
  ext x
  obtain ⟨y, rfl⟩ := (rawSubdivideEquiv R w).surjective x
  induction y using gregVert_cases_embed with
  | h_emb v =>
    rw [(rawSubdivideEdge R w).mem_children_iff_parent, Finset.mem_singleton,
      rawSubdivideEdge_parent_embed,
      (rawSubdivideEquiv R w).injective.eq_iff, embedGregVert_injective.eq_iff]
    by_cases hvw : v = w.1
    · subst hvw
      have hne : rawSubdivideEquiv R w (embedGregVert w.1) ≠ (rawSubdivideEdge R w).root :=
        fun h ↦ w.2 (embedGregVert_injective ((rawSubdivideEquiv R w).injective
          (h.trans (rawSubdivideEquiv_root R w).symm)))
      simp [hne]
    · have hne_last : rawSubdivideEquiv R w (embedGregVert (R.parent v)) ≠
          .inl (lastLab (n + 1)) := fun h ↦
        embedGregVert_ne_lastLab (R.parent v) ((rawSubdivideEquiv R w).injective
          (h.trans (rawSubdivideEquiv_inl R w _).symm))
      simp [hvw, hne_last]
  | h_last =>
    rw [rawSubdivideEquiv_inl, (rawSubdivideEdge R w).mem_children_iff_parent,
      Finset.mem_singleton, rawSubdivideEdge_parent_lastLab]
    have hne1 : rawSubdivideEquiv R w (embedGregVert (R.parent w.1)) ≠
        .inl (lastLab (n + 1)) := fun h ↦
      embedGregVert_ne_lastLab (R.parent w.1) ((rawSubdivideEquiv R w).injective
        (h.trans (rawSubdivideEquiv_inl R w _).symm))
    have hne2 : (.inl (lastLab (n + 1)) : GregVert (n + 2) (rawSubdivideEdge R w).unl) ≠
        rawSubdivideEquiv R w (embedGregVert w.1) := fun h ↦
      embedGregVert_ne_lastLab w.1 ((rawSubdivideEquiv R w).injective
        (h.symm.trans (rawSubdivideEquiv_inl R w _).symm))
    simp [hne1, hne2]

theorem rawSubdivideEdge_props {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawSubdivideEdge R w).impp = R.impp + 1 ∧
      (rawSubdivideEdge R w).degRoot = R.degRoot ∧ (rawSubdivideEdge R w).lead = R.lead := by
  let emb : GregVert (n + 1) R.unl → GregVert (n + 2) (rawSubdivideEdge R w).unl :=
    fun v ↦ rawSubdivideEquiv R w (embedGregVert v)
  have hemb_inj : Function.Injective emb :=
    (rawSubdivideEquiv R w).injective.comp embedGregVert_injective
  have hemb_inl : ∀ i : LabVert (n + 1), emb (.inl i) = .inl (castLabSucc i) := fun i ↦ by
    dsimp [emb]; rw [embedGregVert_inl, rawSubdivideEquiv_inl]
  have hemb_inr : ∀ k : Fin R.unl, isUnlabelled (emb (.inr k)) := fun k ↦ by
    dsimp [emb]; rw [embedGregVert_inr, rawSubdivideEquiv_inr]; exact trivial
  have hnot_range : ∀ v, emb v ≠ .inl (lastLab (n + 1)) := fun v h ↦
    embedGregVert_ne_lastLab v ((rawSubdivideEquiv R w).injective
      (h.trans (rawSubdivideEquiv_inl R w _).symm))
  have hmain := subdivide_geodesic_and_leading R w (rawSubdivideEdge R w) emb hemb_inj
    hemb_inl hemb_inr (.inl (lastLab (n + 1))) hnot_range
    (fun h ↦ lastLab_ne_rootVert n (Sum.inl.inj (h.trans (rawSubdivideEdge R w).root_eq_inl)))
    (fun i ↦ by
      rw [gapPred_inl]
      exact decide_eq_true (by rw [lastLab_val, castLabSucc_val]; have := i.2.2; omega))
    (rawSubdivideEdge_parent_lastLab R w)
    (by dsimp [emb]; rw [rawSubdivideEdge_parent_embed, ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
    (fun v _ hvw ↦ by
      dsimp [emb]; rw [rawSubdivideEdge_parent_embed, ite_eq_right_iff.mpr fun h ↦ absurd h hvw])
    (fun x hx hxm ↦ by
      obtain ⟨y, rfl⟩ := (rawSubdivideEquiv R w).surjective x
      induction y using gregVert_cases_embed with
      | h_emb v => dsimp only [emb] at hx; exact absurd rfl (hx v)
      | h_last => rw [rawSubdivideEquiv_inl] at hxm; exact absurd rfl hxm)
  have himp : (rawSubdivideEdge R w).isImproperParent (.inl (lastLab (n + 1))) := by
    rw [(rawSubdivideEdge R w).isImproperParent_iff]; refine ⟨lastLab (n + 1), rfl, ?_⟩
    rw [beta_eq_of_descendants_iff hmain.2.1]
    have := (R.betaVert w.1).2.2; change (R.betaVert w.1).1 ≠ n + 2; omega
  obtain ⟨hi, hl⟩ := improper_last_props
    (fun i ↦ by rw [← hemb_inl i]; exact hmain.1 (.inl i)) hmain.2.2.1 himp
  exact ⟨hi, hmain.2.2.2, hl⟩

private noncomputable def branchParent {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    GregVert (n + 2) (R.unl + 1) → GregVert (n + 2) (R.unl + 1) :=
  onGregVertSucc (fun v ↦ if v = w.1 then .inr (Fin.last R.unl) else embedGregVertSucc (R.parent v))
    (embedGregVertSucc (R.parent w.1)) (.inr (Fin.last R.unl))

/-- Subdivide the parent edge of `w` in `R` with a new unlabelled vertex and attach `n + 2` as its
leaf child. -/
noncomputable def rawBranchEdge {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) : RawGregTree (n + 2) :=
  RawGregTree.ofParentMap (Nat.le_add_left 1 (n + 1)) (R.unl + 1) (branchParent R w)
    (by have h1 : (.inl (rootVert R.one_le) : GregVert (n + 1) R.unl) ≠ w.1 := by
          rw [← R.root_eq_inl]; exact w.2.symm
        have h2 : R.parent (.inl (rootVert R.one_le)) = .inl (rootVert R.one_le) := by
          rw [← R.root_eq_inl, R.parent_root]
        rw [branchParent, ← castLabSucc_rootVert R.one_le, ← embedGregVertSucc_inl,
          onGregVertSucc_embed, ite_eq_right_iff.mpr fun h ↦ absurd h h1, h2,
          embedGregVertSucc_inl, castLabSucc_rootVert])
    (exists_iterate_eq_of_rank
      (onGregVertSucc (fun v ↦ 2 * R.graph.dist R.root v)
        (2 * R.graph.dist R.root (R.parent w.1) + 1)
        (2 * R.graph.dist R.root (R.parent w.1) + 2))
      (gregVert_cases_embedSucc (fun v hv ↦ by
        have hv' : v ≠ R.root := fun h ↦ hv (by rw [h, R.root_eq_inl, embedGregVertSucc_inl]; rfl)
        have hd := R.dist_root_parent_add_one hv'
        rw [branchParent, onGregVertSucc_embed, onGregVertSucc_embed]; split_ifs with hvw
        · subst hvw; rw [onGregVertSucc_mid]; omega
        · rw [onGregVertSucc_embed]; omega)
      (fun _ ↦ by
        rw [branchParent, onGregVertSucc_mid, onGregVertSucc_mid, onGregVertSucc_embed]; omega)
      fun _ ↦ by
        rw [branchParent, onGregVertSucc_last, onGregVertSucc_last, onGregVertSucc_mid]; omega))
    (fun k ↦ by
      by_cases hk : k.1 < R.unl
      · let k₀ : Fin R.unl := ⟨k.1, hk⟩; rw [show k = k₀.castSucc from Fin.ext rfl]
        exact two_le_preimage_modify (R.two_le_card_children_inr k₀) embedGregVertSucc
          embedGregVertSucc_injective w.1 (.inr (Fin.last R.unl)) embedGregVertSucc_ne_inr_last
          (fun hw ↦ ⟨Sum.inr_ne_inl, by
            rw [R.mem_children_iff_parent] at hw
            rw [branchParent, onGregVertSucc_mid, hw.2, embedGregVertSucc_inr]⟩)
          (fun u hu huw ↦ by
            rw [R.mem_children_iff_parent] at hu
            exact ⟨fun h ↦ hu.1 (embedGregVertSucc_injective
                (h.trans (by rw [R.root_eq_inl, embedGregVertSucc_inl]; rfl))),
              by rw [branchParent, onGregVertSucc_embed]; simp [huw, hu.2]⟩)
      · rw [eq_finLast_of_not_lt hk]
        have hsub : ({.inl (lastLab (n + 1)), embedGregVertSucc w.1} :
            Set (GregVert (n + 2) (R.unl + 1))) ⊆
            {x | x ≠ .inl (rootVert (Nat.le_add_left 1 (n + 1))) ∧
              branchParent R w x = .inr (Fin.last R.unl)} := by
          rintro x (rfl | rfl)
          · exact ⟨fun h ↦ lastLab_ne_rootVert n (Sum.inl.inj h),
              by rw [branchParent, onGregVertSucc_last]⟩
          · exact ⟨fun h ↦ w.2 (embedGregVertSucc_injective
                (h.trans (by rw [R.root_eq_inl, embedGregVertSucc_inl]; rfl))),
              by rw [branchParent, onGregVertSucc_embed]; simp⟩
        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair (embedGregVertSucc_ne_lastLab w.1).symm] at hc)

@[simp] theorem rawBranchEdge_unl {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawBranchEdge R w).unl = R.unl + 1 := by
  rw [rawBranchEdge, RawGregTree.ofParentMap_unl]

/-- Canonical identification between `Fin (R.unl + 1)` and `Fin (rawBranchEdge R w).unl`. -/
noncomputable def rawBranchUnlEquiv {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    Fin (R.unl + 1) ≃ Fin (rawBranchEdge R w).unl :=
  RawGregTree.ofParentMapUnlEquiv ..

/-- Canonical vertex-type equivalence for `rawBranchEdge`. -/
noncomputable def rawBranchEquiv {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    GregVert (n + 2) (R.unl + 1) ≃ GregVert (n + 2) (rawBranchEdge R w).unl :=
  RawGregTree.ofParentMapEquiv ..

@[simp] theorem rawBranchEquiv_inl {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (j : LabVert (n + 2)) :
    rawBranchEquiv R w (.inl j) = .inl j :=
  RawGregTree.ofParentMapEquiv_inl _ _ (branchParent R w) _ _ _ j

@[simp] theorem rawBranchEquiv_inr {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (k : Fin (R.unl + 1)) :
    rawBranchEquiv R w (.inr k) = .inr (rawBranchUnlEquiv R w k) :=
  RawGregTree.ofParentMapEquiv_inr _ _ (branchParent R w) _ _ _ k

theorem rawBranchEquiv_root {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    rawBranchEquiv R w (embedGregVertSucc R.root) = (rawBranchEdge R w).root := by
  rw [R.root_eq_inl, (rawBranchEdge R w).root_eq_inl, embedGregVertSucc_inl, rawBranchEquiv_inl]
  rfl

theorem rawBranchEdge_parent_embed {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) (v : GregVert (n + 1) R.unl) :
    (rawBranchEdge R w).parent (rawBranchEquiv R w (embedGregVertSucc v)) =
      if v = w.1 then rawBranchEquiv R w (.inr (Fin.last R.unl))
      else rawBranchEquiv R w (embedGregVertSucc (R.parent v)) := by
  have h : (rawBranchEdge R w).parent (rawBranchEquiv R w (embedGregVertSucc v)) =
      rawBranchEquiv R w (branchParent R w (embedGregVertSucc v)) :=
    RawGregTree.ofParentMap_parent_equiv _ _ (branchParent R w) _ _ _ (embedGregVertSucc v)
  rw [h, branchParent, onGregVertSucc_embed]
  split_ifs <;> rfl

theorem rawBranchEdge_parent_inr_last {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawBranchEdge R w).parent (rawBranchEquiv R w (.inr (Fin.last R.unl))) =
      rawBranchEquiv R w (embedGregVertSucc (R.parent w.1)) := by
  have h : (rawBranchEdge R w).parent (rawBranchEquiv R w (.inr (Fin.last R.unl))) =
      rawBranchEquiv R w (branchParent R w (.inr (Fin.last R.unl))) :=
    RawGregTree.ofParentMap_parent_equiv _ _ (branchParent R w) _ _ _ (.inr (Fin.last R.unl))
  rw [h, branchParent, onGregVertSucc_mid]

theorem rawBranchEdge_parent_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawBranchEdge R w).parent (.inl (lastLab (n + 1))) =
      rawBranchEquiv R w (.inr (Fin.last R.unl)) := by
  have h : (rawBranchEdge R w).parent (rawBranchEquiv R w (.inl (lastLab (n + 1)))) =
      rawBranchEquiv R w (branchParent R w (.inl (lastLab (n + 1)))) :=
    RawGregTree.ofParentMap_parent_equiv _ _ (branchParent R w) _ _ _ (.inl (lastLab (n + 1)))
  rw [← rawBranchEquiv_inl R w (lastLab (n + 1)), h, branchParent, onGregVertSucc_last]

theorem rawBranchEdge_children_lastLab {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawBranchEdge R w).children (.inl (lastLab (n + 1))) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, rfl⟩ := (rawBranchEquiv R w).surjective x
  induction y using gregVert_cases_embedSucc with
  | h_emb v =>
    rw [(rawBranchEdge R w).mem_children_iff_parent, rawBranchEdge_parent_embed] at hx
    split_ifs at hx with hvw
    · exact absurd ((rawBranchEquiv R w).injective
        (hx.2.trans (rawBranchEquiv_inl R w _).symm)) Sum.inr_ne_inl
    · exact embedGregVertSucc_ne_lastLab _ ((rawBranchEquiv R w).injective
        (hx.2.trans (rawBranchEquiv_inl R w _).symm))
  | h_mid =>
    rw [(rawBranchEdge R w).mem_children_iff_parent, rawBranchEdge_parent_inr_last] at hx
    exact embedGregVertSucc_ne_lastLab _ ((rawBranchEquiv R w).injective
      (hx.2.trans (rawBranchEquiv_inl R w _).symm))
  | h_last =>
    rw [rawBranchEquiv_inl, (rawBranchEdge R w).mem_children_iff_parent,
      rawBranchEdge_parent_lastLab] at hx
    exact absurd ((rawBranchEquiv R w).injective
      (hx.2.trans (rawBranchEquiv_inl R w _).symm)) Sum.inr_ne_inl

theorem rawBranchEdge_children_inr_last {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawBranchEdge R w).children (rawBranchEquiv R w (.inr (Fin.last R.unl))) =
      {.inl (lastLab (n + 1)), rawBranchEquiv R w (embedGregVertSucc w.1)} := by
  ext x
  obtain ⟨y, rfl⟩ := (rawBranchEquiv R w).surjective x
  induction y using gregVert_cases_embedSucc with
  | h_emb v =>
    rw [(rawBranchEdge R w).mem_children_iff_parent, Finset.mem_insert, Finset.mem_singleton,
      rawBranchEdge_parent_embed, (rawBranchEquiv R w).injective.eq_iff,
      embedGregVertSucc_injective.eq_iff]
    have hne_last : rawBranchEquiv R w (embedGregVertSucc v) ≠ .inl (lastLab (n + 1)) := fun h ↦
      embedGregVertSucc_ne_lastLab v ((rawBranchEquiv R w).injective
        (h.trans (rawBranchEquiv_inl R w _).symm))
    simp only [hne_last, false_or]
    by_cases hvw : v = w.1
    · subst hvw
      have hne : rawBranchEquiv R w (embedGregVertSucc w.1) ≠ (rawBranchEdge R w).root :=
        fun h ↦ w.2 (embedGregVertSucc_injective ((rawBranchEquiv R w).injective
          (h.trans (rawBranchEquiv_root R w).symm)))
      simp [hne]
    · have hne_mid : rawBranchEquiv R w (embedGregVertSucc (R.parent v)) ≠
          rawBranchEquiv R w (.inr (Fin.last R.unl)) := fun h ↦
        embedGregVertSucc_ne_inr_last (R.parent v) ((rawBranchEquiv R w).injective h)
      simp only [hvw, ↓reduceIte, hne_mid, and_false]
  | h_mid =>
    rw [(rawBranchEdge R w).mem_children_iff_parent, Finset.mem_insert, Finset.mem_singleton,
      rawBranchEdge_parent_inr_last, (rawBranchEquiv R w).injective.eq_iff]
    have hne1 : rawBranchEquiv R w (.inr (Fin.last R.unl)) ≠ .inl (lastLab (n + 1)) := fun h ↦
      Sum.inr_ne_inl ((rawBranchEquiv R w).injective (h.trans (rawBranchEquiv_inl R w _).symm))
    have hne2 : rawBranchEquiv R w (.inr (Fin.last R.unl)) ≠
        rawBranchEquiv R w (embedGregVertSucc w.1) := fun h ↦
      (embedGregVertSucc_ne_inr_last w.1).symm ((rawBranchEquiv R w).injective h)
    simp only [hne1, hne2, embedGregVertSucc_ne_inr_last, and_false, or_self]
  | h_last =>
    rw [rawBranchEquiv_inl, (rawBranchEdge R w).mem_children_iff_parent, Finset.mem_insert,
      rawBranchEdge_parent_lastLab]
    have hne : (.inl (lastLab (n + 1)) : GregVert (n + 2) (rawBranchEdge R w).unl) ≠
        (rawBranchEdge R w).root := fun h ↦
      lastLab_ne_rootVert n (Sum.inl.inj (h.trans (rawBranchEdge R w).root_eq_inl))
    simp [hne]

theorem rawBranchEdge_deg_inr_last {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    ((rawBranchEdge R w).graph.neighborSet (rawBranchEquiv R w (.inr (Fin.last R.unl)))).ncard =
      3 := by
  have hne_root : rawBranchEquiv R w (.inr (Fin.last R.unl)) ≠ (rawBranchEdge R w).root := by
    rw [rawBranchEquiv_inr]; exact ((rawBranchEdge R w).root_ne_inr _).symm
  have hne_pair : (.inl (lastLab (n + 1)) : GregVert (n + 2) (rawBranchEdge R w).unl) ≠
      rawBranchEquiv R w (embedGregVertSucc w.1) := fun h ↦
    embedGregVertSucc_ne_lastLab w.1 ((rawBranchEquiv R w).injective
      (h.symm.trans (rawBranchEquiv_inl R w _).symm))
  rw [(rawBranchEdge R w).ncard_neighborSet_eq_one_add_card_children hne_root,
    rawBranchEdge_children_inr_last, Finset.card_pair hne_pair]

theorem rawBranchEdge_props {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ R.root}) :
    (rawBranchEdge R w).impp = R.impp ∧
      (rawBranchEdge R w).degRoot = R.degRoot ∧ (rawBranchEdge R w).lead = R.lead := by
  let emb : GregVert (n + 1) R.unl → GregVert (n + 2) (rawBranchEdge R w).unl :=
    fun v ↦ rawBranchEquiv R w (embedGregVertSucc v)
  have hemb_inj : Function.Injective emb :=
    (rawBranchEquiv R w).injective.comp embedGregVertSucc_injective
  have hemb_inl : ∀ i : LabVert (n + 1), emb (.inl i) = .inl (castLabSucc i) := fun i ↦ by
    dsimp [emb]; rw [embedGregVertSucc_inl, rawBranchEquiv_inl]
  have hemb_inr : ∀ k : Fin R.unl, isUnlabelled (emb (.inr k)) := fun k ↦ by
    dsimp [emb]; rw [embedGregVertSucc_inr, rawBranchEquiv_inr]; exact trivial
  let mid := rawBranchEquiv R w (.inr (Fin.last R.unl))
  have hmid_ne : ∀ v, emb v ≠ mid := fun v h ↦
    embedGregVertSucc_ne_inr_last v ((rawBranchEquiv R w).injective h)
  have hmid_ne_root : mid ≠ (rawBranchEdge R w).root := by
    dsimp [mid]; rw [rawBranchEquiv_inr]; exact ((rawBranchEdge R w).root_ne_inr _).symm
  have hmain := subdivide_geodesic_and_leading R w (rawBranchEdge R w) emb hemb_inj
    hemb_inl hemb_inr mid hmid_ne hmid_ne_root
    (fun i ↦ by dsimp [mid]; rw [rawBranchEquiv_inr, gapPred_inr])
    (rawBranchEdge_parent_inr_last R w)
    (by dsimp [emb, mid]
        rw [rawBranchEdge_parent_embed, ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
    (fun v _ hvw ↦ by
      dsimp [emb]; rw [rawBranchEdge_parent_embed, ite_eq_right_iff.mpr fun h ↦ absurd h hvw])
    (fun x hx hxm ↦ by
      obtain ⟨y, rfl⟩ := (rawBranchEquiv R w).surjective x
      induction y using gregVert_cases_embedSucc with
      | h_emb v => dsimp only [emb] at hx; exact absurd rfl (hx v)
      | h_mid => dsimp only [mid] at hxm; exact absurd rfl hxm
      | h_last =>
        rw [rawBranchEquiv_inl, rawBranchEdge_parent_lastLab]
        exact hmid_ne_root)
  have hnot_imp := not_impp_last_of_leaf (rawBranchEdge_children_lastLab R w)
  have hnot_lead : ¬ (rawBranchEdge R w).isLeading (lastLab (n + 1)) :=
    (rawBranchEdge R w).not_isLeading_of_parent_inr
      ((rawBranchEdge_parent_lastLab R w).trans (rawBranchEquiv_inr R w _)) (by
        have hb : (rawBranchEdge R w).beta (.inr (rawBranchUnlEquiv R w (Fin.last R.unl))) =
            R.beta w.1 := by
          rw [← rawBranchEquiv_inr]
          exact beta_eq_of_descendants_iff hmain.2.1
        rw [hb]; have := (R.betaVert w.1).2.2; change (R.betaVert w.1).1 < n + 2; omega)
  exact ⟨(impp_eq_of_beta_preserve (fun i ↦ by rw [← hemb_inl i]; exact hmain.1 (.inl i))
      (fun h ↦ absurd h hnot_imp) (fun _ ↦ rfl)).trans (Nat.add_zero _),
    hmain.2.2.2, (lead_eq_of_isLeading_preserve hmain.2.2.1
      (fun h ↦ absurd h hnot_lead) (fun _ ↦ rfl)).trans (Nat.add_zero _)⟩

end SubdivideAndBranch

/-! ### 2. Raw Dispatch, Rigidity Injectivity, and Extraction Inverse -/

section RawBijection

/-- Raw choice parameter specifying how vertex `n + 2` is inserted into a `RawGregTree (n + 1)`
with `u` unlabelled vertices. -/
inductive RawChoice (n u : ℕ) : Type
  /-- Attach `n + 2` as a leaf child of `target`. -/
  | addLeaf (target : GregVert (n + 1) u)
  /-- Relabel the unlabelled vertex `k` with `n + 2`. -/
  | relabelUnl (k : Fin u)
  /-- Subdivide the parent edge of `w` with `n + 2`. -/
  | subdivideEdge (w : {v : GregVert (n + 1) u // v ≠ .inl (rootVert (Nat.le_add_left 1 n))})
  /-- Subdivide the parent edge of `w` with a new unlabelled vertex and attach `n + 2` as its
  child. -/
  | branchEdge (w : {v : GregVert (n + 1) u // v ≠ .inl (rootVert (Nat.le_add_left 1 n))})

/-- Apply one of the four raw insertion operations to a `RawGregTree (n + 1)`. -/
noncomputable def rawInsert {n : ℕ} (R : RawGregTree (n + 1)) :
    RawChoice n R.unl → RawGregTree (n + 2)
  | .addLeaf t => rawAddLeaf R t
  | .relabelUnl k => rawRelabelUnl R k
  | .subdivideEdge w => rawSubdivideEdge R ⟨w.1, by rw [R.root_eq_inl]; exact w.2⟩
  | .branchEdge w => rawBranchEdge R ⟨w.1, by rw [R.root_eq_inl]; exact w.2⟩

/-- Definitional characterization of `rawInsert`. -/
theorem rawInsert_def {n : ℕ} (R : RawGregTree (n + 1)) (ch : RawChoice n R.unl) :
    rawInsert R ch = match ch with
      | .addLeaf t => rawAddLeaf R t
      | .relabelUnl k => rawRelabelUnl R k
      | .subdivideEdge w => rawSubdivideEdge R ⟨w.1, by rw [R.root_eq_inl]; exact w.2⟩
      | .branchEdge w => rawBranchEdge R ⟨w.1, by rw [R.root_eq_inl]; exact w.2⟩ := by
  cases ch <;> rfl

@[simp] theorem rawInsert_addLeaf_def {n : ℕ} (R : RawGregTree (n + 1))
    (t : GregVert (n + 1) R.unl) : rawInsert R (.addLeaf t) = rawAddLeaf R t := by rfl

@[simp] theorem rawInsert_relabelUnl_def {n : ℕ} (R : RawGregTree (n + 1)) (k : Fin R.unl) :
    rawInsert R (.relabelUnl k) = rawRelabelUnl R k := by rfl

@[simp] theorem rawInsert_subdivideEdge_def {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ .inl (rootVert (Nat.le_add_left 1 n))}) :
    rawInsert R (.subdivideEdge w) =
      rawSubdivideEdge R ⟨w.1, by rw [R.root_eq_inl]; exact w.2⟩ := by rfl

@[simp] theorem rawInsert_branchEdge_def {n : ℕ} (R : RawGregTree (n + 1))
    (w : {v : GregVert (n + 1) R.unl // v ≠ .inl (rootVert (Nat.le_add_left 1 n))}) :
    rawInsert R (.branchEdge w) =
      rawBranchEdge R ⟨w.1, by rw [R.root_eq_inl]; exact w.2⟩ := by rfl

@[simp] theorem rawInsert_unl {n : ℕ} (R : RawGregTree (n + 1)) (ch : RawChoice n R.unl) :
    (rawInsert R ch).unl = match ch with
      | .addLeaf _ => R.unl
      | .relabelUnl _ => R.unl - 1
      | .subdivideEdge _ => R.unl
      | .branchEdge _ => R.unl + 1 := by
  cases ch <;> simp

/-- Exact shifts of `unl`, `impp`, `degRoot`, and `lead` under `rawInsert`. -/
theorem rawInsert_props {n : ℕ} (R : RawGregTree (n + 1)) (ch : RawChoice n R.unl) :
    match ch with
    | .addLeaf t =>
        (rawInsert R ch).unl = R.unl ∧ (rawInsert R ch).impp = R.impp ∧
          (rawInsert R ch).degRoot = R.degRoot + (if t = R.root then 1 else 0) ∧
          (rawInsert R ch).lead = R.lead + if isLabelled t then 1 else 0
    | .relabelUnl _ =>
        (rawInsert R ch).unl = R.unl - 1 ∧ (rawInsert R ch).impp = R.impp + 1 ∧
          (rawInsert R ch).degRoot = R.degRoot ∧ (rawInsert R ch).lead = R.lead
    | .subdivideEdge _ =>
        (rawInsert R ch).unl = R.unl ∧ (rawInsert R ch).impp = R.impp + 1 ∧
          (rawInsert R ch).degRoot = R.degRoot ∧ (rawInsert R ch).lead = R.lead
    | .branchEdge _ =>
        (rawInsert R ch).unl = R.unl + 1 ∧ (rawInsert R ch).impp = R.impp ∧
          (rawInsert R ch).degRoot = R.degRoot ∧ (rawInsert R ch).lead = R.lead := by
  cases ch with
  | addLeaf t => exact ⟨rawAddLeaf_unl R t, rawAddLeaf_props R t⟩
  | relabelUnl k => exact ⟨rawRelabelUnl_unl R k, rawRelabelUnl_props R k⟩
  | subdivideEdge w => exact ⟨rawSubdivideEdge_unl R _, rawSubdivideEdge_props R _⟩
  | branchEdge w => exact ⟨rawBranchEdge_unl R _, rawBranchEdge_props R _⟩

/-- Transport a `RawChoice n u₁` across a reindexing `f : Fin u₁ ≃ Fin u₂` of unlabelled
vertices. -/
def mapChoice {n u₁ u₂ : ℕ} (f : Fin u₁ ≃ Fin u₂) : RawChoice n u₁ → RawChoice n u₂
  | .addLeaf t => .addLeaf ((Equiv.sumCongr (Equiv.refl _) f) t)
  | .relabelUnl k => .relabelUnl (f k)
  | .subdivideEdge w => .subdivideEdge ⟨(Equiv.sumCongr (Equiv.refl _) f) w.1, by
      rcases w with ⟨_ | _, hw⟩
      exacts [fun h ↦ hw (congrArg Sum.inl (Sum.inl.inj h)), fun h ↦ nomatch h]⟩
  | .branchEdge w => .branchEdge ⟨(Equiv.sumCongr (Equiv.refl _) f) w.1, by
      rcases w with ⟨_ | _, hw⟩
      exacts [fun h ↦ hw (congrArg Sum.inl (Sum.inl.inj h)), fun h ↦ nomatch h]⟩

@[simp] theorem mapChoice_refl {n u : ℕ} (ch : RawChoice n u) :
    mapChoice (Equiv.refl (Fin u)) ch = ch := by
  cases ch with
  | addLeaf t => rcases t with i | k <;> rfl
  | relabelUnl k => rfl
  | subdivideEdge w =>
    simp only [mapChoice, RawChoice.subdivideEdge.injEq]
    rcases w with ⟨_ | _, hw⟩ <;> rfl
  | branchEdge w =>
    simp only [mapChoice, RawChoice.branchEdge.injEq]
    rcases w with ⟨_ | _, hw⟩ <;> rfl

theorem mapChoice_trans {n u₁ u₂ u₃ : ℕ} (f : Fin u₁ ≃ Fin u₂) (g : Fin u₂ ≃ Fin u₃)
    (ch : RawChoice n u₁) :
    mapChoice (f.trans g) ch = mapChoice g (mapChoice f ch) := by
  cases ch with
  | addLeaf t => rcases t with i | k <;> rfl
  | relabelUnl k => rfl
  | subdivideEdge w =>
    simp only [mapChoice, RawChoice.subdivideEdge.injEq]
    rcases w with ⟨_ | _, hw⟩ <;> rfl
  | branchEdge w =>
    simp only [mapChoice, RawChoice.branchEdge.injEq]
    rcases w with ⟨_ | _, hw⟩ <;> rfl

private def extendLastEquiv {u₁ u₂ : ℕ} (f : Fin u₁ ≃ Fin u₂) : Fin (u₁ + 1) ≃ Fin (u₂ + 1) where
  toFun k := if hk : k.1 < u₁ then (f ⟨k.1, hk⟩).castSucc else Fin.last u₂
  invFun k := if hk : k.1 < u₂ then (f.symm ⟨k.1, hk⟩).castSucc else Fin.last u₁
  left_inv k := by
    by_cases hk : k.1 < u₁; · simp [hk, (f ⟨k.1, hk⟩).2]
    · have hk' : k = Fin.last u₁ :=
        Fin.ext (by have := k.2; rw [Fin.val_last]; change k.1 < u₁ + 1 at this; omega)
      subst hk'; simp [Fin.val_last]
  right_inv k := by
    by_cases hk : k.1 < u₂; · simp [hk, (f.symm ⟨k.1, hk⟩).2]
    · have hk' : k = Fin.last u₂ :=
        Fin.ext (by have := k.2; rw [Fin.val_last]; change k.1 < u₂ + 1 at this; omega)
      subst hk'; simp [Fin.val_last]

private def restrictLastEquiv {u₁ u₂ : ℕ} (F : Fin (u₁ + 1) ≃ Fin (u₂ + 1))
    (hlast : F (Fin.last u₁) = Fin.last u₂) : Fin u₁ ≃ Fin u₂ :=
  have hlt : ∀ k : Fin u₁, (F k.castSucc).1 < u₂ := fun k ↦ by
    have hne : F k.castSucc ≠ Fin.last u₂ :=
      fun h ↦ Fin.castSucc_ne_last k (F.injective (h.trans hlast.symm))
    have h2 : (F k.castSucc).1 ≠ u₂ := fun h ↦ hne (Fin.ext (by simp [h]))
    have := (F k.castSucc).2; omega
  have hlt' : ∀ k : Fin u₂, (F.symm k.castSucc).1 < u₁ := fun k ↦ by
    have hne : F.symm k.castSucc ≠ Fin.last u₁ := fun h ↦
      Fin.castSucc_ne_last k (F.symm.injective (h.trans (F.symm_apply_eq.mpr hlast.symm).symm))
    have h2 : (F.symm k.castSucc).1 ≠ u₁ := fun h ↦ hne (Fin.ext (by simp [h]))
    have := (F.symm k.castSucc).2; omega
  { toFun := fun k ↦ ⟨(F k.castSucc).1, hlt k⟩
    invFun := fun k ↦ ⟨(F.symm k.castSucc).1, hlt' k⟩
    left_inv := fun k ↦ Fin.ext <| by
      have hc : (⟨(F k.castSucc).1, hlt k⟩ : Fin u₂).castSucc = F k.castSucc := Fin.ext rfl
      dsimp only; rw [hc, F.symm_apply_apply]; rfl
    right_inv := fun k ↦ Fin.ext <| by
      have hc : (⟨(F.symm k.castSucc).1, hlt' k⟩ : Fin u₁).castSucc = F.symm k.castSucc :=
        Fin.ext rfl
      dsimp only; rw [hc, F.apply_symm_apply]; rfl }

private theorem iso_sumCongr_parent {n : ℕ} {R₁ R₂ : RawGregTree (n + 1)}
    (e : R₁.graph ≃g R₂.graph) (he : ∀ i : LabVert (n + 1), e (.inl i) = .inl i)
    (v : GregVert (n + 1) R₁.unl) :
    R₂.parent (Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) v) =
      Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) (R₁.parent v) := by
  have he_eq : ∀ u : GregVert (n + 1) R₁.unl,
      e u = Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) u :=
    fun | .inl i => he i | .inr k => R₁.map_inr_eq_inr_isoUnlEquiv e he k
  rw [← he_eq, ← he_eq, R₁.iso_parent_eq e he v]

private theorem rawAddLeaf_iso_of_iso {n : ℕ} {R₁ R₂ : RawGregTree (n + 1)}
    (e : R₁.graph ≃g R₂.graph) (he : ∀ i : LabVert (n + 1), e (.inl i) = .inl i)
    (target : GregVert (n + 1) R₁.unl) :
    (rawAddLeaf R₁ target).Iso
      (rawAddLeaf R₂ (Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) target)) := by
  let f := R₁.isoUnlEquiv e he
  let target₂ := Equiv.sumCongr (Equiv.refl _) f target
  have hf_par := iso_sumCongr_parent e he
  let F : GregVert (n + 2) (rawAddLeaf R₁ target).unl ≃
      GregVert (n + 2) (rawAddLeaf R₂ target₂).unl :=
    (rawAddLeafEquiv R₁ target).symm.trans
      ((Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) f).trans (rawAddLeafEquiv R₂ target₂))
  have hF_inl : ∀ j : LabVert (n + 2), F (.inl j) = .inl j := fun j ↦ by
    dsimp only [F, Equiv.trans_apply]
    rw [(rawAddLeafEquiv R₁ target).symm_apply_eq.mpr (rawAddLeafEquiv_inl R₁ target j).symm]
    simp
  have hF_emb : ∀ v : GregVert (n + 1) R₁.unl,
      F (rawAddLeafEquiv R₁ target (embedGregVert v)) =
        rawAddLeafEquiv R₂ target₂ (embedGregVert (Equiv.sumCongr (Equiv.refl _) f v)) := by
    intro v; dsimp only [F, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    rcases v with i | k <;> simp
  refine (RawGregTree.iso_iff _ _).mpr
    ⟨RawGregTree.isoOfParentComm F fun x ↦ ?_, fun j ↦ by simp [hF_inl j]⟩
  obtain ⟨y, rfl⟩ := (rawAddLeafEquiv R₁ target).surjective x
  induction y using gregVert_cases_embed with
  | h_emb v => rw [hF_emb, rawAddLeaf_parent_embed, rawAddLeaf_parent_embed, hf_par, hF_emb]
  | h_last =>
    rw [rawAddLeafEquiv_inl, hF_inl, rawAddLeaf_parent_lastLab, rawAddLeaf_parent_lastLab,
      hF_emb]

private theorem rawSubdivideEdge_iso_of_iso {n : ℕ} {R₁ R₂ : RawGregTree (n + 1)}
    (e : R₁.graph ≃g R₂.graph) (he : ∀ i : LabVert (n + 1), e (.inl i) = .inl i)
    (w : {v : GregVert (n + 1) R₁.unl // v ≠ R₁.root})
    (hw₂ : Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) w.1 ≠ R₂.root) :
    (rawSubdivideEdge R₁ w).Iso
      (rawSubdivideEdge R₂ ⟨Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) w.1, hw₂⟩) := by
  let f := R₁.isoUnlEquiv e he
  let w₂ : {v : GregVert (n + 1) R₂.unl // v ≠ R₂.root} :=
    ⟨Equiv.sumCongr (Equiv.refl _) f w.1, hw₂⟩
  have hf_par := iso_sumCongr_parent e he
  let F : GregVert (n + 2) (rawSubdivideEdge R₁ w).unl ≃
      GregVert (n + 2) (rawSubdivideEdge R₂ w₂).unl :=
    (rawSubdivideEquiv R₁ w).symm.trans
      ((Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) f).trans (rawSubdivideEquiv R₂ w₂))
  have hF_inl : ∀ j : LabVert (n + 2), F (.inl j) = .inl j := fun j ↦ by
    dsimp only [F, Equiv.trans_apply]
    rw [(rawSubdivideEquiv R₁ w).symm_apply_eq.mpr (rawSubdivideEquiv_inl R₁ w j).symm]; simp
  have hF_emb : ∀ v : GregVert (n + 1) R₁.unl,
      F (rawSubdivideEquiv R₁ w (embedGregVert v)) =
        rawSubdivideEquiv R₂ w₂ (embedGregVert (Equiv.sumCongr (Equiv.refl _) f v)) := by
    intro v; dsimp only [F, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    rcases v with i | k <;> simp
  refine (RawGregTree.iso_iff _ _).mpr
    ⟨RawGregTree.isoOfParentComm F fun x ↦ ?_, fun j ↦ by simp [hF_inl j]⟩
  obtain ⟨y, rfl⟩ := (rawSubdivideEquiv R₁ w).surjective x
  induction y using gregVert_cases_embed with
  | h_emb v =>
    rw [hF_emb, rawSubdivideEdge_parent_embed, rawSubdivideEdge_parent_embed]
    by_cases hvw : v = w.1
    · have hvw' : Equiv.sumCongr (Equiv.refl _) f v = w₂.1 := congrArg _ hvw
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hvw' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hvw h, hF_inl]
    · have hvw' : Equiv.sumCongr (Equiv.refl _) f v ≠ w₂.1 :=
        fun h ↦ hvw ((Equiv.sumCongr (Equiv.refl _) f).injective h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvw',
        ite_eq_right_iff.mpr fun h ↦ absurd h hvw, hF_emb, hf_par]
  | h_last =>
    rw [rawSubdivideEquiv_inl, hF_inl, rawSubdivideEdge_parent_lastLab,
      rawSubdivideEdge_parent_lastLab, hF_emb, hf_par]

private theorem rawBranchEdge_iso_of_iso {n : ℕ} {R₁ R₂ : RawGregTree (n + 1)}
    (e : R₁.graph ≃g R₂.graph) (he : ∀ i : LabVert (n + 1), e (.inl i) = .inl i)
    (w : {v : GregVert (n + 1) R₁.unl // v ≠ R₁.root})
    (hw₂ : Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) w.1 ≠ R₂.root) :
    (rawBranchEdge R₁ w).Iso
      (rawBranchEdge R₂ ⟨Equiv.sumCongr (Equiv.refl _) (R₁.isoUnlEquiv e he) w.1, hw₂⟩) := by
  let f := R₁.isoUnlEquiv e he
  let w₂ : {v : GregVert (n + 1) R₂.unl // v ≠ R₂.root} :=
    ⟨Equiv.sumCongr (Equiv.refl _) f w.1, hw₂⟩
  have hf_par := iso_sumCongr_parent e he
  let F : GregVert (n + 2) (rawBranchEdge R₁ w).unl ≃
      GregVert (n + 2) (rawBranchEdge R₂ w₂).unl :=
    (rawBranchEquiv R₁ w).symm.trans
      ((Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) (extendLastEquiv f)).trans
        (rawBranchEquiv R₂ w₂))
  have hF_inl : ∀ j : LabVert (n + 2), F (.inl j) = .inl j := fun j ↦ by
    dsimp only [F, Equiv.trans_apply]
    rw [(rawBranchEquiv R₁ w).symm_apply_eq.mpr (rawBranchEquiv_inl R₁ w j).symm]; simp
  have hF_emb : ∀ v : GregVert (n + 1) R₁.unl,
      F (rawBranchEquiv R₁ w (embedGregVertSucc v)) =
        rawBranchEquiv R₂ w₂ (embedGregVertSucc (Equiv.sumCongr (Equiv.refl _) f v)) := by
    intro v; dsimp only [F, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    rcases v with i | k
    · simp
    · simp [extendLastEquiv, k.2]
  have hF_mid : F (rawBranchEquiv R₁ w (.inr (Fin.last R₁.unl))) =
      rawBranchEquiv R₂ w₂ (.inr (Fin.last R₂.unl)) := by
    dsimp only [F, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    simp [extendLastEquiv, Fin.val_last]
  refine (RawGregTree.iso_iff _ _).mpr
    ⟨RawGregTree.isoOfParentComm F fun x ↦ ?_, fun j ↦ by simp [hF_inl j]⟩
  obtain ⟨y, rfl⟩ := (rawBranchEquiv R₁ w).surjective x
  induction y using gregVert_cases_embedSucc with
  | h_emb v =>
    rw [hF_emb, rawBranchEdge_parent_embed, rawBranchEdge_parent_embed]
    by_cases hvw : v = w.1
    · have hvw' : Equiv.sumCongr (Equiv.refl _) f v = w₂.1 := congrArg _ hvw
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hvw' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hvw h, hF_mid]
    · have hvw' : Equiv.sumCongr (Equiv.refl _) f v ≠ w₂.1 :=
        fun h ↦ hvw ((Equiv.sumCongr (Equiv.refl _) f).injective h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvw',
        ite_eq_right_iff.mpr fun h ↦ absurd h hvw, hF_emb, hf_par]
  | h_mid =>
    rw [hF_mid, rawBranchEdge_parent_inr_last, rawBranchEdge_parent_inr_last, hF_emb, hf_par]
  | h_last =>
    rw [rawBranchEquiv_inl, hF_inl, rawBranchEdge_parent_lastLab, rawBranchEdge_parent_lastLab,
      hF_mid]

/-- Equivariance of `rawInsert` under label-fixing graph isomorphism. -/
theorem rawInsert_iso_of_iso {n : ℕ} {R₁ R₂ : RawGregTree (n + 1)}
    (e : R₁.graph ≃g R₂.graph) (he : ∀ i : LabVert (n + 1), e (.inl i) = .inl i)
    (ch : RawChoice n R₁.unl) :
    (rawInsert R₁ ch).Iso (rawInsert R₂ (mapChoice (R₁.isoUnlEquiv e he) ch)) := by
  let f := R₁.isoUnlEquiv e he
  have he_eq : ∀ u : GregVert (n + 1) R₁.unl, e u = Equiv.sumCongr (Equiv.refl _) f u :=
    fun | .inl i => he i | .inr k => R₁.map_inr_eq_inr_isoUnlEquiv e he k
  cases ch with
  | addLeaf target => exact rawAddLeaf_iso_of_iso e he target
  | relabelUnl k =>
    let e₁ := relabelIso R₁ k; let e₂ := relabelIso R₂ (f k)
    refine (RawGregTree.iso_iff _ _).mpr ⟨(e₁.trans e).trans e₂.symm, fun j ↦ ?_⟩
    change e₂.symm (e (e₁ (.inl j))) = .inl j
    by_cases hj : j.1 ≤ n + 1
    · rw [show j = castLabSucc ⟨j.1, j.2.1, hj⟩ from Subtype.ext rfl, relabelIso_inl_castLabSucc,
        he _, e₂.symm_apply_eq, relabelIso_inl_castLabSucc]
    · rw [eq_lastLab_of_gt hj, relabelIso_lastLab, he_eq, e₂.symm_apply_eq, relabelIso_lastLab]
      rfl
  | subdivideEdge w =>
    exact rawSubdivideEdge_iso_of_iso e he ⟨w.1, by rw [R₁.root_eq_inl]; exact w.2⟩ _
  | branchEdge w =>
    exact rawBranchEdge_iso_of_iso e he ⟨w.1, by rw [R₁.root_eq_inl]; exact w.2⟩ _

private theorem eq_of_strictMono_parentComm {n : ℕ} {C₁ C₂ : RawGregTree (n + 1)}
    (hC₁ : StrictMono C₁.unlKey) (hC₂ : StrictMono C₂.unlKey) (f : Fin C₁.unl ≃ Fin C₂.unl)
    (hf_par : ∀ v : GregVert (n + 1) C₁.unl,
      C₂.parent (Equiv.sumCongr (Equiv.refl (LabVert (n + 1))) f v) =
        Equiv.sumCongr (Equiv.refl (LabVert (n + 1))) f (C₁.parent v)) :
    ∃ h : C₁ = C₂, ∀ v : GregVert (n + 1) C₁.unl,
      Equiv.sumCongr (Equiv.refl (LabVert (n + 1))) f v = h ▸ v := by
  let e : C₁.graph ≃g C₂.graph :=
    RawGregTree.isoOfParentComm (Equiv.sumCongr (Equiv.refl (LabVert (n + 1))) f) hf_par
  have hC := C₁.eq_of_iso_of_strictMono
    ((RawGregTree.iso_iff _ _).mpr ⟨e, fun j ↦ by simp [e]⟩) hC₁ hC₂
  subst hC; have he_id := C₁.iso_eq_refl e (fun j ↦ by simp [e])
  exact ⟨rfl, fun v ↦ by
    have hv : e v = v := by rw [he_id]; rfl
    simpa [e] using hv⟩

private theorem rawInsert_card_children_lastLab {n : ℕ} (C : RawGregTree (n + 1))
    (ch : RawChoice n C.unl) :
    match ch with
    | .addLeaf _ => ((rawInsert C ch).children (.inl (lastLab (n + 1)))).card = 0
    | .relabelUnl _ => 2 ≤ ((rawInsert C ch).children (.inl (lastLab (n + 1)))).card
    | .subdivideEdge _ => ((rawInsert C ch).children (.inl (lastLab (n + 1)))).card = 1
    | .branchEdge _ => ((rawInsert C ch).children (.inl (lastLab (n + 1)))).card = 0 := by
  cases ch with
  | addLeaf t =>
    change ((rawAddLeaf C t).children (.inl (lastLab (n + 1)))).card = 0
    rw [rawAddLeaf_children_lastLab]; rfl
  | relabelUnl k => exact rawRelabelUnl_two_le_card_children_lastLab C k
  | subdivideEdge w =>
    change ((rawSubdivideEdge C _).children (.inl (lastLab (n + 1)))).card = 1
    rw [rawSubdivideEdge_children_lastLab]; rfl
  | branchEdge w =>
    change ((rawBranchEdge C _).children (.inl (lastLab (n + 1)))).card = 0
    rw [rawBranchEdge_children_lastLab]; rfl

private theorem not_addLeaf_iso_branchEdge {n : ℕ} {A B : RawGregTree (n + 1)}
    {t : GregVert (n + 1) A.unl} {w : {v : GregVert (n + 1) B.unl // v ≠ B.root}}
    (hiso : (rawAddLeaf A t).Iso (rawBranchEdge B w)) : False := by
  obtain ⟨F, hF⟩ := (RawGregTree.iso_iff _ _).mp hiso
  have hp := (rawAddLeaf A t).iso_parent_eq F hF (.inl (lastLab (n + 1)))
  rw [hF, rawAddLeaf_parent_lastLab, rawBranchEdge_parent_lastLab] at hp
  rcases t with i | k
  · rw [embedGregVert_inl, rawAddLeafEquiv_inl, hF, rawBranchEquiv_inr] at hp
    exact Sum.inr_ne_inl hp
  · rw [embedGregVert_inr] at hp
    have hdeg := (rawAddLeaf A (.inr k)).iso_ncard_neighborSet_eq F
      (rawAddLeafEquiv A (.inr k) (.inr k))
    rw [← hp, rawBranchEdge_deg_inr_last] at hdeg
    have := rawAddLeaf_four_le_deg_inr A k
    omega

private theorem relabelUnl_eq_of_iso {n : ℕ} {C₁ C₂ : RawGregTree (n + 1)}
    (hC₁ : StrictMono C₁.unlKey) (hC₂ : StrictMono C₂.unlKey)
    {k₁ : Fin C₁.unl} {k₂ : Fin C₂.unl}
    (hiso : (rawRelabelUnl C₁ k₁).Iso (rawRelabelUnl C₂ k₂)) :
    ∃ _ : C₁ = C₂, HEq k₁ k₂ := by
  obtain ⟨E, hE⟩ := (RawGregTree.iso_iff _ _).mp hiso
  let e : C₁.graph ≃g C₂.graph := (relabelIso C₁ k₁).symm.trans (E.trans (relabelIso C₂ k₂))
  have he : ∀ i : LabVert (n + 1), e (.inl i) = .inl i := fun i ↦ by
    change (relabelIso C₂ k₂) (E ((relabelIso C₁ k₁).symm (.inl i))) = .inl i
    rw [(relabelIso C₁ k₁).symm_apply_eq.mpr (relabelIso_inl_castLabSucc C₁ k₁ i).symm,
      hE, relabelIso_inl_castLabSucc]
  have hC := C₁.eq_of_iso_of_strictMono ((RawGregTree.iso_iff _ _).mpr ⟨e, he⟩) hC₁ hC₂
  subst hC; have he_id := C₁.iso_eq_refl e he
  have hk : k₁ = k₂ := Sum.inr.inj <| by
    have h1 : e (.inr k₁) = .inr k₂ := by
      change (relabelIso C₁ k₂) (E ((relabelIso C₁ k₁).symm (.inr k₁))) = .inr k₂
      rw [(relabelIso C₁ k₁).symm_apply_eq.mpr (relabelIso_lastLab C₁ k₁).symm, hE,
        relabelIso_lastLab]
    rwa [he_id] at h1
  exact ⟨rfl, hk ▸ HEq.rfl⟩

private theorem subdivideEdge_eq_of_iso {n : ℕ} {C₁ C₂ : RawGregTree (n + 1)}
    (hC₁ : StrictMono C₁.unlKey) (hC₂ : StrictMono C₂.unlKey)
    {w₁ : {v : GregVert (n + 1) C₁.unl // v ≠ C₁.root}}
    {w₂ : {v : GregVert (n + 1) C₂.unl // v ≠ C₂.root}}
    (hiso : (rawSubdivideEdge C₁ w₁).Iso (rawSubdivideEdge C₂ w₂)) :
    ∃ _ : C₁ = C₂, HEq w₁.1 w₂.1 := by
  obtain ⟨E, hE⟩ := (RawGregTree.iso_iff _ _).mp hiso
  let R₁' := rawSubdivideEdge C₁ w₁; let R₂' := rawSubdivideEdge C₂ w₂
  let f : Fin C₁.unl ≃ Fin C₂.unl :=
    (rawSubdivideUnlEquiv C₁ w₁).trans
      ((R₁'.isoUnlEquiv E hE).trans (rawSubdivideUnlEquiv C₂ w₂).symm)
  have hE_emb : ∀ v : GregVert (n + 1) C₁.unl,
      E (rawSubdivideEquiv C₁ w₁ (embedGregVert v)) =
        rawSubdivideEquiv C₂ w₂ (embedGregVert (Equiv.sumCongr (Equiv.refl _) f v)) := by
    rintro (i | k)
    · rw [embedGregVert_inl, rawSubdivideEquiv_inl, hE]
      simp
    · rw [embedGregVert_inr, rawSubdivideEquiv_inr, R₁'.map_inr_eq_inr_isoUnlEquiv E hE]
      simp [f]
  have hw_eq : Equiv.sumCongr (Equiv.refl _) f w₁.1 = w₂.1 := by
    have hcs := R₁'.iso_children_eq E hE (.inl (lastLab (n + 1)))
    rw [hE, rawSubdivideEdge_children_lastLab, rawSubdivideEdge_children_lastLab,
      Finset.map_singleton] at hcs
    exact embedGregVert_injective ((rawSubdivideEquiv C₂ w₂).injective
      ((hE_emb w₁.1).symm.trans (Finset.singleton_inj.mp hcs).symm))
  obtain ⟨rfl, hf_id⟩ := eq_of_strictMono_parentComm hC₁ hC₂ f fun v ↦
    embedGregVert_injective <| (rawSubdivideEquiv C₂ w₂).injective <| by
      by_cases hvw : v = w₁.1
      · subst hvw
        have hp := R₁'.iso_parent_eq E hE (.inl (lastLab (n + 1)))
        rw [hE, rawSubdivideEdge_parent_lastLab, rawSubdivideEdge_parent_lastLab, hE_emb] at hp
        rwa [hw_eq]
      · have hvw₂ : Equiv.sumCongr (Equiv.refl _) f v ≠ w₂.1 :=
          fun h ↦ hvw ((Equiv.sumCongr (Equiv.refl _) f).injective (h.trans hw_eq.symm))
        have hp := R₁'.iso_parent_eq E hE (rawSubdivideEquiv C₁ w₁ (embedGregVert v))
        rw [hE_emb, rawSubdivideEdge_parent_embed, rawSubdivideEdge_parent_embed,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvw₂,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvw, hE_emb] at hp
        exact hp
  exact ⟨rfl, ((hf_id w₁.1).symm.trans hw_eq) ▸ HEq.rfl⟩

private theorem addLeaf_eq_of_iso {n : ℕ} {C₁ C₂ : RawGregTree (n + 1)}
    (hC₁ : StrictMono C₁.unlKey) (hC₂ : StrictMono C₂.unlKey)
    {t₁ : GregVert (n + 1) C₁.unl} {t₂ : GregVert (n + 1) C₂.unl}
    (hiso : (rawAddLeaf C₁ t₁).Iso (rawAddLeaf C₂ t₂)) :
    ∃ _ : C₁ = C₂, HEq t₁ t₂ := by
  obtain ⟨E, hE⟩ := (RawGregTree.iso_iff _ _).mp hiso
  let R₁' := rawAddLeaf C₁ t₁; let R₂' := rawAddLeaf C₂ t₂
  let f : Fin C₁.unl ≃ Fin C₂.unl :=
    (rawAddLeafUnlEquiv C₁ t₁).trans
      ((R₁'.isoUnlEquiv E hE).trans (rawAddLeafUnlEquiv C₂ t₂).symm)
  have hE_emb : ∀ v : GregVert (n + 1) C₁.unl,
      E (rawAddLeafEquiv C₁ t₁ (embedGregVert v)) =
        rawAddLeafEquiv C₂ t₂ (embedGregVert (Equiv.sumCongr (Equiv.refl _) f v)) := by
    rintro (i | k)
    · rw [embedGregVert_inl, rawAddLeafEquiv_inl, hE]; simp
    · rw [embedGregVert_inr, rawAddLeafEquiv_inr, R₁'.map_inr_eq_inr_isoUnlEquiv E hE]
      simp [f]
  obtain ⟨rfl, hf_id⟩ := eq_of_strictMono_parentComm hC₁ hC₂ f fun v ↦
    embedGregVert_injective <| (rawAddLeafEquiv C₂ t₂).injective <| by
      have hp := R₁'.iso_parent_eq E hE (rawAddLeafEquiv C₁ t₁ (embedGregVert v))
      rwa [hE_emb, rawAddLeaf_parent_embed, rawAddLeaf_parent_embed, hE_emb] at hp
  have hp := R₁'.iso_parent_eq E hE (.inl (lastLab (n + 1)))
  rw [hE, rawAddLeaf_parent_lastLab, rawAddLeaf_parent_lastLab, hE_emb, hf_id] at hp
  exact ⟨rfl, (embedGregVert_injective ((rawAddLeafEquiv C₁ t₂).injective hp.symm)) ▸ HEq.rfl⟩

private theorem branchEdge_eq_of_iso {n : ℕ} {C₁ C₂ : RawGregTree (n + 1)}
    (hC₁ : StrictMono C₁.unlKey) (hC₂ : StrictMono C₂.unlKey)
    {w₁ : {v : GregVert (n + 1) C₁.unl // v ≠ C₁.root}}
    {w₂ : {v : GregVert (n + 1) C₂.unl // v ≠ C₂.root}}
    (hiso : (rawBranchEdge C₁ w₁).Iso (rawBranchEdge C₂ w₂)) :
    ∃ _ : C₁ = C₂, HEq w₁.1 w₂.1 := by
  obtain ⟨E, hE⟩ := (RawGregTree.iso_iff _ _).mp hiso
  let R₁' := rawBranchEdge C₁ w₁; let R₂' := rawBranchEdge C₂ w₂
  have hmid_eq : E (rawBranchEquiv C₁ w₁ (.inr (Fin.last C₁.unl))) =
      rawBranchEquiv C₂ w₂ (.inr (Fin.last C₂.unl)) := by
    have hp := R₁'.iso_parent_eq E hE (.inl (lastLab (n + 1)))
    rw [hE, rawBranchEdge_parent_lastLab, rawBranchEdge_parent_lastLab] at hp
    exact hp.symm
  let F : Fin (C₁.unl + 1) ≃ Fin (C₂.unl + 1) :=
    (rawBranchUnlEquiv C₁ w₁).trans
      ((R₁'.isoUnlEquiv E hE).trans (rawBranchUnlEquiv C₂ w₂).symm)
  have hF_last : F (Fin.last C₁.unl) = Fin.last C₂.unl := by
    apply Sum.inr.inj
    apply (rawBranchEquiv C₂ w₂).injective
    have hmid' := hmid_eq
    rw [rawBranchEquiv_inr, R₁'.map_inr_eq_inr_isoUnlEquiv E hE, rawBranchEquiv_inr] at hmid'
    simpa [F] using hmid'
  let f := restrictLastEquiv F hF_last
  have hE_emb : ∀ v : GregVert (n + 1) C₁.unl,
      E (rawBranchEquiv C₁ w₁ (embedGregVertSucc v)) =
        rawBranchEquiv C₂ w₂ (embedGregVertSucc (Equiv.sumCongr (Equiv.refl _) f v)) := by
    rintro (i | k)
    · rw [embedGregVertSucc_inl, rawBranchEquiv_inl, hE]; simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, embedGregVertSucc_inr, rawBranchEquiv_inr]
      rw [R₁'.map_inr_eq_inr_isoUnlEquiv E hE]
      congr 1; apply (rawBranchUnlEquiv C₂ w₂).symm.injective
      rw [Equiv.symm_apply_apply]
      change F k.castSucc = (f k).castSucc
      simp [f, restrictLastEquiv]
  have hw_eq : Equiv.sumCongr (Equiv.refl _) f w₁.1 = w₂.1 := by
    have hch_mid := R₁'.iso_children_eq E hE (rawBranchEquiv C₁ w₁ (.inr (Fin.last C₁.unl)))
    rw [hmid_eq, rawBranchEdge_children_inr_last, rawBranchEdge_children_inr_last] at hch_mid
    have hmem : E (rawBranchEquiv C₁ w₁ (embedGregVertSucc w₁.1)) ∈
        ({.inl (lastLab (n + 1)), rawBranchEquiv C₂ w₂ (embedGregVertSucc w₂.1)} :
          Finset (GregVert (n + 2) R₂'.unl)) := by
      rw [hch_mid, Finset.mem_map]
      exact ⟨rawBranchEquiv C₁ w₁ (embedGregVertSucc w₁.1), by simp, rfl⟩
    rw [hE_emb, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hne : rawBranchEquiv C₂ w₂ (embedGregVertSucc (Equiv.sumCongr (Equiv.refl _) f w₁.1)) ≠
        .inl (lastLab (n + 1)) := fun h ↦
      embedGregVertSucc_ne_lastLab _ ((rawBranchEquiv C₂ w₂).injective
        (h.trans (rawBranchEquiv_inl C₂ w₂ _).symm))
    exact embedGregVertSucc_injective ((rawBranchEquiv C₂ w₂).injective (hmem.resolve_left hne))
  obtain ⟨rfl, hf_id⟩ := eq_of_strictMono_parentComm hC₁ hC₂ f fun v ↦
    embedGregVertSucc_injective <| (rawBranchEquiv C₂ w₂).injective <| by
      by_cases hvw : v = w₁.1
      · subst hvw
        have hp := R₁'.iso_parent_eq E hE (rawBranchEquiv C₁ w₁ (.inr (Fin.last C₁.unl)))
        rw [hmid_eq, rawBranchEdge_parent_inr_last, rawBranchEdge_parent_inr_last, hE_emb] at hp
        rwa [hw_eq]
      · have hvw₂ : Equiv.sumCongr (Equiv.refl _) f v ≠ w₂.1 :=
          fun h ↦ hvw ((Equiv.sumCongr (Equiv.refl _) f).injective (h.trans hw_eq.symm))
        have hp := R₁'.iso_parent_eq E hE (rawBranchEquiv C₁ w₁ (embedGregVertSucc v))
        rw [hE_emb, rawBranchEdge_parent_embed, rawBranchEdge_parent_embed,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvw₂,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvw, hE_emb] at hp
        exact hp
  exact ⟨rfl, ((hf_id w₁.1).symm.trans hw_eq) ▸ HEq.rfl⟩

/-- Rigidity injectivity of `rawInsert` on canonical raw Greg trees with `StrictMono unlKey`. -/
theorem rawInsert_eq_of_iso {n : ℕ} {C₁ C₂ : RawGregTree (n + 1)}
    (hC₁ : StrictMono C₁.unlKey) (hC₂ : StrictMono C₂.unlKey)
    {ch₁ : RawChoice n C₁.unl} {ch₂ : RawChoice n C₂.unl}
    (hiso : (rawInsert C₁ ch₁).Iso (rawInsert C₂ ch₂)) : ∃ _ : C₁ = C₂, HEq ch₁ ch₂ := by
  have hcard : ((rawInsert C₁ ch₁).children (.inl (lastLab (n + 1)))).card =
      ((rawInsert C₂ ch₂).children (.inl (lastLab (n + 1)))).card := by
    obtain ⟨E, hE⟩ := (RawGregTree.iso_iff _ _).mp hiso
    have hch := (rawInsert C₁ ch₁).iso_children_eq E hE (.inl (lastLab (n + 1)))
    rw [hE] at hch; rw [hch, Finset.card_map]
  have hc₁ := rawInsert_card_children_lastLab C₁ ch₁
  have hc₂ := rawInsert_card_children_lastLab C₂ ch₂
  cases ch₁ with
  | relabelUnl k₁ =>
    cases ch₂ with
    | addLeaf t₂ => dsimp at hc₁ hc₂; omega
    | subdivideEdge w₂ => dsimp at hc₁ hc₂; omega
    | branchEdge w₂ => dsimp at hc₁ hc₂; omega
    | relabelUnl k₂ =>
      obtain ⟨rfl, hk⟩ := relabelUnl_eq_of_iso hC₁ hC₂ hiso
      obtain rfl : k₁ = k₂ := eq_of_heq hk
      exact ⟨rfl, HEq.rfl⟩
  | subdivideEdge w₁ =>
    cases ch₂ with
    | addLeaf t₂ => dsimp at hc₁ hc₂; omega
    | relabelUnl k₂ => dsimp at hc₁ hc₂; omega
    | branchEdge w₂ => dsimp at hc₁ hc₂; omega
    | subdivideEdge w₂ =>
      obtain ⟨rfl, hw⟩ := subdivideEdge_eq_of_iso hC₁ hC₂ hiso
      have hsub : w₁ = w₂ := Subtype.ext (eq_of_heq hw)
      exact ⟨rfl, hsub ▸ HEq.rfl⟩
  | addLeaf t₁ =>
    cases ch₂ with
    | relabelUnl k₂ => dsimp at hc₁ hc₂; omega
    | subdivideEdge w₂ => dsimp at hc₁ hc₂; omega
    | branchEdge w₂ => exact False.elim (not_addLeaf_iso_branchEdge hiso)
    | addLeaf t₂ =>
      obtain ⟨rfl, ht⟩ := addLeaf_eq_of_iso hC₁ hC₂ hiso
      obtain rfl : t₁ = t₂ := eq_of_heq ht
      exact ⟨rfl, HEq.rfl⟩
  | branchEdge w₁ =>
    cases ch₂ with
    | relabelUnl k₂ => dsimp at hc₁ hc₂; omega
    | subdivideEdge w₂ => dsimp at hc₁ hc₂; omega
    | addLeaf t₂ => exact False.elim (not_addLeaf_iso_branchEdge hiso.symm)
    | branchEdge w₂ =>
      obtain ⟨rfl, hw⟩ := branchEdge_eq_of_iso hC₁ hC₂ hiso
      have hsub : w₁ = w₂ := Subtype.ext (eq_of_heq hw)
      exact ⟨rfl, hsub ▸ HEq.rfl⟩

private theorem restrict_addLeaf {n : ℕ} (R' : RawGregTree (n + 2))
    (hnot : ∀ v : GregVert (n + 1) R'.unl, R'.parent (embedGregVert v) ≠ .inl (lastLab (n + 1)))
    (hcard : ∀ k : Fin R'.unl, 2 ≤ ((R'.children (.inr k)).erase (.inl (lastLab (n + 1)))).card)
    (target : GregVert (n + 1) R'.unl)
    (htarg : R'.parent (.inl (lastLab (n + 1))) = embedGregVert target) :
    ∃ (R : RawGregTree (n + 1)) (ch : RawChoice n R.unl), (rawInsert R ch).Iso R' := by
  let r' : GregVert (n + 1) R'.unl := .inl (rootVert (Nat.le_add_left 1 n))
  have hr'_emb : embedGregVert r' = R'.root := by rw [R'.root_eq_inl, embedGregVert_inl]; rfl
  let p : GregVert (n + 1) R'.unl → GregVert (n + 1) R'.unl :=
    fun v ↦ restrictEmbed (R'.parent (embedGregVert v))
  have hp_emb : ∀ v, embedGregVert (p v) = R'.parent (embedGregVert v) := fun v ↦
    embedGregVert_restrictEmbed (hnot v)
  have hp_root : p r' = r' := embedGregVert_injective <| by rw [hp_emb, hr'_emb, R'.parent_root]
  have hp_iter : ∀ v : GregVert (n + 1) R'.unl, ∃ t : ℕ, p^[t] v = r' :=
    exists_iterate_eq_of_rank (fun v ↦ R'.graph.dist R'.root (embedGregVert v)) fun v hv ↦ by
      have hv' : embedGregVert v ≠ R'.root :=
        fun h ↦ hv (embedGregVert_injective (h.trans hr'_emb.symm))
      rw [hp_emb]; have := R'.dist_root_parent_add_one hv'; omega
  have hdeg : ∀ k : Fin R'.unl,
      2 ≤ {w : GregVert (n + 1) R'.unl | w ≠ r' ∧ p w = .inr k}.ncard := fun k ↦
    two_le_preimage_of_injOn (hcard k) (f := restrictEmbed)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_erase] at hx₁ hx₂
        exact (embedGregVert_restrictEmbed hx₁.1).symm.trans
          ((congrArg embedGregVert heq).trans (embedGregVert_restrictEmbed hx₂.1)))
      fun x hx ↦ by
        obtain ⟨hn, hmem⟩ := Finset.mem_erase.mp hx; rw [R'.mem_children_iff_parent] at hmem
        refine ⟨fun hr ↦ hmem.1 (by rw [← embedGregVert_restrictEmbed hn, hr, hr'_emb]),
          embedGregVert_injective ?_⟩
        rw [hp_emb, embedGregVert_restrictEmbed hn, hmem.2, embedGregVert_inr]
  let R := RawGregTree.ofParentMap (Nat.le_add_left 1 n) R'.unl p hp_root hp_iter hdeg
  let fR : Fin R'.unl ≃ Fin R.unl := RawGregTree.ofParentMapUnlEquiv ..
  let eR : GregVert (n + 1) R'.unl ≃ GregVert (n + 1) R.unl := RawGregTree.ofParentMapEquiv ..
  let target' := eR target
  let phi : GregVert (n + 2) R'.unl ≃ GregVert (n + 2) (rawAddLeaf R target').unl :=
    (Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) fR).trans (rawAddLeafEquiv R target')
  have hphi_inl : ∀ j : LabVert (n + 2), phi (.inl j) = .inl j := fun j ↦ by
    simp [phi]
  have hphi_emb : ∀ v : GregVert (n + 1) R'.unl,
      phi (embedGregVert v) = rawAddLeafEquiv R target' (embedGregVert (eR v)) := by
    rintro (i | k)
    · dsimp only [phi, eR]
      rw [embedGregVert_inl, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply, rawAddLeafEquiv_inl, RawGregTree.ofParentMapEquiv_inl,
        embedGregVert_inl, rawAddLeafEquiv_inl]
    · dsimp only [phi, eR, fR]
      rw [embedGregVert_inr, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        rawAddLeafEquiv_inr, RawGregTree.ofParentMapEquiv_inr, embedGregVert_inr,
        rawAddLeafEquiv_inr]
  have hF_inl : ∀ j : LabVert (n + 2), phi.symm (.inl j) = .inl j := fun j ↦ by
    rw [phi.symm_apply_eq]; exact (hphi_inl j).symm
  have hpar_phi : ∀ y : GregVert (n + 2) R'.unl,
      (rawAddLeaf R target').parent (phi y) = phi (R'.parent y) := by
    refine gregVert_cases_embed (fun v ↦ ?_) ?_
    · rw [hphi_emb, rawAddLeaf_parent_embed, RawGregTree.ofParentMap_parent_equiv, ← hphi_emb,
        hp_emb]
    · rw [hphi_inl, rawAddLeaf_parent_lastLab, ← hphi_emb, htarg]
  refine ⟨R, .addLeaf target', ?_⟩
  rw [rawInsert_addLeaf_def]
  exact (RawGregTree.iso_iff _ _).mpr ⟨(RawGregTree.isoOfParentComm phi hpar_phi).symm,
    fun j ↦ (RawGregTree.isoOfParentComm_symm_apply phi hpar_phi (.inl j)).trans (hF_inl j)⟩

/-- Every raw Greg tree of size `n + 2` arises up to isomorphism from some `rawInsert R ch`. -/
theorem exists_rawInsert_iso_of_raw {n : ℕ} (R' : RawGregTree (n + 2)) :
    ∃ (R : RawGregTree (n + 1)) (ch : RawChoice n R.unl), (rawInsert R ch).Iso R' := by
  classical
  let vMax : GregVert (n + 2) R'.unl := .inl (lastLab (n + 1))
  let r' : GregVert (n + 1) R'.unl := .inl (rootVert (Nat.le_add_left 1 n))
  have hvMax_ne : vMax ≠ R'.root := fun h ↦
    lastLab_ne_rootVert n (Sum.inl.inj (h.trans R'.root_eq_inl))
  have hr'_emb : embedGregVert r' = R'.root := by rw [R'.root_eq_inl, embedGregVert_inl]; rfl
  rcases Nat.lt_trichotomy (R'.children vMax).card 1 with hc0 | hc1 | hge2
  · have hch_empty : R'.children vMax = ∅ := Finset.card_eq_zero.mp (by omega)
    have hpar_ne_vMax : R'.parent vMax ≠ vMax := R'.parent_ne_self_of_ne_root hvMax_ne
    have hnot_ch : ∀ v : GregVert (n + 1) R'.unl, R'.parent (embedGregVert v) ≠ vMax :=
      fun v hv ↦ Finset.notMem_empty (embedGregVert v) <| hch_empty ▸ R'.mem_children_iff_parent.mpr
        ⟨fun hr ↦ hvMax_ne (by rw [← hv, hr, R'.parent_root]), hv⟩
    cases hpar : R'.parent vMax with
    | inl j =>
      have hj_le : j.1 ≤ n + 1 := by
        by_contra hgt; exact hpar_ne_vMax (hpar.trans (congrArg Sum.inl (eq_lastLab_of_gt hgt)))
      refine restrict_addLeaf R' hnot_ch (fun k ↦ ?_) (.inl ⟨j.1, j.2.1, hj_le⟩)
        (hpar.trans (by rw [embedGregVert_inl]; exact congrArg Sum.inl (Subtype.ext rfl)))
      have hnot : vMax ∉ R'.children (.inr k) := fun hm ↦ by
        rw [R'.mem_children_iff_parent, hpar] at hm; exact Sum.inr_ne_inl hm.2.symm
      rw [Finset.erase_eq_self.mpr hnot]; exact R'.two_le_card_children_inr k
    | inr k₀ =>
      by_cases hdeg4 : 4 ≤ (R'.graph.neighborSet (.inr k₀)).ncard
      · refine restrict_addLeaf R' hnot_ch (fun k ↦ ?_) (.inr k₀)
          (hpar.trans (embedGregVert_inr k₀).symm)
        by_cases hk : k = k₀
        · subst hk
          have hcard := R'.ncard_neighborSet_eq_one_add_card_children (R'.root_ne_inr k).symm
          have hpred := Finset.pred_card_le_card_erase (s := R'.children (.inr k)) (a := vMax)
          dsimp only [vMax] at hpred; omega
        · have hnot : vMax ∉ R'.children (.inr k) := fun hmem ↦ by
            rw [R'.mem_children_iff_parent, hpar] at hmem; exact hk (Sum.inr.inj hmem.2.symm)
          rw [Finset.erase_eq_self.mpr hnot]; exact R'.two_le_card_children_inr k
      · have hk₀_deg3 : (R'.graph.neighborSet (.inr k₀)).ncard = 3 := by
          have := R'.deg_ge_three k₀; omega
        have hk₀_card : (R'.children (.inr k₀)).card = 2 := by
          have := R'.ncard_neighborSet_eq_one_add_card_children (R'.root_ne_inr k₀).symm; omega
        have herase_card : ((R'.children (.inr k₀)).erase vMax).card = 1 := by
          rw [Finset.card_erase_of_mem (R'.mem_children_iff_parent.mpr ⟨hvMax_ne, hpar⟩), hk₀_card]
        obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp herase_card
        obtain ⟨hu₀_ne_vMax, hu₀_ch⟩ :=
          Finset.mem_erase.mp (show u₀ ∈ (R'.children (.inr k₀)).erase vMax by rw [hu₀_eq]; simp)
        obtain ⟨hu₀_ne_root, hu₀_par⟩ := R'.mem_children_iff_parent.mp hu₀_ch
        have hu₀_ne_k₀ : u₀ ≠ .inr k₀ := fun h ↦
          R'.parent_ne_self_of_ne_root hu₀_ne_root (hu₀_par.trans h.symm)
        let u := R'.unl - 1
        let E : GregVert (n + 2) (u + 1) ≃ GregVert (n + 2) R'.unl :=
          Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) (finEraseEquiv k₀)
        have hE_inl : ∀ j : LabVert (n + 2), E (.inl j) = .inl j := fun _ ↦ rfl
        have hE_last : E (.inr (Fin.last u)) = .inr k₀ := congrArg Sum.inr (finEraseEquiv_last k₀)
        have hE_emb_ne_vMax : ∀ v, E (embedGregVertSucc v) ≠ vMax := by
          rintro (i | k) h
          · rw [embedGregVertSucc_inl, hE_inl] at h; exact castLabSucc_ne_lastLab i (Sum.inl.inj h)
          · rw [embedGregVertSucc_inr] at h; exact Sum.inr_ne_inl h
        let res : GregVert (n + 2) R'.unl → GregVert (n + 1) u := fun x ↦ restrictSucc (E.symm x)
        have hE_res : ∀ {x}, x ≠ vMax → x ≠ .inr k₀ → E (embedGregVertSucc (res x)) = x :=
          fun {x} hx1 hx2 ↦ by
            have hl : E.symm x ≠ .inl (lastLab (n + 1)) := fun h ↦ hx1 (E.symm_apply_eq.mp h)
            have hm : E.symm x ≠ .inr (Fin.last u) := fun h ↦
              hx2 (E.symm_apply_eq.mp h |>.trans hE_last)
            rw [embedGregVertSucc_restrictSucc hl hm, E.apply_symm_apply]
        have hres_u₀_eq : E (embedGregVertSucc (res u₀)) = u₀ := hE_res hu₀_ne_vMax hu₀_ne_k₀
        have hpar_k₀_ne_vMax : R'.parent (.inr k₀) ≠ vMax := fun h ↦
          Finset.notMem_empty (.inr k₀ : GregVert (n + 2) R'.unl)
            (hch_empty ▸ R'.mem_children_iff_parent.mpr ⟨(R'.root_ne_inr k₀).symm, h⟩)
        have hpar_k₀_ne_k₀ : R'.parent (.inr k₀) ≠ .inr k₀ :=
          R'.parent_ne_self_of_ne_root (R'.root_ne_inr k₀).symm
        let ru : GregVert (n + 1) u := .inl (rootVert (Nat.le_add_left 1 n))
        have hru_E : E (embedGregVertSucc ru) = R'.root := by
          rw [R'.root_eq_inl, embedGregVertSucc_inl, castLabSucc_rootVert, hE_inl]
        let p : GregVert (n + 1) u → GregVert (n + 1) u := fun v ↦
          let q := R'.parent (E (embedGregVertSucc v))
          if q = .inr k₀ then res (R'.parent (.inr k₀)) else res q
        have hp_E : ∀ v, E (embedGregVertSucc (p v)) =
            if R'.parent (E (embedGregVertSucc v)) = .inr k₀ then R'.parent (.inr k₀)
            else R'.parent (E (embedGregVertSucc v)) := fun v ↦ by
          dsimp only [p]; split_ifs with hq
          · exact hE_res hpar_k₀_ne_vMax hpar_k₀_ne_k₀
          · have hqv : R'.parent (E (embedGregVertSucc v)) ≠ vMax := fun h ↦
              Finset.notMem_empty (E (embedGregVertSucc v)) (hch_empty ▸
                R'.mem_children_iff_parent.mpr
                  ⟨fun hr ↦ hvMax_ne (by rw [← h, hr, R'.parent_root]), h⟩)
            exact hE_res hqv hq
        have hp_root : p ru = ru := embedGregVertSucc_injective <| E.injective <| by
          rw [hp_E, hru_E, R'.parent_root,
            ite_eq_right_iff.mpr fun h ↦ absurd h (R'.root_ne_inr k₀)]
        have hp_iter : ∀ v : GregVert (n + 1) u, ∃ t : ℕ, p^[t] v = ru :=
          exists_iterate_eq_of_rank (fun v ↦ R'.graph.dist R'.root (E (embedGregVertSucc v)))
            fun v hv ↦ by
              have hv' : E (embedGregVertSucc v) ≠ R'.root :=
                fun h ↦ hv (embedGregVertSucc_injective (E.injective (h.trans hru_E.symm)))
              rw [hp_E]; split_ifs with hq
              · have d1 := R'.dist_root_parent_add_one hv'
                have d2 := R'.dist_root_parent_add_one (R'.root_ne_inr k₀).symm
                rw [hq] at d1; omega
              · have := R'.dist_root_parent_add_one hv'; omega
        have hdeg_u : ∀ k : Fin u, 2 ≤ {w : GregVert (n + 1) u | w ≠ ru ∧ p w = .inr k}.ncard :=
          fun k ↦ by
            have hk'_ne : skipFin k₀ k ≠ k₀ := skipFin_ne k₀ k
            refine two_le_preimage_of_injOn (R'.two_le_card_children_inr (skipFin k₀ k))
              (f := fun x ↦ if x = .inr k₀ then res u₀ else res x) ?_ ?_
            · intro x₁ hx₁ x₂ hx₂ heq
              rw [Finset.mem_coe, R'.mem_children_iff_parent] at hx₁ hx₂; dsimp only at heq
              have h1 : x₁ ≠ vMax := fun h ↦ by
                rw [h, hpar] at hx₁; exact hk'_ne (Sum.inr.inj hx₁.2).symm
              have h2 : x₂ ≠ vMax := fun h ↦ by
                rw [h, hpar] at hx₂; exact hk'_ne (Sum.inr.inj hx₂.2).symm
              split_ifs at heq with hk1 hk2 hk2
              · exact hk1.trans hk2.symm
              · have hux : u₀ = x₂ := hres_u₀_eq.symm.trans
                  ((congrArg (fun z ↦ E (embedGregVertSucc z)) heq).trans (hE_res h2 hk2))
                rw [← hux, hu₀_par] at hx₂; exact absurd (Sum.inr.inj hx₂.2) hk'_ne.symm
              · have hux : x₁ = u₀ := (hE_res h1 hk1).symm.trans
                  ((congrArg (fun z ↦ E (embedGregVertSucc z)) heq).trans hres_u₀_eq)
                rw [hux, hu₀_par] at hx₁; exact absurd (Sum.inr.inj hx₁.2) hk'_ne.symm
              · exact (hE_res h1 hk1).symm.trans
                  ((congrArg (fun z ↦ E (embedGregVertSucc z)) heq).trans (hE_res h2 hk2))
            · intro x hx; rw [R'.mem_children_iff_parent] at hx
              have hxv : x ≠ vMax := fun h ↦ by
                rw [h, hpar] at hx; exact hk'_ne (Sum.inr.inj hx.2).symm
              have hE_k : E (embedGregVertSucc (.inr k)) = .inr (skipFin k₀ k) := by
                rw [embedGregVertSucc_inr]; exact congrArg Sum.inr (finEraseEquiv_castSucc k₀ k)
              split_ifs with hxk
              · refine ⟨fun hr ↦ hu₀_ne_root (by rw [← hres_u₀_eq, hr, hru_E]),
                  embedGregVertSucc_injective <| E.injective ?_⟩
                rw [hp_E, hres_u₀_eq, hu₀_par, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                  ← hxk, hx.2, hE_k]
              · have hxe := hE_res hxv hxk
                refine ⟨fun hr ↦ hx.1 (by rw [← hxe, hr, hru_E]),
                  embedGregVertSucc_injective <| E.injective ?_⟩
                rw [hp_E, hxe, hx.2,
                  ite_eq_right_iff.mpr fun h ↦ absurd (Sum.inr.inj h) hk'_ne, hE_k]
        let R := RawGregTree.ofParentMap (Nat.le_add_left 1 n) u p hp_root hp_iter hdeg_u
        let fR : Fin u ≃ Fin R.unl := RawGregTree.ofParentMapUnlEquiv ..
        let eR : GregVert (n + 1) u ≃ GregVert (n + 1) R.unl := RawGregTree.ofParentMapEquiv ..
        have hres_u₀_ne : res u₀ ≠ ru := fun h ↦ hu₀_ne_root (by rw [← hres_u₀_eq, h, hru_E])
        let w₀ : {v : GregVert (n + 1) R.unl // v ≠ .inl (rootVert (Nat.le_add_left 1 n))} :=
          ⟨eR (res u₀), fun h ↦ hres_u₀_ne (eR.injective (h.trans
            (by rw [RawGregTree.ofParentMapEquiv_inl])))⟩
        let w₀' : {v : GregVert (n + 1) R.unl // v ≠ R.root} :=
          ⟨w₀.1, by rw [R.root_eq_inl]; exact w₀.2⟩
        let phi : GregVert (n + 2) (u + 1) ≃ GregVert (n + 2) (rawBranchEdge R w₀').unl :=
          (Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) (extendLastEquiv fR)).trans
            (rawBranchEquiv R w₀')
        have hphi_inl : ∀ j : LabVert (n + 2), phi (.inl j) = .inl j := fun j ↦ by simp [phi]
        have hphi_emb : ∀ v : GregVert (n + 1) u,
            phi (embedGregVertSucc v) = rawBranchEquiv R w₀' (embedGregVertSucc (eR v)) := by
          rintro (i | k)
          · dsimp only [phi, eR]
            rw [embedGregVertSucc_inl, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.refl_apply, rawBranchEquiv_inl, RawGregTree.ofParentMapEquiv_inl,
              embedGregVertSucc_inl, rawBranchEquiv_inl]
          · dsimp only [phi, eR, fR]
            rw [embedGregVertSucc_inr, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
              rawBranchEquiv_inr, RawGregTree.ofParentMapEquiv_inr, embedGregVertSucc_inr,
              rawBranchEquiv_inr]
            simp [extendLastEquiv, k.2]
        have hphi_mid : phi (.inr (Fin.last u)) =
            rawBranchEquiv R w₀' (.inr (Fin.last R.unl)) := by
          dsimp only [phi, Equiv.trans_apply]
          have hlast : extendLastEquiv fR (Fin.last u) = Fin.last R.unl := by
            simp [extendLastEquiv, Fin.val_last]
          simp [hlast]
        let F := phi.symm.trans E
        have hF_inl : ∀ j : LabVert (n + 2), F (.inl j) = .inl j := fun j ↦ by
          dsimp only [F, Equiv.trans_apply]
          rw [phi.symm_apply_eq.mpr (hphi_inl j).symm]; exact hE_inl j
        have hpar_F : ∀ x : GregVert (n + 2) (rawBranchEdge R w₀').unl,
            R'.parent (F x) = F ((rawBranchEdge R w₀').parent x) := by
          intro x; obtain ⟨y, rfl⟩ := phi.surjective x
          have hFy : ∀ z, F (phi z) = E z := fun z ↦ by
            dsimp only [F, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
          induction y using gregVert_cases_embedSucc with
          | h_emb v =>
            rw [hFy, hphi_emb, rawBranchEdge_parent_embed]; by_cases hvu : v = res u₀
            · subst hvu
              have hvu' : eR (res u₀) = w₀'.1 := rfl
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hvu' h, ← hphi_mid, hFy, hE_last,
                hres_u₀_eq, hu₀_par]
            · have hvu' : eR v ≠ w₀'.1 := fun h ↦ hvu (eR.injective h)
              have hneq : R'.parent (E (embedGregVertSucc v)) ≠ .inr k₀ := fun hq ↦ by
                have hvr : E (embedGregVertSucc v) ≠ R'.root := fun hr ↦ by
                  rw [hr, R'.parent_root] at hq; exact R'.root_ne_inr k₀ hq
                have hmem : E (embedGregVertSucc v) ∈ (R'.children (.inr k₀)).erase vMax :=
                  Finset.mem_erase.mpr ⟨hE_emb_ne_vMax v, R'.mem_children_iff_parent.mpr ⟨hvr, hq⟩⟩
                rw [hu₀_eq, Finset.mem_singleton] at hmem
                exact hvu (embedGregVertSucc_injective (E.injective (hmem.trans hres_u₀_eq.symm)))
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu', RawGregTree.ofParentMap_parent_equiv,
                ← hphi_emb, hFy, hp_E, ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
          | h_mid =>
            rw [hFy, hphi_mid, rawBranchEdge_parent_inr_last, RawGregTree.ofParentMap_parent_equiv,
              ← hphi_emb, hFy, hE_last, hp_E, hres_u₀_eq, hu₀_par,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          | h_last =>
            rw [hFy, hphi_inl, rawBranchEdge_parent_lastLab, ← hphi_mid, hFy, hE_last, hE_inl]
            exact hpar
        refine ⟨R, .branchEdge w₀, ?_⟩
        rw [rawInsert_branchEdge_def]
        change (rawBranchEdge R w₀').Iso R'
        exact (RawGregTree.iso_iff _ _).mpr ⟨RawGregTree.isoOfParentComm F hpar_F,
          fun j ↦ (RawGregTree.isoOfParentComm_apply F hpar_F (.inl j)).trans (hF_inl j)⟩
  · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨hu₀_ne_root, hu₀_par⟩ := R'.mem_children_iff_parent.mp
      (show u₀ ∈ R'.children vMax by rw [hu₀_eq]; simp)
    have hu₀_ne_vMax : u₀ ≠ vMax := fun h ↦ by
      rw [h] at hu₀_par; exact R'.parent_ne_self_of_ne_root hvMax_ne hu₀_par
    have hpar_vMax_ne_vMax : R'.parent vMax ≠ vMax := R'.parent_ne_self_of_ne_root hvMax_ne
    let u₀' := restrictEmbed u₀
    have hu₀'_emb : embedGregVert u₀' = u₀ := embedGregVert_restrictEmbed hu₀_ne_vMax
    have hu₀'_ne : u₀' ≠ r' := fun h ↦ hu₀_ne_root (by rw [← hu₀'_emb, h, hr'_emb])
    let p : GregVert (n + 1) R'.unl → GregVert (n + 1) R'.unl := fun v ↦
      let q := R'.parent (embedGregVert v)
      if q = vMax then restrictEmbed (R'.parent vMax) else restrictEmbed q
    have hp_emb : ∀ v, embedGregVert (p v) =
        if R'.parent (embedGregVert v) = vMax then R'.parent vMax
        else R'.parent (embedGregVert v) := fun v ↦ by
      dsimp only [p]; split_ifs with hq
      exacts [embedGregVert_restrictEmbed hpar_vMax_ne_vMax, embedGregVert_restrictEmbed hq]
    have hp_root : p r' = r' := embedGregVert_injective <| by
      rw [hp_emb, hr'_emb, R'.parent_root, ite_eq_right_iff.mpr fun h ↦ absurd h hvMax_ne.symm]
    have hp_iter : ∀ v : GregVert (n + 1) R'.unl, ∃ t : ℕ, p^[t] v = r' :=
      exists_iterate_eq_of_rank (fun v ↦ R'.graph.dist R'.root (embedGregVert v)) fun v hv ↦ by
        have hv' : embedGregVert v ≠ R'.root :=
          fun h ↦ hv (embedGregVert_injective (h.trans hr'_emb.symm))
        rw [hp_emb]; split_ifs with hq
        · have d1 := R'.dist_root_parent_add_one hv'
          have d2 := R'.dist_root_parent_add_one hvMax_ne; rw [hq] at d1; omega
        · have := R'.dist_root_parent_add_one hv'; omega
    have hdeg : ∀ k : Fin R'.unl,
        2 ≤ {w : GregVert (n + 1) R'.unl | w ≠ r' ∧ p w = .inr k}.ncard := fun k ↦ by
      refine two_le_preimage_of_injOn (R'.two_le_card_children_inr k)
        (f := fun x ↦ if x = vMax then u₀' else restrictEmbed x) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe, R'.mem_children_iff_parent] at hx₁ hx₂; dsimp only at heq
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · have hu : u₀ = x₂ := hu₀'_emb.symm.trans
            ((congrArg embedGregVert heq).trans (embedGregVert_restrictEmbed h2))
          rw [← hu, hu₀_par] at hx₂; exact absurd hx₂.2 Sum.inl_ne_inr
        · have hu : x₁ = u₀ := (embedGregVert_restrictEmbed h1).symm.trans
            ((congrArg embedGregVert heq).trans hu₀'_emb)
          rw [hu, hu₀_par] at hx₁; exact absurd hx₁.2 Sum.inl_ne_inr
        · exact (embedGregVert_restrictEmbed h1).symm.trans
            ((congrArg embedGregVert heq).trans (embedGregVert_restrictEmbed h2))
      · intro x hx; rw [R'.mem_children_iff_parent] at hx; split_ifs with hxv
        · refine ⟨hu₀'_ne, embedGregVert_injective ?_⟩
          rw [hp_emb, hu₀'_emb, hu₀_par, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          rw [hxv] at hx; exact hx.2.trans (embedGregVert_inr k).symm
        · have hxe := embedGregVert_restrictEmbed hxv
          refine ⟨fun hr ↦ hx.1 (by rw [← hxe, hr, hr'_emb]), embedGregVert_injective ?_⟩
          rw [hp_emb, hxe, hx.2, ite_eq_right_iff.mpr fun h ↦ absurd h Sum.inr_ne_inl,
            embedGregVert_inr]
    let R := RawGregTree.ofParentMap (Nat.le_add_left 1 n) R'.unl p hp_root hp_iter hdeg
    let fR : Fin R'.unl ≃ Fin R.unl := RawGregTree.ofParentMapUnlEquiv ..
    let eR : GregVert (n + 1) R'.unl ≃ GregVert (n + 1) R.unl := RawGregTree.ofParentMapEquiv ..
    have heR_ne : eR u₀' ≠ .inl (rootVert (Nat.le_add_left 1 n)) :=
      fun h ↦ hu₀'_ne (eR.injective (h.trans (by rw [RawGregTree.ofParentMapEquiv_inl])))
    let w₀ : {v : GregVert (n + 1) R.unl // v ≠ .inl (rootVert (Nat.le_add_left 1 n))} :=
      ⟨eR u₀', heR_ne⟩
    let w₀' : {v : GregVert (n + 1) R.unl // v ≠ R.root} :=
      ⟨w₀.1, by rw [R.root_eq_inl]; exact w₀.2⟩
    let phi : GregVert (n + 2) R'.unl ≃ GregVert (n + 2) (rawSubdivideEdge R w₀').unl :=
      (Equiv.sumCongr (Equiv.refl (LabVert (n + 2))) fR).trans (rawSubdivideEquiv R w₀')
    have hphi_inl : ∀ j : LabVert (n + 2), phi (.inl j) = .inl j := fun j ↦ by simp [phi]
    have hphi_emb : ∀ v : GregVert (n + 1) R'.unl,
        phi (embedGregVert v) = rawSubdivideEquiv R w₀' (embedGregVert (eR v)) := by
      rintro (i | k)
      · dsimp only [phi, eR]
        rw [embedGregVert_inl, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.refl_apply, rawSubdivideEquiv_inl, RawGregTree.ofParentMapEquiv_inl,
          embedGregVert_inl, rawSubdivideEquiv_inl]
      · dsimp only [phi, eR, fR]
        rw [embedGregVert_inr, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          rawSubdivideEquiv_inr, RawGregTree.ofParentMapEquiv_inr, embedGregVert_inr,
          rawSubdivideEquiv_inr]
    have hF_inl : ∀ j : LabVert (n + 2), phi.symm (.inl j) = .inl j := fun j ↦ by
      rw [phi.symm_apply_eq]; exact (hphi_inl j).symm
    have hpar_phi : ∀ y : GregVert (n + 2) R'.unl,
        (rawSubdivideEdge R w₀').parent (phi y) = phi (R'.parent y) := by
      intro y; induction y using gregVert_cases_embed with
      | h_emb v =>
        rw [hphi_emb, rawSubdivideEdge_parent_embed]; by_cases hvu : v = u₀'
        · subst hvu
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hu₀'_emb, hu₀_par, hphi_inl]
        · have hvu' : eR v ≠ w₀'.1 := fun h ↦ hvu (eR.injective h)
          have hneq : R'.parent (embedGregVert v) ≠ vMax := fun hv ↦ by
            have hvr : embedGregVert v ≠ R'.root := fun hr ↦ by
              rw [hr, R'.parent_root] at hv; exact hvMax_ne hv.symm
            have hmem : embedGregVert v ∈ R'.children vMax :=
              R'.mem_children_iff_parent.mpr ⟨hvr, hv⟩
            rw [hu₀_eq, Finset.mem_singleton] at hmem
            exact hvu (embedGregVert_injective (hmem.trans hu₀'_emb.symm))
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu', RawGregTree.ofParentMap_parent_equiv,
            ← hphi_emb, hp_emb, ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
      | h_last =>
        rw [hphi_inl, rawSubdivideEdge_parent_lastLab, RawGregTree.ofParentMap_parent_equiv,
          ← hphi_emb, hp_emb, hu₀'_emb, hu₀_par, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine ⟨R, .subdivideEdge w₀, ?_⟩
    rw [rawInsert_subdivideEdge_def]
    change (rawSubdivideEdge R w₀').Iso R'
    exact (RawGregTree.iso_iff _ _).mpr ⟨(RawGregTree.isoOfParentComm phi hpar_phi).symm,
      fun j ↦ (RawGregTree.isoOfParentComm_symm_apply phi hpar_phi (.inl j)).trans (hF_inl j)⟩
  · have hvMax_deg : 3 ≤ (R'.graph.neighborSet vMax).ncard := by
      rw [R'.ncard_neighborSet_eq_one_add_card_children hvMax_ne]; omega
    let u := R'.unl + 1
    let E : GregVert (n + 1) u ≃ GregVert (n + 2) R'.unl :=
      (Equiv.sumCongr (Equiv.refl _) (unitSumFinEquiv u).symm).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr (labSuccOptionEquiv n).symm (Equiv.refl _)))
    have hE_inl : ∀ i : LabVert (n + 1), E (.inl i) = .inl (castLabSucc i) := fun i ↦ by
      dsimp only [E]; simp [Equiv.sumAssoc]
    have hE_last : E (.inr (Fin.last R'.unl)) = vMax := by
      have h1 : (unitSumFinEquiv u).symm (Fin.last R'.unl) = .inl () :=
        unitSumFinEquiv_symm_last u
      dsimp only [E, vMax]
      rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, h1, Equiv.trans_apply]
      change (Equiv.sumCongr (labSuccOptionEquiv n).symm (Equiv.refl _)) (.inl (.inr ())) = _
      simp
    have hE_cast : ∀ k : Fin R'.unl, E (.inr k.castSucc) = .inr k := fun k ↦ by
      have h1 : (unitSumFinEquiv u).symm k.castSucc = .inr k :=
        unitSumFinEquiv_symm_castSucc u k
      dsimp only [E]
      rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, h1, Equiv.trans_apply]
      change (Equiv.sumCongr (labSuccOptionEquiv n).symm (Equiv.refl (Fin R'.unl))) (.inr k) = _
      rfl
    let G : SimpleGraph (GregVert (n + 1) u) := R'.graph.comap E
    have hG_tree : G.IsTree := (SimpleGraph.Iso.comap E R'.graph).isTree_iff.mpr R'.isTree
    have hG_deg : ∀ k : Fin u, 3 ≤ (G.neighborSet (.inr k)).ncard := fun k ↦ by
      have hset : R'.graph.neighborSet (E (.inr k)) = E '' G.neighborSet (.inr k) := by
        ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_image, G, SimpleGraph.comap_adj]
        exact ⟨fun h ↦ ⟨E.symm w, by rwa [E.apply_symm_apply], E.apply_symm_apply w⟩,
          by rintro ⟨z, hz, rfl⟩; exact hz⟩
      rw [← Set.ncard_image_of_injective _ E.injective, ← hset]
      by_cases hk : k.1 < R'.unl
      · rw [show k = (⟨k.1, hk⟩ : Fin R'.unl).castSucc from Fin.ext rfl, hE_cast]
        exact R'.deg_ge_three ⟨k.1, hk⟩
      · rw [eq_finLast_of_not_lt hk, hE_last]; exact hvMax_deg
    let R : RawGregTree (n + 1) :=
      ⟨u, gregTree_unlabelled_le hG_tree hG_deg, G, hG_tree, hG_deg⟩
    let eR : (rawRelabelUnl R (Fin.last R'.unl)).graph ≃g R'.graph :=
      (relabelIso R (Fin.last R'.unl)).trans (SimpleGraph.Iso.comap E R'.graph)
    refine ⟨R, .relabelUnl (Fin.last R'.unl), (RawGregTree.iso_iff _ _).mpr ⟨eR, fun j ↦ ?_⟩⟩
    change (SimpleGraph.Iso.comap E R'.graph) ((relabelIso R (Fin.last R'.unl)) (.inl j)) = .inl j
    rw [SimpleGraph.Iso.comap_apply]
    by_cases hj : j.1 ≤ n + 1
    · rw [show j = castLabSucc ⟨j.1, j.2.1, hj⟩ from Subtype.ext rfl, relabelIso_inl_castLabSucc]
      exact hE_inl ⟨j.1, j.2.1, hj⟩
    · rw [eq_lastLab_of_gt hj, relabelIso_lastLab]; exact hE_last

/-- Every raw Greg tree of size `n + 2` arises up to isomorphism from some canonical raw Greg tree
with `StrictMono unlKey` and a `RawChoice`. -/
theorem exists_rawInsert_iso {n : ℕ} (R' : RawGregTree (n + 2)) :
    ∃ (C : {R : RawGregTree (n + 1) // StrictMono R.unlKey}) (ch : RawChoice n C.1.unl),
      (rawInsert C.1 ch).Iso R' := by
  obtain ⟨R, ch, hiso⟩ := exists_rawInsert_iso_of_raw R'
  let C : {T : RawGregTree (n + 1) // StrictMono T.unlKey} :=
    ⟨R.canonize, R.strictMono_canonize_unlKey⟩
  obtain ⟨e, he⟩ := (RawGregTree.iso_iff R C.1).mp R.iso_canonize
  exact ⟨C, mapChoice (R.isoUnlEquiv e he) ch, (rawInsert_iso_of_iso e he ch).symm.trans hiso⟩

end RawBijection

end Papers.arxiv_1905_02083

end
