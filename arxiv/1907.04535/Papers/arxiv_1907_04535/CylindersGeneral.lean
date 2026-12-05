module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Balázs Patkós, Gregor Rus,
   Ismael G. Yero, "On general position sets in Cartesian products", arXiv:1907.04535,
   https://arxiv.org/abs/1907.04535. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04535.Preliminaries

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Data.Fin.Tuple.Sort

/-!
# General Structural Lemma for Cylinder General Position Sets (`lem:general`)

This module formalizes Lemma `lem:general` from Section 3 (,
`main.tex:209-256`) of `arXiv:1907.04535` on cylinder graphs `pathGraph r □ cycleGraph s`
(`2 ≤ r`, `3 ≤ s`), under standard Lean axioms.

## Main declarations

- **Lemma `lem:general`**: `Papers.arxiv_1907_04535.lem_general_i`,
  `Papers.arxiv_1907_04535.lem_general_ii`, `Papers.arxiv_1907_04535.lem_general_iii`,
  `Papers.arxiv_1907_04535.lem_general_iv`.

## Source correspondence

-  (`main.tex:209-256`): `lem_general_i`, `lem_general_ii`,
  `lem_general_iii`, `lem_general_iv`.

## Formalization Notes

None for Lemma `lem:general`; see `README.md#formalization-notes` for Section 3 Erratum 2.
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Distance and Layer Helpers -/

section GeneralHelpers

private lemma exists_inj_fin_of_le_ncard {α : Type*} {S : Set α} (hfin : S.Finite) {k : ℕ}
    (hk : k ≤ S.ncard) : ∃ g : Fin k → α, Function.Injective g ∧ ∀ i, g i ∈ S := by
  classical
  let Sf : Finset α := hfin.toFinset
  have hcard : k ≤ Sf.card := by simpa [Sf, Set.ncard_eq_toFinset_card S hfin] using hk
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ T := (T.equivFinOfCardEq hTcard).symm
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
  exact hfin.mem_toFinset.mp (hTsub (e i).2)

private lemma ncard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans (by simp)

private lemma min_fin_sub_eq (s : ℕ) (u v : Fin s) :
    min (u - v).val (v - u).val =
      min (Int.natAbs ((u.val : ℤ) - v.val)) (s - Int.natAbs ((u.val : ℤ) - v.val)) := by
  have : NeZero s := ⟨u.pos.ne'⟩
  rcases le_total u.val v.val with huv | hvu
  · rcases eq_or_ne u v with rfl | hne
    · simp
    · have hlt : u < v := lt_of_le_of_ne huv hne
      have h1 : (v - u).val = v.val - u.val := Fin.coe_sub_iff_le.mpr huv
      have h2 : (u - v).val = s + u.val - v.val := Fin.coe_sub_iff_lt.mpr hlt
      have huv' : u.val ≤ v.val := huv
      omega
  · rcases eq_or_ne v u with rfl | hne
    · simp
    · have hlt : v < u := lt_of_le_of_ne hvu hne
      have h1 : (u - v).val = u.val - v.val := Fin.coe_sub_iff_le.mpr hvu
      have h2 : (v - u).val = s + v.val - u.val := Fin.coe_sub_iff_lt.mpr hlt
      have hvu' : v.val ≤ u.val := hvu
      omega

private lemma dist_pathGraph_boxProd_cycleGraph_natAbs {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x y : Fin r × Fin s) :
    (pathGraph r □ cycleGraph s).dist x y =
      Int.natAbs ((x.1.val : ℤ) - y.1.val) +
        min (Int.natAbs ((x.2.val : ℤ) - y.2.val))
          (s - Int.natAbs ((x.2.val : ℤ) - y.2.val)) := by
  rw [dist_pathGraph_boxProd_cycleGraph hr hs, min_fin_sub_eq]

private lemma not_gp_of_dist_eq {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S)
    {u x v : Fin r × Fin s} (hu : u ∈ S) (hx : x ∈ S) (hv : v ∈ S)
    (hxu : x ≠ u) (hxv : x ≠ v)
    (heq : (pathGraph r □ cycleGraph s).dist u v =
      (pathGraph r □ cycleGraph s).dist u x + (pathGraph r □ cycleGraph s).dist x v) : False :=
  ((connected_pathGraph_boxProd_cycleGraph hr hs).preconnected.isGeneralPositionSet_iff_dist_ne.mp
    hS) hu hv hx hxu hxv heq

private lemma path_fin_three_not_gp {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (j : Fin s) (hcard : 3 ≤ (S ∩ {p : Fin r × Fin s | p.2 = j}).ncard) : False := by
  obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite _) hcard
  let σ := Tuple.sort (fun i ↦ (g i).1)
  let x : Fin 3 → Fin r × Fin s := g ∘ σ
  have hxinj : Function.Injective x := hginj.comp σ.injective
  have hxmem : ∀ i, x i ∈ S := fun i ↦ (hgmem (σ i)).1
  have hxj : ∀ i, (x i).2 = j := fun i ↦ (hgmem (σ i)).2
  have hmono : Monotone (fun i ↦ (x i).1) := Tuple.monotone_sort (fun i ↦ (g i).1)
  have h01 : x 1 ≠ x 0 := fun h ↦ absurd (hxinj h) (by decide)
  have h12 : x 1 ≠ x 2 := fun h ↦ absurd (hxinj h) (by decide)
  apply not_gp_of_dist_eq hr hs hS (hxmem 0) (hxmem 1) (hxmem 2) h01 h12
  rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr hs,
    dist_pathGraph_boxProd_cycleGraph_natAbs hr hs,
    dist_pathGraph_boxProd_cycleGraph_natAbs hr hs]
  have hx01 : (x 0).1.val ≤ (x 1).1.val := hmono (by decide : (0 : Fin 3) ≤ 1)
  have hx12 : (x 1).1.val ≤ (x 2).1.val := hmono (by decide : (1 : Fin 3) ≤ 2)
  rw [hxj 0, hxj 1, hxj 2]
  omega

end GeneralHelpers

/-! ### 2. Structural Properties of General Position Sets in Cylinders (`lem:general`) -/

section LemmaGeneral

/-- **Lemma `lem:general`(i)** (`main.tex:213`): in `P_r □ C_s` (`2 ≤ r`, `3 ≤ s`), every general
position set of size at least `5` is an independent set. -/
theorem lem_general_i {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S) (h5 : 5 ≤ S.ncard) :
    (pathGraph r □ cycleGraph s).IsIndepSet S := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have : NeZero s := ⟨hs0.ne'⟩
  intro u hu v hv huv hadj
  rw [boxProd_adj] at hadj
  rcases hadj with ⟨hadjR, huv2⟩ | ⟨hadjC, huv1⟩
  · wlog hlt : u.1.val < v.1.val generalizing u v
    · have hadjR' : (pathGraph r).Adj v.1 u.1 := hadjR.symm
      exact this hv hu huv.symm hadjR' huv2.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) fun h ↦ huv (Prod.ext (Fin.ext h.symm) huv2))
    have hstep : u.1.val + 1 = v.1.val := by
      rw [pathGraph_adj] at hadjR
      omega
    obtain ⟨g, hginj, hgmem⟩ :=
      exists_inj_fin_of_le_ncard (Set.toFinite S) (by omega : 3 ≤ S.ncard)
    have hex : ∃ t : Fin 3, g t ≠ u ∧ g t ≠ v := by
      by_contra hno
      push Not at hno
      have h0 : g 0 = u ∨ g 0 = v := by
        by_cases h : g 0 = u
        · exact Or.inl h
        · exact Or.inr (hno 0 h)
      have h1 : g 1 = u ∨ g 1 = v := by
        by_cases h : g 1 = u
        · exact Or.inl h
        · exact Or.inr (hno 1 h)
      have h2 : g 2 = u ∨ g 2 = v := by
        by_cases h : g 2 = u
        · exact Or.inl h
        · exact Or.inr (hno 2 h)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      all_goals first
        | exact absurd (hginj (h0.trans h1.symm)) (by decide)
        | exact absurd (hginj (h0.trans h2.symm)) (by decide)
        | exact absurd (hginj (h1.trans h2.symm)) (by decide)
    obtain ⟨t, htu, htv⟩ := hex
    let w := g t
    have hw : w ∈ S := hgmem t
    rcases le_or_gt w.1.val u.1.val with hwu | huw
    · apply not_gp_of_dist_eq hr0 hs0 hS hw hu hv htu.symm huv
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, huv2]
      omega
    · apply not_gp_of_dist_eq hr0 hs0 hS hu hv hw huv.symm htv.symm
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, huv2]
      omega
  · wlog hstep : (v.2 - u.2).val = 1 generalizing u v
    · have hu_step : (u.2 - v.2).val = 1 := (cycleGraph_adj'.mp hadjC).resolve_right hstep
      exact this hv hu huv.symm hadjC.symm huv1.symm hu_step
    let e := boxProdCongr (Iso.refl (G := pathGraph r)) (cycleGraphAddIso s (-u.2))
    let S' := e '' S
    have hS' : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S' :=
      e.isGeneralPositionSet_image_iff.mpr hS
    have h5' : 5 ≤ S'.ncard := by rwa [Set.ncard_image_of_injective S e.injective]
    let i : Fin r := u.1
    let p0 : Fin r × Fin s := (i, (0 : Fin s))
    let p1 : Fin r × Fin s := (i, ⟨1, by omega⟩)
    have hp0_eq : e u = p0 := by ext <;> simp [e, i, p0]
    have hp1_eq : e v = p1 := by
      ext
      · simp [e, i, p1, huv1]
      · simp only [e, boxProdCongr_apply, RelIso.refl_apply, cycleGraphAddIso_apply, p1]
        have hsub : (-u.2 + v.2).val = (v.2 - u.2).val := by rw [neg_add_eq_sub]
        simpa [hsub] using hstep
    have hp0 : p0 ∈ S' := hp0_eq ▸ ⟨u, hu, rfl⟩
    have hp1 : p1 ∈ S' := hp1_eq ▸ ⟨v, hv, rfl⟩
    have hodd_j : ∀ w ∈ S', w ≠ p0 → w ≠ p1 → 2 * w.2.val = s + 1 := by
      intro w hw hwp0 hwp1
      by_contra hne
      rcases lt_trichotomy (2 * w.2.val) (s + 1) with hlt | heq | hgt
      · rcases eq_or_ne w.2.val 0 with hw0 | hw0
        · apply not_gp_of_dist_eq hr0 hs0 hS' hw hp0 hp1 hwp0.symm (by
            intro h; have := congrArg (fun q : Fin r × Fin s ↦ q.2.val) h
            dsimp [p0, p1] at this; omega)
          rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
            dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
            dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
          dsimp [p0, p1]; rw [hw0]; omega
        · rcases eq_or_ne w.2.val 1 with hw1 | hw1
          · apply not_gp_of_dist_eq hr0 hs0 hS' hw hp1 hp0 hwp1.symm (by
              intro h; have := congrArg (fun q : Fin r × Fin s ↦ q.2.val) h
              dsimp [p0, p1] at this; omega)
            rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
            dsimp [p0, p1]; rw [hw1]; omega
          · apply not_gp_of_dist_eq hr0 hs0 hS' hw hp1 hp0 hwp1.symm (by
              intro h; have := congrArg (fun q : Fin r × Fin s ↦ q.2.val) h
              dsimp [p0, p1] at this; omega)
            rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
            dsimp [p0, p1]; omega
      · exact hne heq
      · apply not_gp_of_dist_eq hr0 hs0 hS' hw hp0 hp1 hwp0.symm (by
          intro h; have := congrArg (fun q : Fin r × Fin s ↦ q.2.val) h
          dsimp [p0, p1] at this; omega)
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hwlt := w.2.isLt
        dsimp [p0, p1]; omega
    let j : Fin s := ⟨s / 2 + 1, by omega⟩
    have hsub : S' \ {p0, p1} ⊆ S' ∩ {p : Fin r × Fin s | p.2 = j} := by
      rintro w ⟨hw, hnot⟩
      have hne0 : w ≠ p0 := fun h ↦ hnot (Or.inl h)
      have hne1 : w ≠ p1 := fun h ↦ hnot (Or.inr h)
      have h2w := hodd_j w hw hne0 hne1
      exact ⟨hw, Fin.ext (by dsimp [j]; omega)⟩
    have hcard_diff : 3 ≤ (S' \ {p0, p1}).ncard := by
      have hsub' : S' ⊆ (S' \ {p0, p1}) ∪ {p0, p1} := fun w hw ↦ by
        by_cases hmem : w ∈ ({p0, p1} : Set (Fin r × Fin s))
        · exact Or.inr hmem
        · exact Or.inl ⟨hw, hmem⟩
      have h1 : S'.ncard ≤ (S' \ {p0, p1}).ncard + ({p0, p1} : Set (Fin r × Fin s)).ncard :=
        (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h2 : ({p0, p1} : Set (Fin r × Fin s)).ncard ≤ 2 := ncard_pair_le_two p0 p1
      omega
    exact path_fin_three_not_gp hr0 hs0 hS' j
      (hcard_diff.trans (Set.ncard_le_ncard hsub (Set.toFinite _)))

/-- **Lemma `lem:general`(ii)** (`main.tex:214`): if `|S| ≥ 4` is a general position set in
`P_r □ C_s` (`2 ≤ r`, `3 ≤ s`), then every `^iC_s`-layer meets `S` in at most `2` vertices. -/
theorem lem_general_ii {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S) (h4 : 4 ≤ S.ncard) :
    ∀ i : Fin r, (S ∩ {p : Fin r × Fin s | p.1 = i}).ncard ≤ 2 := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have : NeZero s := ⟨hs0.ne'⟩
  intro i
  by_contra hgt
  have h3 : 3 ≤ (S ∩ {p : Fin r × Fin s | p.1 = i}).ncard := by omega
  obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite _) h3
  have hex : ∃ w ∈ S, w ≠ g 0 ∧ w ≠ g 1 ∧ w ≠ g 2 := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ ({g 0, g 1, g 2} : Set (Fin r × Fin s)) := by
      intro w hw
      by_cases h0 : w = g 0
      · exact Or.inl h0
      · by_cases h1 : w = g 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hno w hw h0 h1))
    have hle : S.ncard ≤ ({g 0, g 1, g 2} : Set (Fin r × Fin s)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3' : ({g 0, g 1, g 2} : Set (Fin r × Fin s)).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (ncard_pair_le_two _ _))
    omega
  obtain ⟨w, hw, hw0, hw1, hw2⟩ := hex
  let e := boxProdCongr (Iso.refl (G := pathGraph r)) (cycleGraphAddIso s (-w.2))
  let S' := e '' S
  have hS' : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S' :=
    e.isGeneralPositionSet_image_iff.mpr hS
  let w' : Fin r × Fin s := (w.1, (0 : Fin s))
  have hw'_eq : e w = w' := by ext <;> simp [e, w']
  have hw' : w' ∈ S' := hw'_eq ▸ ⟨w, hw, rfl⟩
  let q : Fin 3 → Fin r × Fin s := fun t ↦ e (g t)
  have hqinj : Function.Injective q := e.injective.comp hginj
  have hqmem : ∀ t, q t ∈ S' := fun t ↦ ⟨g t, (hgmem t).1, rfl⟩
  have hq1 : ∀ t, (q t).1 = i := fun t ↦ by simpa [q, e] using (hgmem t).2
  have hqne : ∀ t, q t ≠ w' := fun t h ↦ by
    have heq : e (g t) = e w := h.trans hw'_eq.symm
    have heqg : g t = w := e.injective heq
    fin_cases t
    · exact hw0 heqg.symm
    · exact hw1 heqg.symm
    · exact hw2 heqg.symm
  by_cases hzero : ∃ t : Fin 3, (q t).2 = 0
  · obtain ⟨t₀, ht₀⟩ := hzero
    let t₁ : Fin 3 := if t₀ = 0 then 1 else 0
    have ht01 : t₀ ≠ t₁ := by fin_cases t₀ <;> simp [t₁]
    have hq01 : q t₀ ≠ q t₁ := fun h ↦ ht01 (hqinj h)
    have hqt1_2 : (q t₁).2.val ≠ 0 := fun h ↦ hq01
      (Prod.ext ((hq1 t₀).trans (hq1 t₁).symm) (Fin.ext (by simp [ht₀, h])))
    apply not_gp_of_dist_eq hr0 hs0 hS' hw' (hqmem t₀) (hqmem t₁) (hqne t₀) hq01
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, hq1 t₀, hq1 t₁, ht₀]
    dsimp [w']
    have hlt := (q t₁).2.isLt
    omega
  · push Not at hzero
    let σ := Tuple.sort (fun t ↦ (q t).2)
    let y : Fin 3 → Fin r × Fin s := q ∘ σ
    have hyinj : Function.Injective y := hqinj.comp σ.injective
    have hymem : ∀ t, y t ∈ S' := fun t ↦ hqmem (σ t)
    have hy1 : ∀ t, (y t).1 = i := fun t ↦ hq1 (σ t)
    have hypos : ∀ t, 0 < (y t).2.val := fun t ↦
      Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hzero (σ t)))
    have hmono : Monotone (fun t ↦ (y t).2) := Tuple.monotone_sort (fun t ↦ (q t).2)
    have hy01_lt : (y 0).2.val < (y 1).2.val := by
      have hle : (y 0).2.val ≤ (y 1).2.val := hmono (by decide : (0 : Fin 3) ≤ 1)
      have hne : y 0 ≠ y 1 := fun h ↦ absurd (hyinj h) (by decide)
      exact lt_of_le_of_ne hle fun heq ↦ hne
        (Prod.ext ((hy1 0).trans (hy1 1).symm) (Fin.ext heq))
    have hy12_lt : (y 1).2.val < (y 2).2.val := by
      have hle : (y 1).2.val ≤ (y 2).2.val := hmono (by decide : (1 : Fin 3) ≤ 2)
      have hne : y 1 ≠ y 2 := fun h ↦ absurd (hyinj h) (by decide)
      exact lt_of_le_of_ne hle fun heq ↦ hne
        (Prod.ext ((hy1 1).trans (hy1 2).symm) (Fin.ext heq))
    have hgap01 : 2 * ((y 1).2.val - (y 0).2.val) < s := by
      by_contra hge
      apply not_gp_of_dist_eq hr0 hs0 hS' (hymem 0) (hymem 2) (hymem 1)
        (fun h ↦ absurd (hyinj h) (by decide)) (fun h ↦ absurd (hyinj h) (by decide))
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, hy1 0, hy1 1, hy1 2]
      have h2lt := (y 2).2.isLt
      omega
    have hgap12 : 2 * ((y 2).2.val - (y 1).2.val) < s := by
      by_contra hge
      apply not_gp_of_dist_eq hr0 hs0 hS' (hymem 1) (hymem 0) (hymem 2)
        (fun h ↦ absurd (hyinj h) (by decide)) (fun h ↦ absurd (hyinj h) (by decide))
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, hy1 0, hy1 1, hy1 2]
      have h2lt := (y 2).2.isLt
      omega
    rcases le_or_gt (2 * (y 1).2.val) s with hle | hgt
    · apply not_gp_of_dist_eq hr0 hs0 hS' hw' (hymem 0) (hymem 1) (hqne (σ 0))
        (fun h ↦ absurd (hyinj h) (by decide))
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, hy1 0, hy1 1]
      dsimp [w']
      have h0pos := hypos 0
      omega
    · apply not_gp_of_dist_eq hr0 hs0 hS' hw' (hymem 2) (hymem 1) (hqne (σ 2))
        (fun h ↦ absurd (hyinj h) (by decide))
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0, hy1 1, hy1 2]
      dsimp [w']
      have h2lt := (y 2).2.isLt
      omega

private lemma lem_general_iii_normalized {r s : ℕ} [NeZero s] (hr : 2 ≤ r) (hs : 3 ≤ s)
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S)
    {i : Fin r} {j : Fin s} (hj1 : 1 ≤ j.val) (hj2 : 2 * j.val ≤ s)
    (hrow : S ∩ {p : Fin r × Fin s | p.1 = i} = {(i, 0), (i, j)}) : S.ncard ≤ 4 := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  let p0 : Fin r × Fin s := (i, (0 : Fin s))
  let pj : Fin r × Fin s := (i, j)
  have hp0_mem : p0 ∈ S ∩ {p : Fin r × Fin s | p.1 = i} := by rw [hrow]; simp [p0]
  have hpj_mem : pj ∈ S ∩ {p : Fin r × Fin s | p.1 = i} := by rw [hrow]; simp [pj]
  have hp0 : p0 ∈ S := hp0_mem.1
  have hpj : pj ∈ S := hpj_mem.1
  rcases eq_or_ne j.val 1 with hj_eq | hj_ne
  · let p_opp : Fin s := ⟨s / 2 + 1, by omega⟩
    have hsub : S \ {p0, pj} ⊆ S ∩ {p : Fin r × Fin s | p.2 = p_opp} := by
      rintro w ⟨hw, hnot⟩
      have hw1 : w.1 ≠ i := by
        intro h1
        have hmem : w ∈ S ∩ {p : Fin r × Fin s | p.1 = i} := ⟨hw, h1⟩
        rw [hrow] at hmem
        exact hnot (by simpa [p0, pj] using hmem)
      have hwp0 : w ≠ p0 := fun h ↦ hw1 (congrArg Prod.fst h)
      have hwpj : w ≠ pj := fun h ↦ hw1 (congrArg Prod.fst h)
      have hp0j : p0 ≠ pj := fun h ↦ by
        have := congrArg (fun q : Fin r × Fin s ↦ q.2.val) h
        dsimp [p0, pj] at this
        omega
      have h2w : 2 * w.2.val = s + 1 := by
        by_contra hne
        rcases lt_trichotomy (2 * w.2.val) (s + 1) with hlt | heq | hgt
        · rcases eq_or_ne w.2.val 0 with hw0 | hw0
          · apply not_gp_of_dist_eq hr0 hs0 hS hw hp0 hpj hwp0.symm hp0j
            rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
            dsimp [p0, pj]; rw [hw0, hj_eq]; omega
          · apply not_gp_of_dist_eq hr0 hs0 hS hw hpj hp0 hwpj.symm hp0j.symm
            rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
              dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
            dsimp [p0, pj]; rw [hj_eq]; omega
        · exact hne heq
        · apply not_gp_of_dist_eq hr0 hs0 hS hw hp0 hpj hwp0.symm hp0j
          rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
            dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
            dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
          have hwlt := w.2.isLt
          dsimp [p0, pj]; rw [hj_eq]; omega
      exact ⟨hw, Fin.ext (by dsimp [p_opp]; omega)⟩
    have hopp_le : (S ∩ {p : Fin r × Fin s | p.2 = p_opp}).ncard ≤ 2 := by
      by_contra hgt
      exact path_fin_three_not_gp hr0 hs0 hS p_opp (by omega)
    have hdiff_le : (S \ {p0, pj}).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hopp_le
    have hsub' : S ⊆ (S \ {p0, pj}) ∪ {p0, pj} := fun w hw ↦ by
      by_cases hmem : w ∈ ({p0, pj} : Set (Fin r × Fin s))
      · exact Or.inr hmem
      · exact Or.inl ⟨hw, hmem⟩
    have h1 : S.ncard ≤ (S \ {p0, pj}).ncard + ({p0, pj} : Set (Fin r × Fin s)).ncard :=
      (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 : ({p0, pj} : Set (Fin r × Fin s)).ncard ≤ 2 := ncard_pair_le_two p0 pj
    omega
  · have hj2_ge : 2 ≤ j.val := by omega
    let Y1 : Set (Fin r × Fin s) := {p | p.1 < i ∧ 1 ≤ p.2.val ∧ p.2.val < j.val}
    let Y2 : Set (Fin r × Fin s) :=
      {p | p.1 < i ∧ s / 2 < p.2.val ∧ p.2.val < s + j.val - s / 2}
    let Y3 : Set (Fin r × Fin s) := {p | i < p.1 ∧ 1 ≤ p.2.val ∧ p.2.val < j.val}
    let Y4 : Set (Fin r × Fin s) :=
      {p | i < p.1 ∧ s / 2 < p.2.val ∧ p.2.val < s + j.val - s / 2}
    have hcover : S \ {p0, pj} ⊆ S ∩ ((Y1 ∪ Y4) ∪ (Y2 ∪ Y3)) := by
      rintro w ⟨hw, hnot⟩
      have hw1 : w.1 ≠ i := fun h1 ↦ by
        have hmem : w ∈ S ∩ {p : Fin r × Fin s | p.1 = i} := ⟨hw, h1⟩
        rw [hrow] at hmem
        exact hnot (by simpa [p0, pj] using hmem)
      have hwp0 : w ≠ p0 := fun h ↦ hw1 (congrArg Prod.fst h)
      have hwpj : w ≠ pj := fun h ↦ hw1 (congrArg Prod.fst h)
      have hp0j : p0 ≠ pj := fun h ↦ by
        have := congrArg (fun q : Fin r × Fin s ↦ q.2.val) h
        dsimp [p0, pj] at this; omega
      have hw0 : w.2.val ≠ 0 := by
        intro hw0
        apply not_gp_of_dist_eq hr0 hs0 hS hw hp0 hpj hwp0.symm hp0j
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [p0, pj]; rw [hw0]; omega
      have hwj : w.2.val ≠ j.val := by
        intro hwj
        apply not_gp_of_dist_eq hr0 hs0 hS hw hpj hp0 hwpj.symm hp0j.symm
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [p0, pj]; rw [hwj]; omega
      have hnot_mid : ¬(j.val < w.2.val ∧ w.2.val ≤ s / 2) := by
        rintro ⟨h1, h2⟩
        apply not_gp_of_dist_eq hr0 hs0 hS hw hpj hp0 hwpj.symm hp0j.symm
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [p0, pj]; omega
      have hnot_far : ¬(s + j.val - s / 2 ≤ w.2.val) := by
        intro hfar
        apply not_gp_of_dist_eq hr0 hs0 hS hw hp0 hpj hwp0.symm hp0j
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hwlt := w.2.isLt
        dsimp [p0, pj]; omega
      refine ⟨hw, ?_⟩
      rcases lt_or_gt_of_ne hw1 with hlt | hgt
      · rcases le_or_gt w.2.val (s / 2) with hle | hgt2
        · exact Or.inl (Or.inl ⟨hlt, by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨hlt, hgt2, by omega⟩)
      · rcases le_or_gt w.2.val (s / 2) with hle | hgt2
        · exact Or.inr (Or.inr ⟨hgt, by omega, by omega⟩)
        · exact Or.inl (Or.inr ⟨hgt, hgt2, by omega⟩)
    have hY1_sub : ∀ u ∈ S ∩ Y1, ∀ v ∈ S ∩ Y1, u = v := by
      rintro u ⟨huS, hu1, hu2a, hu2b⟩ v ⟨hvS, hv1, hv2a, hv2b⟩
      by_contra huv
      wlog hux : u.1.val ≤ v.1.val generalizing u v
      · exact this v hvS hv1 hv2a hv2b u huS hu1 hu2a hu2b (Ne.symm huv)
          (Nat.le_of_not_ge hux)
      have hv0 : v ≠ p0 := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [p0] at this; exact absurd this (ne_of_lt hv1)
      have hvj : v ≠ pj := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [pj] at this; exact absurd this (ne_of_lt hv1)
      rcases le_total u.2.val v.2.val with huy | hvy
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hpj (Ne.symm huv) hvj
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [pj]; omega
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hp0 (Ne.symm huv) hv0
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [p0]; omega
    have hY3_sub : ∀ u ∈ S ∩ Y3, ∀ v ∈ S ∩ Y3, u = v := by
      rintro u ⟨huS, hu1, hu2a, hu2b⟩ v ⟨hvS, hv1, hv2a, hv2b⟩
      by_contra huv
      wlog hux : v.1.val ≤ u.1.val generalizing u v
      · exact this v hvS hv1 hv2a hv2b u huS hu1 hu2a hu2b (Ne.symm huv)
          (Nat.le_of_not_ge hux)
      have hv0 : v ≠ p0 := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [p0] at this; exact absurd this (ne_of_gt hv1)
      have hvj : v ≠ pj := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [pj] at this; exact absurd this (ne_of_gt hv1)
      rcases le_total u.2.val v.2.val with huy | hvy
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hpj (Ne.symm huv) hvj
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [pj]; omega
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hp0 (Ne.symm huv) hv0
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        dsimp [p0]; omega
    have hY2_sub : ∀ u ∈ S ∩ Y2, ∀ v ∈ S ∩ Y2, u = v := by
      rintro u ⟨huS, hu1, hu2a, hu2b⟩ v ⟨hvS, hv1, hv2a, hv2b⟩
      by_contra huv
      wlog hux : u.1.val ≤ v.1.val generalizing u v
      · exact this v hvS hv1 hv2a hv2b u huS hu1 hu2a hu2b (Ne.symm huv)
          (Nat.le_of_not_ge hux)
      have hv0 : v ≠ p0 := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [p0] at this; exact absurd this (ne_of_lt hv1)
      have hvj : v ≠ pj := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [pj] at this; exact absurd this (ne_of_lt hv1)
      rcases le_total u.2.val v.2.val with huy | hvy
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hp0 (Ne.symm huv) hv0
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hult := u.2.isLt; have hvlt := v.2.isLt
        dsimp [p0]; omega
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hpj (Ne.symm huv) hvj
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hult := u.2.isLt; have hvlt := v.2.isLt
        dsimp [pj]; omega
    have hY4_sub : ∀ u ∈ S ∩ Y4, ∀ v ∈ S ∩ Y4, u = v := by
      rintro u ⟨huS, hu1, hu2a, hu2b⟩ v ⟨hvS, hv1, hv2a, hv2b⟩
      by_contra huv
      wlog hux : v.1.val ≤ u.1.val generalizing u v
      · exact this v hvS hv1 hv2a hv2b u huS hu1 hu2a hu2b (Ne.symm huv)
          (Nat.le_of_not_ge hux)
      have hv0 : v ≠ p0 := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [p0] at this; exact absurd this (ne_of_gt hv1)
      have hvj : v ≠ pj := fun h ↦ by
        have := congrArg Prod.fst h; dsimp [pj] at this; exact absurd this (ne_of_gt hv1)
      rcases le_total u.2.val v.2.val with huy | hvy
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hp0 (Ne.symm huv) hv0
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hult := u.2.isLt; have hvlt := v.2.isLt
        dsimp [p0]; omega
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hvS hpj (Ne.symm huv) hvj
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hult := u.2.isLt; have hvlt := v.2.isLt
        dsimp [pj]; omega
    have hY14_disj : ∀ u ∈ S ∩ Y1, ∀ v ∈ S ∩ Y4, False := by
      rintro u ⟨huS, hu1, hu2a, hu2b⟩ v ⟨hvS, hv1, hv2a, hv2b⟩
      have hu0 : p0 ≠ u := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_gt hu1)
      have hv0 : p0 ≠ v := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_lt hv1)
      have huj : pj ≠ u := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_gt hu1)
      have hvj : pj ≠ v := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_lt hv1)
      rcases le_total (2 * (v.2.val - u.2.val)) s with hle | hge
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hpj hvS huj hvj
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hvlt := v.2.isLt
        dsimp [pj]; omega
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hp0 hvS hu0 hv0
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hvlt := v.2.isLt
        dsimp [p0]; omega
    have hY23_disj : ∀ u ∈ S ∩ Y3, ∀ v ∈ S ∩ Y2, False := by
      rintro u ⟨huS, hu1, hu2a, hu2b⟩ v ⟨hvS, hv1, hv2a, hv2b⟩
      have hu0 : p0 ≠ u := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_lt hu1)
      have hv0 : p0 ≠ v := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_gt hv1)
      have huj : pj ≠ u := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_lt hu1)
      have hvj : pj ≠ v := fun h ↦ absurd (congrArg Prod.fst h) (ne_of_gt hv1)
      rcases le_total (2 * (v.2.val - u.2.val)) s with hle | hge
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hpj hvS huj hvj
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hvlt := v.2.isLt
        dsimp [pj]; omega
      · apply not_gp_of_dist_eq hr0 hs0 hS huS hp0 hvS hu0 hv0
        rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
        have hvlt := v.2.isLt
        dsimp [p0]; omega
    have h14_sub : (S ∩ (Y1 ∪ Y4)).Subsingleton := by
      rintro u ⟨huS, hu⟩ v ⟨hvS, hv⟩
      rcases hu with hu1 | hu4 <;> rcases hv with hv1 | hv4
      · exact hY1_sub u ⟨huS, hu1⟩ v ⟨hvS, hv1⟩
      · exact False.elim (hY14_disj u ⟨huS, hu1⟩ v ⟨hvS, hv4⟩)
      · exact False.elim (hY14_disj v ⟨hvS, hv1⟩ u ⟨huS, hu4⟩)
      · exact hY4_sub u ⟨huS, hu4⟩ v ⟨hvS, hv4⟩
    have h23_sub : (S ∩ (Y2 ∪ Y3)).Subsingleton := by
      rintro u ⟨huS, hu⟩ v ⟨hvS, hv⟩
      rcases hu with hu2 | hu3 <;> rcases hv with hv2 | hv3
      · exact hY2_sub u ⟨huS, hu2⟩ v ⟨hvS, hv2⟩
      · exact False.elim (hY23_disj v ⟨hvS, hv3⟩ u ⟨huS, hu2⟩)
      · exact False.elim (hY23_disj u ⟨huS, hu3⟩ v ⟨hvS, hv2⟩)
      · exact hY3_sub u ⟨huS, hu3⟩ v ⟨hvS, hv3⟩
    have hdiff_le : (S \ {p0, pj}).ncard ≤ 2 := by
      have hsub' : S \ {p0, pj} ⊆ (S ∩ (Y1 ∪ Y4)) ∪ (S ∩ (Y2 ∪ Y3)) := fun w hw ↦ by
        rcases hcover hw with ⟨hwS, hmem | hmem⟩
        · exact Or.inl ⟨hwS, hmem⟩
        · exact Or.inr ⟨hwS, hmem⟩
      have h14 : (S ∩ (Y1 ∪ Y4)).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr h14_sub
      have h23 : (S ∩ (Y2 ∪ Y3)).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr h23_sub
      have hu := Set.ncard_union_le (S ∩ (Y1 ∪ Y4)) (S ∩ (Y2 ∪ Y3))
      exact (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (by omega)
    have hsub' : S ⊆ (S \ {p0, pj}) ∪ {p0, pj} := fun w hw ↦ by
      by_cases hmem : w ∈ ({p0, pj} : Set (Fin r × Fin s))
      · exact Or.inr hmem
      · exact Or.inl ⟨hw, hmem⟩
    have h1 : S.ncard ≤ (S \ {p0, pj}).ncard + ({p0, pj} : Set (Fin r × Fin s)).ncard :=
      (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 : ({p0, pj} : Set (Fin r × Fin s)).ncard ≤ 2 := ncard_pair_le_two p0 pj
    omega

/-- **Lemma `lem:general`(iii)** (`main.tex:215`): if a general position set `S` in
`P_r □ C_s` (`2 ≤ r`, `3 ≤ s`) meets some `^iC_s`-layer in `2` vertices, then `|S| ≤ 4`. -/
theorem lem_general_iii {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hi : ∃ i : Fin r, (S ∩ {p : Fin r × Fin s | p.1 = i}).ncard = 2) : S.ncard ≤ 4 := by
  classical
  have hs0 : 0 < s := by omega
  have : NeZero s := ⟨hs0.ne'⟩
  obtain ⟨i, hcard⟩ := hi
  let Sf : Finset (Fin r × Fin s) := (S ∩ {p : Fin r × Fin s | p.1 = i}).toFinite.toFinset
  have hSf_coe : (Sf : Set (Fin r × Fin s)) = S ∩ {p : Fin r × Fin s | p.1 = i} :=
    Set.Finite.coe_toFinset _
  have hSf_card : Sf.card = 2 := by
    rw [← Set.ncard_coe_finset, hSf_coe, hcard]
  obtain ⟨p, q, hpq, hSf⟩ := Finset.card_eq_two.mp hSf_card
  have hp_mem : p ∈ S ∩ {p : Fin r × Fin s | p.1 = i} := by
    rw [← hSf_coe, hSf]; exact Finset.mem_insert_self _ _
  have hq_mem : q ∈ S ∩ {p : Fin r × Fin s | p.1 = i} := by
    rw [← hSf_coe, hSf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let e₁ := boxProdCongr (Iso.refl (G := pathGraph r)) (cycleGraphAddIso s (-p.2))
  let S₁ := e₁ '' S
  have hS₁ : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S₁ :=
    e₁.isGeneralPositionSet_image_iff.mpr hS
  let j₀ : Fin s := -p.2 + q.2
  have hj₀_ne : j₀ ≠ 0 := by
    intro h
    have h2 : p.2 = q.2 := by
      have hj0 : -p.2 + q.2 = 0 := h
      calc p.2 = p.2 + 0 := (add_zero p.2).symm
        _ = p.2 + (-p.2 + q.2) := by rw [hj0]
        _ = q.2 := add_neg_cancel_left p.2 q.2
    exact hpq (Prod.ext (hp_mem.2.trans hq_mem.2.symm) h2)
  have hrow₁ : S₁ ∩ {x : Fin r × Fin s | x.1 = i} = {(i, 0), (i, j₀)} := by
    ext x
    constructor
    · rintro ⟨⟨y, hyS, rfl⟩, hx1⟩
      have hy1 : y.1 = i := by simpa [e₁] using hx1
      have hy_mem : y ∈ ({p, q} : Set (Fin r × Fin s)) := by
        have : y ∈ Sf := (Set.Finite.mem_toFinset _).mpr ⟨hyS, hy1⟩
        rw [hSf] at this
        simpa using this
      rcases hy_mem with rfl | rfl
      · left; exact Prod.ext (by simpa [e₁] using hp_mem.2) (by simp [e₁])
      · right; exact Prod.ext (by simpa [e₁] using hq_mem.2) (by simp [e₁, j₀])
    · rintro (rfl | rfl)
      · refine ⟨⟨p, hp_mem.1, Prod.ext (by simpa [e₁] using hp_mem.2) (by simp [e₁])⟩, rfl⟩
      · refine ⟨⟨q, hq_mem.1, Prod.ext (by simpa [e₁] using hq_mem.2) (by simp [e₁, j₀])⟩, rfl⟩
  rw [← Set.ncard_image_of_injective S e₁.injective]
  change S₁.ncard ≤ 4
  rcases le_or_gt (2 * j₀.val) s with hj₀ | hj₀
  · exact lem_general_iii_normalized hr hs hS₁ (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj₀_ne))
      hj₀ hrow₁
  · let e₂ := boxProdCongr (Iso.refl (G := pathGraph r)) (cycleGraphNegIso s)
    let S₂ := e₂ '' S₁
    have hS₂ : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S₂ :=
      e₂.isGeneralPositionSet_image_iff.mpr hS₁
    let j : Fin s := -j₀
    have hj_val : j.val = s - j₀.val := by
      dsimp [j]
      rw [Fin.val_neg]
      split_ifs with h0
      · exact absurd h0 hj₀_ne
      · rfl
    have hj_pos : 1 ≤ j.val := by
      have hjlt := j₀.isLt
      omega
    have hj_half : 2 * j.val ≤ s := by
      have hjlt := j₀.isLt
      omega
    have hrow₂ : S₂ ∩ {x : Fin r × Fin s | x.1 = i} = {(i, 0), (i, j)} := by
      ext x
      constructor
      · rintro ⟨⟨y, hyS₁, rfl⟩, hx1⟩
        have hy1 : y.1 = i := by simpa [e₂] using hx1
        have hy_mem : y ∈ ({(i, 0), (i, j₀)} : Set (Fin r × Fin s)) := hrow₁ ▸ ⟨hyS₁, hy1⟩
        rcases hy_mem with rfl | rfl
        · left; ext <;> simp [e₂]
        · right; ext <;> simp [e₂, j]
      · rintro (rfl | rfl)
        · refine ⟨⟨(i, 0), (hrow₁ ▸ Set.mem_insert _ _).1, ?_⟩, rfl⟩
          ext <;> simp [e₂]
        · refine ⟨⟨(i, j₀), (hrow₁ ▸ Set.mem_insert_of_mem _ rfl).1, ?_⟩, rfl⟩
          ext <;> simp [e₂, j]
    rw [← Set.ncard_image_of_injective S₁ e₂.injective]
    exact lem_general_iii_normalized hr hs hS₂ hj_pos hj_half hrow₂

/-- **Lemma `lem:general`(iv)** (`main.tex:216`): if `r ≥ 6` and `P_r □ C_s` admits a general
position set `S` of cardinality `5` meeting every `^iC_s`-layer in at most `1` vertex, then
`gp(P_5 □ C_s) ≥ 5`. -/
theorem lem_general_iv {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S) (h5 : S.ncard = 5)
    (hrow : ∀ i : Fin r, (S ∩ {p : Fin r × Fin s | p.1 = i}).ncard ≤ 1) :
    5 ≤ (pathGraph 5 □ cycleGraph s).generalPositionNumber := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0.ne'
  obtain ⟨g, hginj, hgmem⟩ :=
    exists_inj_fin_of_le_ncard (Set.toFinite S) (by omega : 5 ≤ S.ncard)
  let σ := Tuple.sort (fun k ↦ (g k).1)
  let x : Fin 5 → Fin r × Fin (s' + 1) := g ∘ σ
  have hxinj : Function.Injective x := hginj.comp σ.injective
  have hxmem : ∀ k, x k ∈ S := fun k ↦ hgmem (σ k)
  have hmono : Monotone (fun k ↦ (x k).1) := Tuple.monotone_sort (fun k ↦ (g k).1)
  have hx1_inj : Function.Injective (fun k ↦ (x k).1) := fun a b hab ↦ by
    by_contra hne
    have h2 : 2 ≤ (S ∩ {p : Fin r × Fin (s' + 1) | p.1 = (x a).1}).ncard := by
      have hsub : ({x a, x b} : Set (Fin r × Fin (s' + 1))) ⊆
          S ∩ {p : Fin r × Fin (s' + 1) | p.1 = (x a).1} := by
        rintro p (rfl | rfl)
        · exact ⟨hxmem a, rfl⟩
        · exact ⟨hxmem b, hab.symm⟩
      have hne' : x a ≠ x b := fun h ↦ hne (hxinj h)
      simpa [Set.ncard_pair hne'] using Set.ncard_le_ncard hsub (Set.toFinite _)
    exact absurd (h2.trans (hrow (x a).1)) (by decide)
  have hx1_strict : StrictMono (fun k ↦ (x k).1) :=
    hmono.strictMono_of_injective hx1_inj
  let f : Fin 5 → Fin 5 × Fin (s' + 1) := fun k ↦ (k, (x k).2)
  have hfinj : Function.Injective f := fun a b h ↦ congrArg Prod.fst h
  let S' : Set (Fin 5 × Fin (s' + 1)) := Set.range f
  have hS'_card : S'.ncard = 5 := by
    dsimp only [S']
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_fin]
  have hS'_gp : (pathGraph 5 □ cycleGraph (s' + 1)).IsGeneralPositionSet S' := by
    have hconn := connected_pathGraph_boxProd_cycleGraph (by decide : 0 < 5) hs0
    rw [hconn.preconnected.isGeneralPositionSet_iff_dist_ne]
    rintro _ _ _ ⟨p, rfl⟩ ⟨r', rfl⟩ ⟨q, rfl⟩ hqp hqr heq
    have hpq' : q ≠ p := fun h ↦ hqp (congrArg f h)
    have hqr' : q ≠ r' := fun h ↦ hqr (congrArg f h)
    rw [dist_pathGraph_boxProd_cycleGraph (by decide) hs0,
      dist_pathGraph_boxProd_cycleGraph (by decide) hs0,
      dist_pathGraph_boxProd_cycleGraph (by decide) hs0] at heq
    dsimp [f] at heq
    have htriC : (cycleGraph (s' + 1)).dist (x p).2 (x r').2 ≤
        (cycleGraph (s' + 1)).dist (x p).2 (x q).2 +
          (cycleGraph (s' + 1)).dist (x q).2 (x r').2 :=
      connected_cycleGraph_add_one.dist_triangle
    rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph] at htriC
    have hbtw : (p.val ≤ q.val ∧ q.val ≤ r'.val) ∨ (r'.val ≤ q.val ∧ q.val ≤ p.val) := by
      by_contra hno
      omega
    have heqC : min ((x p).2 - (x r').2).val ((x r').2 - (x p).2).val =
        min ((x p).2 - (x q).2).val ((x q).2 - (x p).2).val +
          min ((x q).2 - (x r').2).val ((x r').2 - (x q).2).val := by
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hbtwX : ((x p).1.val ≤ (x q).1.val ∧ (x q).1.val ≤ (x r').1.val) ∨
        ((x r').1.val ≤ (x q).1.val ∧ (x q).1.val ≤ (x p).1.val) := by
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hx1_strict.monotone h1, hx1_strict.monotone h2⟩
      · exact Or.inr ⟨hx1_strict.monotone h1, hx1_strict.monotone h2⟩
    apply not_gp_of_dist_eq hr0 hs0 hS (hxmem p) (hxmem q) (hxmem r')
      (fun h ↦ hpq' (hxinj h)) (fun h ↦ hqr' (hxinj h))
    rw [dist_pathGraph_boxProd_cycleGraph hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph hr0 hs0]
    rcases hbtwX with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact calc 5 = S'.ncard := hS'_card.symm
    _ ≤ (pathGraph 5 □ cycleGraph (s' + 1)).generalPositionNumber :=
      hS'_gp.ncard_le_generalPositionNumber

end LemmaGeneral

end Papers.arxiv_1907_04535
