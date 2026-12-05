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

public import Papers.arxiv_1907_04535.CylindersGeneral

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Universal General Position Upper Bounds for Cylinder Graphs

This module proves the universal upper bound `|S| ≤ 5` for every general position set `S` in
`pathGraph r □ cycleGraph s` (`2 ≤ r`, `3 ≤ s`), together with the sharp upper bound `|S| ≤ 4`
for `s ∈ {3, 4, 5, 6, 8}`, following `main.tex:282, 298-954` of `arXiv:1907.04535` via
cyclic-arc double counting and the Case 1 grid-embedding reduction (`|S_1| = 4 → |S_2| ≤ 1`),
under standard Lean axioms.

## Main declarations

- **Universal upper bound**:
  `Papers.arxiv_1907_04535.ncard_le_five_of_isGeneralPositionSet_pathGraph_boxProd_cycleGraph`.
- **Small-cycle upper bounds**:
  `Papers.arxiv_1907_04535.ncard_le_four_of_s_in_three_four_six_eight`,
  `Papers.arxiv_1907_04535.ncard_le_four_of_s_eq_five`.

## Source correspondence

-  upper-bound argument (`main.tex:282, 298-954`):
  `ncard_le_five_of_isGeneralPositionSet_pathGraph_boxProd_cycleGraph`,
  `ncard_le_four_of_s_in_three_four_six_eight`, `ncard_le_four_of_s_eq_five`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Erratum 2.
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Distance and Grid Helpers -/

section CylinderUpperHelpers

private lemma exists_inj_fin_of_le_ncard {α : Type*} {S : Set α} (hfin : S.Finite) {k : ℕ}
    (hk : k ≤ S.ncard) : ∃ g : Fin k → α, Function.Injective g ∧ ∀ i, g i ∈ S := by
  classical
  let Sf : Finset α := hfin.toFinset
  have hcard : k ≤ Sf.card := by simpa [Sf, Set.ncard_eq_toFinset_card S hfin] using hk
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ T := (T.equivFinOfCardEq hTcard).symm
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
  exact hfin.mem_toFinset.mp (hTsub (e i).2)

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

private lemma grid_not_between {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {S : Set (Fin r × Fin m)} (hS : (pathGraph r □ pathGraph m).IsGeneralPositionSet S)
    {u x v : Fin r × Fin m} (hu : u ∈ S) (hx : x ∈ S) (hv : v ∈ S)
    (hxu : x ≠ u) (hxv : x ≠ v)
    (h1 : (u.1.val ≤ x.1.val ∧ x.1.val ≤ v.1.val) ∨
      (v.1.val ≤ x.1.val ∧ x.1.val ≤ u.1.val))
    (h2 : (u.2.val ≤ x.2.val ∧ x.2.val ≤ v.2.val) ∨
      (v.2.val ≤ x.2.val ∧ x.2.val ≤ u.2.val)) : False := by
  have hconn : (pathGraph r □ pathGraph m).Connected :=
    (connected_pathGraph.mpr hr.ne').boxProd (connected_pathGraph.mpr hm.ne')
  have hgp := hconn.preconnected.isGeneralPositionSet_iff_dist_ne.mp hS hu hv hx hxu hxv
  have hdist : ∀ a b : Fin r × Fin m, (pathGraph r □ pathGraph m).dist a b =
      Int.natAbs ((a.1.val : ℤ) - b.1.val) + Int.natAbs ((a.2.val : ℤ) - b.2.val) :=
    fun a b ↦ by
      rw [(connected_pathGraph.mpr hr.ne').dist_boxProd_eq (connected_pathGraph.mpr hm.ne') a b,
        dist_pathGraph, dist_pathGraph]
  rw [hdist u v, hdist u x, hdist x v] at hgp
  apply hgp
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega

end CylinderUpperHelpers

/-! ### 2. Arc Double-Counting, Case 1 Reduction, and Upper Bounds -/

section CaseOneReduction

private lemma grid_four_structure {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {Q : Set (Fin r × Fin m)} (hQ : (pathGraph r □ pathGraph m).IsGeneralPositionSet Q)
    (p : Fin 4 → Fin r × Fin m) (hpinj : Function.Injective p) (hpmem : ∀ t, p t ∈ Q)
    (hmono : Monotone (fun t ↦ (p t).1)) :
    (p 0).1.val < (p 1).1.val ∧ (p 1).1.val ≤ (p 2).1.val ∧ (p 2).1.val < (p 3).1.val ∧
      (((p 1).2.val < (p 0).2.val ∧ (p 1).2.val < (p 3).2.val ∧
          (p 0).2.val < (p 2).2.val ∧ (p 3).2.val < (p 2).2.val) ∨
        ((p 2).2.val < (p 0).2.val ∧ (p 2).2.val < (p 3).2.val ∧
          (p 0).2.val < (p 1).2.val ∧ (p 3).2.val < (p 1).2.val)) := by
  have hx01_le : (p 0).1.val ≤ (p 1).1.val := hmono (by decide : (0 : Fin 4) ≤ 1)
  have hx12_le : (p 1).1.val ≤ (p 2).1.val := hmono (by decide : (1 : Fin 4) ≤ 2)
  have hx23_le : (p 2).1.val ≤ (p 3).1.val := hmono (by decide : (2 : Fin 4) ≤ 3)
  have hpne : ∀ a b : Fin 4, a ≠ b → p a ≠ p b := fun a b hab h ↦ hab (hpinj h)
  have hx01 : (p 0).1.val < (p 1).1.val := by
    refine lt_of_le_of_ne hx01_le fun heq ↦ ?_
    have hyne : (p 0).2.val ≠ (p 1).2.val := fun hy ↦
      hpne 0 1 (by decide) (Prod.ext (Fin.ext heq) (Fin.ext hy))
    rcases lt_or_gt_of_ne hyne with h01 | h10
    · have h02 : (p 0).2.val < (p 2).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 0) (hpmem 2)
          (hpne 0 1 (by decide)) (hpne 0 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      have h21 : (p 2).2.val < (p 1).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
          (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      have h03 : (p 0).2.val < (p 3).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 0) (hpmem 3)
          (hpne 0 1 (by decide)) (hpne 0 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      have h31 : (p 3).2.val < (p 1).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 3)
          (hpne 1 0 (by decide)) (hpne 1 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      rcases le_total (p 2).2.val (p 3).2.val with h23 | h32
      · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 2) (hpmem 3)
          (hpne 2 0 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      · exact grid_not_between hr hm hQ (hpmem 1) (hpmem 2) (hpmem 3)
          (hpne 2 1 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    · have h12 : (p 1).2.val < (p 2).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
          (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      have h20 : (p 2).2.val < (p 0).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 0) (hpmem 2)
          (hpne 0 1 (by decide)) (hpne 0 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      have h13 : (p 1).2.val < (p 3).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 3)
          (hpne 1 0 (by decide)) (hpne 1 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      have h30 : (p 3).2.val < (p 0).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 0) (hpmem 3)
          (hpne 0 1 (by decide)) (hpne 0 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      rcases le_total (p 2).2.val (p 3).2.val with h23 | h32
      · exact grid_not_between hr hm hQ (hpmem 1) (hpmem 2) (hpmem 3)
          (hpne 2 1 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 2) (hpmem 3)
          (hpne 2 0 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
  have hx23 : (p 2).1.val < (p 3).1.val := by
    refine lt_of_le_of_ne hx23_le fun heq ↦ ?_
    have hyne : (p 2).2.val ≠ (p 3).2.val := fun hy ↦
      hpne 2 3 (by decide) (Prod.ext (Fin.ext heq) (Fin.ext hy))
    rcases lt_or_gt_of_ne hyne with h23 | h32
    · have h20 : (p 2).2.val < (p 0).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 2) (hpmem 3)
          (hpne 2 0 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      have h03 : (p 0).2.val < (p 3).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 3) (hpmem 2)
          (hpne 3 0 (by decide)) (hpne 3 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      have h21 : (p 2).2.val < (p 1).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 2) (hpmem 3)
          (hpne 2 1 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      have h13 : (p 1).2.val < (p 3).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 3) (hpmem 2)
          (hpne 3 1 (by decide)) (hpne 3 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      rcases le_total (p 0).2.val (p 1).2.val with h01 | h10
      · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 3)
          (hpne 1 0 (by decide)) (hpne 1 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
          (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    · have h30 : (p 3).2.val < (p 0).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 3) (hpmem 2)
          (hpne 3 0 (by decide)) (hpne 3 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      have h02 : (p 0).2.val < (p 2).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 0) (hpmem 2) (hpmem 3)
          (hpne 2 0 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      have h31 : (p 3).2.val < (p 1).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 3) (hpmem 2)
          (hpne 3 1 (by decide)) (hpne 3 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      have h12 : (p 1).2.val < (p 2).2.val := by
        by_contra hle
        exact grid_not_between hr hm hQ (hpmem 1) (hpmem 2) (hpmem 3)
          (hpne 2 1 (by decide)) (hpne 2 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
      rcases le_total (p 0).2.val (p 1).2.val with h01 | h10
      · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
          (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 3)
          (hpne 1 0 (by decide)) (hpne 1 3 (by decide))
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
  refine ⟨hx01, hx12_le, hx23, ?_⟩
  have hy10_ne : (p 1).2.val ≠ (p 0).2.val := fun heq ↦ by
    rcases le_total (p 0).2.val (p 2).2.val with h02 | h20
    · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
        (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    · exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
        (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
  rcases lt_or_gt_of_ne hy10_ne with hy10 | hy01
  · left
    have hy13 : (p 1).2.val < (p 3).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 3)
        (hpne 1 0 (by decide)) (hpne 1 3 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    have hy12 : (p 1).2.val < (p 2).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
        (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    have hy32 : (p 3).2.val < (p 2).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 1) (hpmem 2) (hpmem 3)
        (hpne 2 1 (by decide)) (hpne 2 3 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hy02 : (p 0).2.val < (p 2).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 0) (hpmem 2) (hpmem 3)
        (hpne 2 0 (by decide)) (hpne 2 3 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    exact ⟨hy10, hy13, hy02, hy32⟩
  · right
    have hy31 : (p 3).2.val < (p 1).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 3)
        (hpne 1 0 (by decide)) (hpne 1 3 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hy21 : (p 2).2.val < (p 1).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 0) (hpmem 1) (hpmem 2)
        (hpne 1 0 (by decide)) (hpne 1 2 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hy23 : (p 2).2.val < (p 3).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 1) (hpmem 2) (hpmem 3)
        (hpne 2 1 (by decide)) (hpne 2 3 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    have hy20 : (p 2).2.val < (p 0).2.val := by
      by_contra hle
      exact grid_not_between hr hm hQ (hpmem 0) (hpmem 2) (hpmem 3)
        (hpne 2 0 (by decide)) (hpne 2 3 (by decide))
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    exact ⟨hy20, hy23, hy01, hy31⟩

private lemma case_one_S2_constraints {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s)
    {T : Set (Fin r × Fin s)} (hT : (pathGraph r □ cycleGraph s).IsGeneralPositionSet T)
    {q₀ q₁ q₂ q₃ : Fin r × Fin s} (hq₀ : q₀ ∈ T) (hq₁ : q₁ ∈ T) (hq₂ : q₂ ∈ T) (hq₃ : q₃ ∈ T)
    (hx01 : q₀.1.val < q₁.1.val) (hx12 : q₁.1.val ≤ q₂.1.val) (hx23 : q₂.1.val < q₃.1.val)
    (hy10 : q₁.2.val < q₀.2.val) (hy13 : q₁.2.val < q₃.2.val)
    (hy02 : q₀.2.val < q₂.2.val) (hy32 : q₃.2.val < q₂.2.val) (hy2_half : q₂.2.val ≤ s / 2)
    {w : Fin r × Fin s} (hw : w ∈ T) (hwy : s / 2 < w.2.val) :
    q₁.1.val < w.1.val ∧ w.1.val < q₂.1.val ∧
      2 * (w.2.val - q₀.2.val) < s ∧ s < 2 * (w.2.val - q₃.2.val) := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hw_lt : w.2.val < s := w.2.isLt
  have hne_w1 : w ≠ q₁ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; omega
  have hne_w2 : w ≠ q₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; omega
  have hne_w0 : w ≠ q₀ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; omega
  have hne_w3 : w ≠ q₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; omega
  have hne_13 : q₁ ≠ q₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; omega
  have hne_23 : q₂ ≠ q₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; omega
  have hne_01 : q₀ ≠ q₁ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; omega
  have hne_02 : q₀ ≠ q₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; omega
  have hx_lo : q₁.1.val < w.1.val := by
    by_contra hle
    rcases le_or_gt (2 * (w.2.val - q₃.2.val)) s with hleC | hgtC
    · apply not_gp_of_dist_eq hr0 hs0 hT hw hq₂ hq₃ hne_w2.symm hne_23
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
      omega
    · apply not_gp_of_dist_eq hr0 hs0 hT hw hq₁ hq₃ hne_w1.symm hne_13
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
      omega
  have hx_hi : w.1.val < q₂.1.val := by
    by_contra hle
    rcases le_or_gt (2 * (w.2.val - q₀.2.val)) s with hleC | hgtC
    · apply not_gp_of_dist_eq hr0 hs0 hT hq₀ hq₂ hw hne_02.symm hne_w2.symm
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
      omega
    · apply not_gp_of_dist_eq hr0 hs0 hT hq₀ hq₁ hw hne_01.symm hne_w1.symm
      rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
        dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
      omega
  have hy_ub : 2 * (w.2.val - q₀.2.val) < s := by
    by_contra hle
    apply not_gp_of_dist_eq hr0 hs0 hT hq₀ hq₁ hw hne_01.symm hne_w1.symm
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
    omega
  have hy_lb : s < 2 * (w.2.val - q₃.2.val) := by
    by_contra hle
    apply not_gp_of_dist_eq hr0 hs0 hT hw hq₂ hq₃ hne_w2.symm hne_23
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
    omega
  exact ⟨hx_lo, hx_hi, hy_ub, hy_lb⟩

private lemma case_one_S2_subsingleton {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s)
    {T : Set (Fin r × Fin s)} (hT : (pathGraph r □ cycleGraph s).IsGeneralPositionSet T)
    {q₀ q₁ q₂ q₃ : Fin r × Fin s} (hq₀ : q₀ ∈ T) (hq₁ : q₁ ∈ T) (hq₂ : q₂ ∈ T) (hq₃ : q₃ ∈ T)
    (hx01 : q₀.1.val < q₁.1.val) (hx12 : q₁.1.val ≤ q₂.1.val) (hx23 : q₂.1.val < q₃.1.val)
    (hy10 : q₁.2.val < q₀.2.val) (hy13 : q₁.2.val < q₃.2.val)
    (hy02 : q₀.2.val < q₂.2.val) (hy32 : q₃.2.val < q₂.2.val) (hy2_half : q₂.2.val ≤ s / 2) :
    (T ∩ {p : Fin r × Fin s | s / 2 < p.2.val}).Subsingleton := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  suffices hmain : ∀ w w' : Fin r × Fin s, w ∈ T → s / 2 < w.2.val →
      w' ∈ T → s / 2 < w'.2.val → w ≠ w' → w.1.val ≤ w'.1.val → False by
    rintro w ⟨hwT, hwy⟩ w' ⟨hw'T, hw'y⟩
    by_contra hne
    rcases le_total w.1.val w'.1.val with hle | hge
    · exact False.elim (hmain w w' hwT hwy hw'T hw'y hne hle)
    · exact False.elim (hmain w' w hw'T hw'y hwT hwy (Ne.symm hne) hge)
  intro w w' hwT hwy hw'T hw'y hne hwx
  obtain ⟨hx1w, hwx2, hyw0, hyw3⟩ := case_one_S2_constraints hr hs hT hq₀ hq₁ hq₂ hq₃
    hx01 hx12 hx23 hy10 hy13 hy02 hy32 hy2_half hwT hwy
  obtain ⟨hx1w', hwx2', hyw'0, hyw'3⟩ := case_one_S2_constraints hr hs hT hq₀ hq₁ hq₂ hq₃
    hx01 hx12 hx23 hy10 hy13 hy02 hy32 hy2_half hw'T hw'y
  have hne_w0 : w ≠ q₀ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; omega
  have hne_w'2 : w' ≠ q₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; omega
  have hw_lt : w.2.val < s := w.2.isLt
  have hw'_lt : w'.2.val < s := w'.2.isLt
  rcases le_total w.2.val w'.2.val with hle | hge
  · apply not_gp_of_dist_eq hr0 hs0 hT hq₀ hwT hw'T hne_w0 hne
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
    omega
  · apply not_gp_of_dist_eq hr0 hs0 hT hwT hw'T hq₂ (Ne.symm hne) hne_w'2
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
    omega

private lemma exists_case_one_of_arc {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s)
    {T : Finset (Fin r × Fin s)}
    (hT : (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T : Set (Fin r × Fin s)))
    (off : Fin s)
    (hoff : 4 ≤ (T.filter fun p : Fin r × Fin s ↦ (p.2 - off).val < s / 2 + 1).card) :
    ∃ (T' : Finset (Fin r × Fin s)) (q₀ q₁ q₂ q₃ : Fin r × Fin s),
      (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T' : Set (Fin r × Fin s)) ∧
      T'.card = T.card ∧
      q₀ ∈ T' ∧ q₁ ∈ T' ∧ q₂ ∈ T' ∧ q₃ ∈ T' ∧
      q₀.1.val < q₁.1.val ∧ q₁.1.val ≤ q₂.1.val ∧ q₂.1.val < q₃.1.val ∧
      q₁.2.val < q₀.2.val ∧ q₁.2.val < q₃.2.val ∧
      q₀.2.val < q₂.2.val ∧ q₃.2.val < q₂.2.val ∧ q₂.2.val ≤ s / 2 ∧
      (T'.filter (fun p : Fin r × Fin s ↦ s / 2 < p.2.val)).card = T.card - 4 := by
  classical
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have : NeZero s := ⟨hs0.ne'⟩
  let m : ℕ := s / 2 + 1
  have hm_pos : 0 < m := by omega
  have hm_le : m ≤ s := by omega
  let arcOff : Finset (Fin r × Fin s) := T.filter fun p ↦ (p.2 - off).val < m
  let e := boxProdCongr (Iso.refl (G := pathGraph r)) (cycleGraphAddIso s (-off))
  let T₁ : Finset (Fin r × Fin s) := T.map e.toEquiv.toEmbedding
  have hT₁_coe : (T₁ : Set (Fin r × Fin s)) = e '' (T : Set (Fin r × Fin s)) := by simp [T₁]
  have hT₁ : (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T₁ : Set (Fin r × Fin s)) :=
    hT₁_coe ▸ e.isGeneralPositionSet_image_iff.mpr hT
  let S₁ : Finset (Fin r × Fin s) := T₁.filter fun p ↦ p.2.val ≤ s / 2
  have hS₁_map : arcOff.map e.toEquiv.toEmbedding = S₁ := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, RelIso.coe_fn_toEquiv,
      Function.Embedding.coeFn_mk, S₁, T₁, arcOff]
    constructor
    · rintro ⟨p, ⟨hpT, hp_lt⟩, rfl⟩
      refine ⟨⟨p, hpT, rfl⟩, ?_⟩
      change (-off + p.2).val ≤ s / 2
      rw [neg_add_eq_sub]
      omega
    · rintro ⟨⟨p, hpT, rfl⟩, hle⟩
      refine ⟨p, ⟨hpT, ?_⟩, rfl⟩
      have hsub : -off + p.2 = p.2 - off := neg_add_eq_sub _ _
      change (-off + p.2).val ≤ s / 2 at hle
      rw [hsub] at hle
      omega
  have hS₁_ge : 4 ≤ S₁.card := by
    rw [← hS₁_map, Finset.card_map]
    exact hoff
  let f : Fin r × Fin m → Fin r × Fin s := fun p ↦ (p.1, Fin.castLE hm_le p.2)
  have hfinj : Function.Injective f := fun a b h ↦
    Prod.ext (congrArg (fun p : Fin r × Fin s ↦ p.1) h)
      (Fin.castLE_injective hm_le (congrArg (fun p : Fin r × Fin s ↦ p.2) h))
  have hf_edist : ∀ u v : Fin r × Fin m,
      (pathGraph r □ pathGraph m).edist u v =
        (pathGraph r □ cycleGraph s).edist (f u) (f v) := fun u v ↦ by
    refine edist_prod_map_of_edist_eq (fun _ _ ↦ rfl) (fun a b ↦ ?_) u v
    simpa [m] using edist_pathGraph_cycleGraph_add hs0 (le_refl m) 0 a b
  let Q : Set (Fin r × Fin m) := f ⁻¹' (S₁ : Set (Fin r × Fin s))
  have hQ_gp : (pathGraph r □ pathGraph m).IsGeneralPositionSet Q :=
    isGeneralPositionSet_preimage_of_forall_edist_eq hf_edist
      (hT₁.subset fun p hp ↦ (Finset.mem_filter.mp hp).1)
  have hQ_img : f '' Q = (S₁ : Set (Fin r × Fin s)) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      have hle : q.2.val ≤ s / 2 := (Finset.mem_filter.mp hq).2
      refine ⟨(q.1, ⟨q.2.val, by omega⟩), ?_, Prod.ext rfl (Fin.ext rfl)⟩
      simpa [Q, f] using hq
  have hQ_card : Q.ncard = S₁.card := by
    rw [← Set.ncard_coe_finset, ← hQ_img, Set.ncard_image_of_injective Q hfinj]
  have hQ_le : Q.ncard ≤ 4 := ncard_le_four_of_isGeneralPositionSet_pathGraph_boxProd hQ_gp
  have hS₁_eq : S₁.card = 4 := by omega
  have hT₁_card : T₁.card = T.card := by simp [T₁]
  have hS₂_card : (T₁.filter fun p : Fin r × Fin s ↦ s / 2 < p.2.val).card = T.card - 4 := by
    have hpart : S₁.card + (T₁.filter fun p : Fin r × Fin s ↦ s / 2 < p.2.val).card = T₁.card := by
      have hneg : (T₁.filter fun p : Fin r × Fin s ↦ s / 2 < p.2.val) =
          T₁.filter fun p : Fin r × Fin s ↦ ¬ (p.2.val ≤ s / 2) := by
        ext p; simp [not_le]
      rw [hneg]
      exact Finset.card_filter_add_card_filter_not (s := T₁) (p := fun p ↦ p.2.val ≤ s / 2)
    omega
  obtain ⟨g, hginj, hgmem⟩ :=
    exists_inj_fin_of_le_ncard (Set.toFinite Q) (by omega : 4 ≤ Q.ncard)
  let σ := Tuple.sort (fun t ↦ (g t).1)
  let p : Fin 4 → Fin r × Fin m := g ∘ σ
  have hpinj : Function.Injective p := hginj.comp σ.injective
  have hpmem : ∀ t, p t ∈ Q := fun t ↦ hgmem (σ t)
  have hpmemT : ∀ t, f (p t) ∈ T₁ := fun t ↦ (Finset.mem_filter.mp (hpmem t)).1
  have hpmono : Monotone (fun t ↦ (p t).1) := Tuple.monotone_sort (fun t ↦ (g t).1)
  obtain ⟨hx01, hx12, hx23, hord⟩ := grid_four_structure hr0 hm_pos hQ_gp p hpinj hpmem hpmono
  rcases hord with ⟨hy10, hy13, hy02, hy32⟩ | ⟨hy20, hy23, hy01, hy31⟩
  · refine ⟨T₁, f (p 0), f (p 1), f (p 2), f (p 3), hT₁, hT₁_card,
      hpmemT 0, hpmemT 1, hpmemT 2, hpmemT 3, hx01, hx12, hx23,
      hy10, hy13, hy02, hy32, ?_, hS₂_card⟩
    exact (Finset.mem_filter.mp (hpmem 2)).2
  · let eRev := boxProdCongr (TauCeti.pathGraphRevIso r) (Iso.refl (G := cycleGraph s))
    let T₂ : Finset (Fin r × Fin s) := T₁.map eRev.toEquiv.toEmbedding
    have hT₂_coe : (T₂ : Set (Fin r × Fin s)) = eRev '' (T₁ : Set (Fin r × Fin s)) := by
      simp [T₂]
    have hT₂ : (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T₂ : Set (Fin r × Fin s)) :=
      hT₂_coe ▸ eRev.isGeneralPositionSet_image_iff.mpr hT₁
    have hT₂_card : T₂.card = T.card := by simp [T₂, hT₁_card]
    have hS₂'_card : (T₂.filter fun x : Fin r × Fin s ↦ s / 2 < x.2.val).card = T.card - 4 := by
      have hmap : ((T₁.filter fun x : Fin r × Fin s ↦ s / 2 < x.2.val).map
          eRev.toEquiv.toEmbedding) = T₂.filter fun x : Fin r × Fin s ↦ s / 2 < x.2.val := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, RelIso.coe_fn_toEquiv,
          Function.Embedding.coeFn_mk, T₂]
        constructor
        · rintro ⟨y, ⟨hyT₁, hy2⟩, rfl⟩
          exact ⟨⟨y, hyT₁, rfl⟩, by simpa [eRev] using hy2⟩
        · rintro ⟨⟨y, hyT₁, rfl⟩, hx2⟩
          exact ⟨y, ⟨hyT₁, by simpa [eRev] using hx2⟩, rfl⟩
      rw [← hmap, Finset.card_map, hS₂_card]
    have hmem2 : ∀ t, eRev (f (p t)) ∈ T₂ := fun t ↦
      Finset.mem_map.mpr ⟨f (p t), hpmemT t, rfl⟩
    have hx_rev : ∀ t : Fin 4, (eRev (f (p t))).1.val = r - 1 - (p t).1.val := fun t ↦ by
      simp [eRev, f, TauCeti.pathGraphRevIso_apply]; omega
    have hy_rev : ∀ t : Fin 4, (eRev (f (p t))).2.val = (p t).2.val := fun t ↦ by
      simp [eRev, f]
    have h3lt : (p 3).1.val < r := (p 3).1.isLt
    have h2lt : (p 2).1.val < r := (p 2).1.isLt
    have h1lt : (p 1).1.val < r := (p 1).1.isLt
    have h0lt : (p 0).1.val < r := (p 0).1.isLt
    have h1_half : (eRev (f (p 1))).2.val ≤ s / 2 := by
      have hle := (Finset.mem_filter.mp (hpmem 1)).2
      simpa [eRev] using hle
    refine ⟨T₂, eRev (f (p 3)), eRev (f (p 2)), eRev (f (p 1)), eRev (f (p 0)), hT₂, hT₂_card,
      hmem2 3, hmem2 2, hmem2 1, hmem2 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1_half, hS₂'_card⟩
    · rw [hx_rev, hx_rev]; omega
    · rw [hx_rev, hx_rev]; omega
    · rw [hx_rev, hx_rev]; omega
    · rw [hy_rev, hy_rev]; exact hy23
    · rw [hy_rev, hy_rev]; exact hy20
    · rw [hy_rev, hy_rev]; exact hy31
    · rw [hy_rev, hy_rev]; exact hy01

private lemma exists_arc_shift_of_card {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s)
    {T : Finset (Fin r × Fin s)}
    (hT : (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T : Set (Fin r × Fin s)))
    (hmul : 3 * s < T.card * (s / 2 + 1)) :
    ∃ (T' : Finset (Fin r × Fin s)) (q₀ q₁ q₂ q₃ : Fin r × Fin s),
      (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T' : Set (Fin r × Fin s)) ∧
      T'.card = T.card ∧
      q₀ ∈ T' ∧ q₁ ∈ T' ∧ q₂ ∈ T' ∧ q₃ ∈ T' ∧
      q₀.1.val < q₁.1.val ∧ q₁.1.val ≤ q₂.1.val ∧ q₂.1.val < q₃.1.val ∧
      q₁.2.val < q₀.2.val ∧ q₁.2.val < q₃.2.val ∧
      q₀.2.val < q₂.2.val ∧ q₃.2.val < q₂.2.val ∧ q₂.2.val ≤ s / 2 ∧
      (T'.filter (fun p : Fin r × Fin s ↦ s / 2 < p.2.val)).card = T.card - 4 := by
  classical
  have hs0 : 0 < s := by omega
  have : NeZero s := ⟨hs0.ne'⟩
  let m : ℕ := s / 2 + 1
  have hm_le : m ≤ s := by omega
  let arc : Fin s → Finset (Fin r × Fin s) := fun off ↦ T.filter fun p ↦ (p.2 - off).val < m
  have hsum : ∑ off : Fin s, (arc off).card = T.card * m := by
    simp only [arc, Finset.card_filter]
    rw [Finset.sum_comm]
    have heach : ∀ p : Fin r × Fin s,
        (∑ off : Fin s, if (p.2 - off).val < m then 1 else 0) = m := by
      intro p
      let eqv : Fin s ≃ Fin s :=
        ⟨fun off ↦ p.2 - off, fun d ↦ p.2 - d, fun off ↦ sub_sub_cancel p.2 off,
          fun d ↦ sub_sub_cancel p.2 d⟩
      have h1 : (∑ off : Fin s, if (p.2 - off).val < m then 1 else 0) =
          ∑ d : Fin s, if d.val < m then 1 else 0 :=
        Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
      rw [h1, ← Finset.card_filter]
      have hfilt : Finset.univ.filter (fun d : Fin s ↦ d.val < m) =
          (Finset.univ : Finset (Fin m)).map
            ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩ := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hd
          exact ⟨⟨d.val, hd⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩
          exact k.isLt
      rw [hfilt, Finset.card_map, Finset.card_fin]
    rw [Finset.sum_congr rfl fun p _ ↦ heach p, Finset.sum_const, smul_eq_mul]
  have hex_off : ∃ off : Fin s, 4 ≤ (arc off).card := by
    by_contra hno
    push Not at hno
    have hle : ∑ off : Fin s, (arc off).card ≤ ∑ _off : Fin s, 3 :=
      Finset.sum_le_sum fun off _ ↦ Nat.le_of_lt_succ (hno off)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    dsimp [m] at hle
    omega
  obtain ⟨off, hoff⟩ := hex_off
  exact exists_case_one_of_arc hr hs hT off hoff

/-- Universal upper bound (`main.tex:298-954`): for all `2 ≤ r` and `3 ≤ s`, every general
position set in `pathGraph r □ cycleGraph s` has cardinality at most `5`. -/
theorem ncard_le_five_of_isGeneralPositionSet_pathGraph_boxProd_cycleGraph {r s : ℕ}
    (hr : 2 ≤ r) (hs : 3 ≤ s) {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S) : S.ncard ≤ 5 := by
  by_contra hgt
  have h6 : 6 ≤ S.ncard := by omega
  obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S) h6
  let T : Finset (Fin r × Fin s) := Finset.univ.image g
  have hT_card : T.card = 6 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hT_sub : (T : Set (Fin r × Fin s)) ⊆ S := by
    rintro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, T] at hx
    obtain ⟨t, rfl⟩ := hx
    exact hgmem t
  have hT_gp : (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T : Set (Fin r × Fin s)) :=
    hS.subset hT_sub
  have hmul : 3 * s < T.card * (s / 2 + 1) := by rw [hT_card]; omega
  obtain ⟨T', q₀, q₁, q₂, q₃, hT', _, hq₀, hq₁, hq₂, hq₃, hx01, hx12, hx23,
      hy10, hy13, hy02, hy32, hy2_half, hS₂⟩ :=
    exists_arc_shift_of_card hr hs hT_gp hmul
  have hsub : (T'.filter fun p : Fin r × Fin s ↦ s / 2 < p.2.val).card ≤ 1 := by
    have hsubsing := case_one_S2_subsingleton hr hs hT' hq₀ hq₁ hq₂ hq₃
      hx01 hx12 hx23 hy10 hy13 hy02 hy32 hy2_half
    have hcoe : ((T'.filter fun p : Fin r × Fin s ↦ s / 2 < p.2.val : Finset (Fin r × Fin s)) :
        Set (Fin r × Fin s)) ⊆ (T' : Set (Fin r × Fin s)) ∩ {p | s / 2 < p.2.val} := by
      intro p hp
      simpa using Finset.mem_filter.mp hp
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hcoe (Set.toFinite _)).trans
      (Set.ncard_le_one_iff_subsingleton.mpr hsubsing)
  omega

/-- Upper bound `≤ 4` for general position sets in `P_r □ C_s` when `s ∈ {3, 4, 6, 8}`
(`r ≥ 2`). -/
theorem ncard_le_four_of_s_in_three_four_six_eight {r s : ℕ} (hr : 2 ≤ r)
    (hs_mem : s = 3 ∨ s = 4 ∨ s = 6 ∨ s = 8) {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S) : S.ncard ≤ 4 := by
  have hr0 : 0 < r := by omega
  have hs : 3 ≤ s := by rcases hs_mem with rfl | rfl | rfl | rfl <;> omega
  have hs0 : 0 < s := by omega
  by_contra hgt
  have h5 : 5 ≤ S.ncard := by omega
  obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S) h5
  let T : Finset (Fin r × Fin s) := Finset.univ.image g
  have hT_card : T.card = 5 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hT_sub : (T : Set (Fin r × Fin s)) ⊆ S := by
    rintro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, T] at hx
    obtain ⟨t, rfl⟩ := hx
    exact hgmem t
  have hT_gp : (pathGraph r □ cycleGraph s).IsGeneralPositionSet (T : Set (Fin r × Fin s)) :=
    hS.subset hT_sub
  have hmul : 3 * s < T.card * (s / 2 + 1) := by
    rw [hT_card]
    rcases hs_mem with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨T', q₀, q₁, q₂, q₃, hT', _, hq₀, hq₁, hq₂, hq₃, hx01, hx12, hx23,
      hy10, hy13, hy02, hy32, hy2_half, hS₂⟩ :=
    exists_arc_shift_of_card hr hs hT_gp hmul
  have hS₂_pos : 0 < (T'.filter fun p : Fin r × Fin s ↦ s / 2 < p.2.val).card := by omega
  obtain ⟨w, hw_filt⟩ := Finset.card_pos.mp hS₂_pos
  obtain ⟨hwT', hwy⟩ := Finset.mem_filter.mp hw_filt
  obtain ⟨hx1w, hwx2, hyw0, hyw3⟩ := case_one_S2_constraints hr hs hT' hq₀ hq₁ hq₂ hq₃
    hx01 hx12 hx23 hy10 hy13 hy02 hy32 hy2_half hwT' hwy
  have hq1_lt : q₁.2.val < s := q₁.2.isLt
  have hq2_lt : q₂.2.val < s := q₂.2.isLt
  have hw_lt : w.2.val < s := w.2.isLt
  rcases hs_mem with rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · have hq1_0 : q₁.2.val = 0 := by omega
    have hq2_4 : q₂.2.val = 4 := by omega
    have hw_6 : w.2.val = 6 := by omega
    have hne1w : w ≠ q₁ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin 8 ↦ p.2.val) h; omega
    have hne2w : w ≠ q₂ := fun h ↦ by
      have := congrArg (fun p : Fin r × Fin 8 ↦ p.2.val) h; omega
    apply not_gp_of_dist_eq hr0 hs0 hT' hq₁ hwT' hq₂ hne1w hne2w
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
      dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
    omega

private lemma fin5_arc_indicator (y off : Fin 5) :
    (if (y - off).val < 3 then 1 else 0) =
      (if y = off then 1 else 0) + (if y = off + 1 then 1 else 0) +
        (if y = off + 2 then 1 else 0) := by
  fin_cases y <;> fin_cases off <;> decide

/-- Upper bound `≤ 4` for general position sets in `P_r □ C_5` (`r ≥ 2`). -/
theorem ncard_le_four_of_s_eq_five {r : ℕ} (hr : 2 ≤ r) {S : Set (Fin r × Fin 5)}
    (hS : (pathGraph r □ cycleGraph 5).IsGeneralPositionSet S) : S.ncard ≤ 4 := by
  classical
  have hr0 : 0 < r := by omega
  by_contra hgt
  have h5 : 5 ≤ S.ncard := by omega
  obtain ⟨g, hginj, hgmem⟩ := exists_inj_fin_of_le_ncard (Set.toFinite S) h5
  let T : Finset (Fin r × Fin 5) := Finset.univ.image g
  have hT_card : T.card = 5 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hT_sub : (T : Set (Fin r × Fin 5)) ⊆ S := by
    rintro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, T] at hx
    obtain ⟨t, rfl⟩ := hx
    exact hgmem t
  have hT_gp : (pathGraph r □ cycleGraph 5).IsGeneralPositionSet (T : Set (Fin r × Fin 5)) :=
    hS.subset hT_sub
  let arc : Fin 5 → Finset (Fin r × Fin 5) := fun off ↦ T.filter fun p ↦ (p.2 - off).val < 3
  have h_no_four : ∀ off : Fin 5, (arc off).card ≤ 3 := by
    intro off
    by_contra h4
    obtain ⟨T', q₀, q₁, q₂, q₃, hT', _, hq₀, hq₁, hq₂, hq₃, hx01, hx12, hx23,
        hy10, hy13, hy02, hy32, hy2_half, hS₂⟩ :=
      exists_case_one_of_arc hr (by decide : 3 ≤ 5) hT_gp off
        (by simpa [arc] using Nat.succ_le_of_lt (Nat.lt_of_not_le h4))
    obtain ⟨w, hw_filt⟩ := Finset.card_pos.mp (by omega :
      0 < (T'.filter fun p : Fin r × Fin 5 ↦ 5 / 2 < p.2.val).card)
    obtain ⟨hwT', hwy⟩ := Finset.mem_filter.mp hw_filt
    obtain ⟨_, _, hyw0, hyw3⟩ := case_one_S2_constraints hr (by decide) hT' hq₀ hq₁ hq₂ hq₃
      hx01 hx12 hx23 hy10 hy13 hy02 hy32 hy2_half hwT' hwy
    have hw_lt : w.2.val < 5 := w.2.isLt
    omega
  have hsum : ∑ off : Fin 5, (arc off).card = 15 := by
    simp only [arc, Finset.card_filter]
    rw [Finset.sum_comm]
    have heach : ∀ p : Fin r × Fin 5,
        (∑ off : Fin 5, if (p.2 - off).val < 3 then 1 else 0) = 3 := by
      intro p
      let eqv : Fin 5 ≃ Fin 5 :=
        ⟨fun off ↦ p.2 - off, fun d ↦ p.2 - d, fun off ↦ sub_sub_cancel p.2 off,
          fun d ↦ sub_sub_cancel p.2 d⟩
      have h1 : (∑ off : Fin 5, if (p.2 - off).val < 3 then 1 else 0) =
          ∑ d : Fin 5, if d.val < 3 then 1 else 0 :=
        Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
      rw [h1]
      decide
    rw [Finset.sum_congr rfl fun p _ ↦ heach p, Finset.sum_const, hT_card]
    decide
  have hall3 : ∀ off : Fin 5, (arc off).card = 3 := fun off ↦ by
    by_contra hne
    have hlt : (arc off).card ≤ 2 := by have := h_no_four off; omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun o ↦ (arc o).card) (Finset.mem_univ off)
    have hrest : ∑ o ∈ Finset.univ.erase off, (arc o).card ≤ ∑ _o ∈ Finset.univ.erase off, 3 :=
      Finset.sum_le_sum fun o _ ↦ h_no_four o
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ off), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hrest
    omega
  let n : Fin 5 → ℕ := fun j ↦ (T.filter fun p ↦ p.2 = j).card
  have harc_sum : ∀ off : Fin 5, (arc off).card = n off + n (off + 1) + n (off + 2) := by
    intro off
    simp only [arc, n, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ fin5_arc_indicator p.2 off
  have hn_sum : n 0 + n 1 + n 2 + n 3 + n 4 = 5 := by
    have hc : ∑ j : Fin 5, n j = T.card := by
      simp only [n, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    rw [hT_card, Fin.sum_univ_five] at hc
    exact hc
  have hn_eq : ∀ j : Fin 5, n j = 1 := by
    have h0 : n 0 + n 1 + n 2 = 3 := by
      simpa only [show (0 : Fin 5) + 1 = 1 by decide, show (0 : Fin 5) + 2 = 2 by decide] using
        (harc_sum 0).symm.trans (hall3 0)
    have h1 : n 1 + n 2 + n 3 = 3 := by
      simpa only [show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) + 2 = 3 by decide] using
        (harc_sum 1).symm.trans (hall3 1)
    have h2 : n 2 + n 3 + n 4 = 3 := by
      simpa only [show (2 : Fin 5) + 1 = 3 by decide, show (2 : Fin 5) + 2 = 4 by decide] using
        (harc_sum 2).symm.trans (hall3 2)
    have h3 : n 3 + n 4 + n 0 = 3 := by
      simpa only [show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide] using
        (harc_sum 3).symm.trans (hall3 3)
    have h4 : n 4 + n 0 + n 1 = 3 := by
      simpa only [show (4 : Fin 5) + 1 = 0 by decide, show (4 : Fin 5) + 2 = 1 by decide] using
        (harc_sum 4).symm.trans (hall3 4)
    have hn0 : n 0 = 1 := by omega
    have hn1 : n 1 = 1 := by omega
    have hn2 : n 2 = 1 := by omega
    have hn3 : n 3 = 1 := by omega
    have hn4 : n 4 = 1 := by omega
    intro j
    fin_cases j
    · exact hn0
    · exact hn1
    · exact hn2
    · exact hn3
    · exact hn4
  have hex_v : ∀ j : Fin 5, ∃ v ∈ T, v.2 = j := fun j ↦ by
    have hpos : 0 < (T.filter fun p ↦ p.2 = j).card := by
      change 0 < n j; rw [hn_eq j]; decide
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  choose v hvT hv2 using hex_v
  have hnot_mono : ∀ j : Fin 5,
      ¬ ((v j).1.val ≤ (v (j + 1)).1.val ∧ (v (j + 1)).1.val ≤ (v (j + 2)).1.val) ∧
      ¬ ((v (j + 2)).1.val ≤ (v (j + 1)).1.val ∧ (v (j + 1)).1.val ≤ (v j).1.val) := by
    intro j
    have hne01 : v (j + 1) ≠ v j := fun h ↦ by
      have := congrArg Prod.snd h
      rw [hv2, hv2] at this
      fin_cases j <;> revert this <;> decide
    have hne12 : v (j + 1) ≠ v (j + 2) := fun h ↦ by
      have := congrArg Prod.snd h
      rw [hv2, hv2] at this
      fin_cases j <;> revert this <;> decide
    have hc01 : min ((v j).2 - (v (j + 1)).2).val ((v (j + 1)).2 - (v j).2).val = 1 := by
      rw [hv2, hv2]; fin_cases j <;> decide
    have hc12 : min ((v (j + 1)).2 - (v (j + 2)).2).val
        ((v (j + 2)).2 - (v (j + 1)).2).val = 1 := by
      rw [hv2, hv2]; fin_cases j <;> decide
    have hc02 : min ((v j).2 - (v (j + 2)).2).val ((v (j + 2)).2 - (v j).2).val = 2 := by
      rw [hv2, hv2]; fin_cases j <;> decide
    constructor <;> rintro ⟨h1, h2⟩ <;>
      · apply not_gp_of_dist_eq hr0 (by decide) hT_gp (hvT j) (hvT (j + 1)) (hvT (j + 2))
          hne01 hne12
        rw [dist_pathGraph_boxProd_cycleGraph hr0 (by decide),
          dist_pathGraph_boxProd_cycleGraph hr0 (by decide),
          dist_pathGraph_boxProd_cycleGraph hr0 (by decide), hc01, hc12, hc02]
        omega
  have m0 := hnot_mono 0
  have m1 := hnot_mono 1
  have m2 := hnot_mono 2
  have m3 := hnot_mono 3
  have m4 := hnot_mono 4
  simp only [Fin.reduceAdd] at m0 m1 m2 m3 m4
  let a0 := (v 0).1.val
  let a1 := (v 1).1.val
  let a2 := (v 2).1.val
  let a3 := (v 3).1.val
  let a4 := (v 4).1.val
  change ¬ (a0 ≤ a1 ∧ a1 ≤ a2) ∧ ¬ (a2 ≤ a1 ∧ a1 ≤ a0) at m0
  change ¬ (a1 ≤ a2 ∧ a2 ≤ a3) ∧ ¬ (a3 ≤ a2 ∧ a2 ≤ a1) at m1
  change ¬ (a2 ≤ a3 ∧ a3 ≤ a4) ∧ ¬ (a4 ≤ a3 ∧ a3 ≤ a2) at m2
  change ¬ (a3 ≤ a4 ∧ a4 ≤ a0) ∧ ¬ (a0 ≤ a4 ∧ a4 ≤ a3) at m3
  change ¬ (a4 ≤ a0 ∧ a0 ≤ a1) ∧ ¬ (a1 ≤ a0 ∧ a0 ≤ a4) at m4
  omega

end CaseOneReduction

end Papers.arxiv_1907_04535
