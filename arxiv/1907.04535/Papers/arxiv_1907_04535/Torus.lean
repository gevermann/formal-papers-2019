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

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# General Position Sets in Torus Graphs

This module formalizes Section 4 (, `main.tex:958-1115`) of
`arXiv:1907.04535`, establishing general position bounds and constructions for torus graphs
`cycleGraph r □ cycleGraph s` under standard Lean axioms.

## Main declarations

- **Preliminary lemma and remarks**: `Papers.arxiv_1907_04535.lem_grid`,
  `Papers.arxiv_1907_04535.rem_different`, `Papers.arxiv_1907_04535.rem_isometric`.
- **Upper bound (`thm:torus_up`)**: `Papers.arxiv_1907_04535.torusQuadrant1`,
  `Papers.arxiv_1907_04535.torusQuadrant2`, `Papers.arxiv_1907_04535.torusQuadrant3`,
  `Papers.arxiv_1907_04535.torusQuadrant4`,
  `Papers.arxiv_1907_04535.repaired_quadrant_claim`, `Papers.arxiv_1907_04535.thm_torus_up`.
- **Seven-vertex witness & Erratum 3**: `Papers.arxiv_1907_04535.sevenVertexSet`,
  `Papers.arxiv_1907_04535.seven_vertex_isGeneralPositionSet`,
  `Papers.arxiv_1907_04535.seven_vertex_ncard`,
  `Papers.arxiv_1907_04535.seven_vertex_generalPositionNumber`,
  `Papers.arxiv_1907_04535.paperQuadrant1`, `Papers.arxiv_1907_04535.paperQuadrant2`,
  `Papers.arxiv_1907_04535.paperQuadrant3`, `Papers.arxiv_1907_04535.paperQuadrant4`,
  `Papers.arxiv_1907_04535.erratum3_seven_vertex_union_13_ncard`,
  `Papers.arxiv_1907_04535.erratum3_seven_vertex_union_24_ncard`,
  `Papers.arxiv_1907_04535.erratum3_paper_claim_refuted`.
- **Main theorem and open problem (`thm:torus`)**: `Papers.arxiv_1907_04535.torusSixSet`,
  `Papers.arxiv_1907_04535.torusSixSet_ncard`,
  `Papers.arxiv_1907_04535.torusSixSet_isGeneralPositionSet`,
  `Papers.arxiv_1907_04535.thm_torus`, `Papers.arxiv_1907_04535.fig_C6_times_C3_eq`,
  `Papers.arxiv_1907_04535.cycleGraph_three_boxProd_generalPositionNumber_le_six`,
  `Papers.arxiv_1907_04535.cycleGraph_three_boxProd_generalPositionNumber`,
  `Papers.arxiv_1907_04535.cycleGraph_six_boxProd_three_generalPositionNumber`,
  `Papers.arxiv_1907_04535.torusSixProblem`.

## Source correspondence

-  (`main.tex:964-970`): `lem_grid`.
-  (`main.tex:971-973`): `rem_different`.
-  (`main.tex:974-976`): `rem_isometric`.
-  (`main.tex:980-1028`): `thm_torus_up`.
-  (`main.tex:1030-1053`): `sevenVertexSet`,
  `seven_vertex_isGeneralPositionSet`, `seven_vertex_generalPositionNumber`.
-  (`main.tex:1057-1108`, ): `torusSixSet`,
  `thm_torus`, `fig_C6_times_C3_eq`.
- Problem (`main.tex:1110-1114`) & `C_3 □ C_s` claim (`main.tex:103`): `torusSixProblem`,
  `cycleGraph_three_boxProd_generalPositionNumber`.

## Formalization Notes

- Claim at `main.tex:997` (asserting `|(X_1 ∪ X_3) ∩ S| = 5 → |(X_2 ∪ X_4) ∩ S| ≤ 2`) is
  refuted by `sevenVertexSet` in `C_7 □ C_7`, where `((X_1 ∪ X_3) ∩ S_7).ncard = 5` and
  `((X_2 ∪ X_4) ∩ S_7).ncard = 3` (`erratum3_paper_claim_refuted`); moreover, `X_2..X_4` wrap
  around to `0` when `r` or `s` is even. Repaired using non-overlapping quadrants
  `torusQuadrant1..4` and the bound `≤ 1` on `(X_2' \ {w}) ∩ S` (`repaired_quadrant_claim`).
- `main.tex:1113` has a typographical repetition (`= 6` or `= 6`, meant `= 6` or `= 7`).
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Preliminary Lemma and Remarks -/

section PreliminaryLemmaAndRemarks

/-- If `S` is a general position set in `pathGraph r □ pathGraph s` containing a vertex `x` of
degree `2`, then `S.ncard ≤ 3`. -/
theorem lem_grid {r s : ℕ} {S : Set (Fin r × Fin s)}
    (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S)
    {x : Fin r × Fin s} (hx : x ∈ S)
    (hdeg : (pathGraph r □ pathGraph s).degree x = 2) : S.ncard ≤ 3 :=
  SimpleGraph.ncard_le_three_of_degree_eq_two_pathGraph_boxProd hS hx hdeg

/-- If `{(0, 0), (i, i'), (j, j')}` is a general position set of `pathGraph r □ pathGraph s`
with three distinct vertices, then `i ≠ j` and `i' ≠ j'`. -/
theorem rem_different {r s : ℕ} [NeZero r] [NeZero s] {i j : Fin r} {i' j' : Fin s}
    (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet
      ({((0 : Fin r), (0 : Fin s)), (i, i'), (j, j')} : Set (Fin r × Fin s)))
    (hi0 : (i, i') ≠ ((0 : Fin r), (0 : Fin s)))
    (hj0 : (j, j') ≠ ((0 : Fin r), (0 : Fin s)))
    (hij : (i, i') ≠ (j, j')) :
    i ≠ j ∧ i' ≠ j' :=
  SimpleGraph.ne_of_mem_isGeneralPositionSet_pathGraph_boxProd_zero hS (by simp) (by simp)
    (by simp) hi0 hj0 hij

/-- The path `pathGraph m` embeds isometrically into `cycleGraph s` (`0 < s`) whenever
`m ≤ s / 2 + 1`. -/
theorem rem_isometric {m s : ℕ} (hs : 0 < s) (hm : m ≤ s / 2 + 1) (off : Fin s) (u v : Fin m) :
    (pathGraph m).edist u v =
      (cycleGraph s).edist (off + Fin.castLE (hm.trans (by omega)) u)
        (off + Fin.castLE (hm.trans (by omega)) v) :=
  SimpleGraph.edist_pathGraph_cycleGraph_add hs hm off u v

end PreliminaryLemmaAndRemarks

/-! ### 2. Cycle Geodesics and Non-Overlapping Quadrants -/

section CycleAndQuadrantHelpers

private lemma ne_fst {α β : Type*} {u v : α × β} (h : u.1 ≠ v.1) : u ≠ v :=
  fun heq ↦ h (congrArg Prod.fst heq)

private lemma ne_snd {α β : Type*} {u v : α × β} (h : u.2 ≠ v.2) : u ≠ v :=
  fun heq ↦ h (congrArg Prod.snd heq)

private def cycDist (n : ℕ) (u v : Fin n) : ℕ :=
  min (u - v).val (v - u).val

private lemma cycDist_comm (n : ℕ) (u v : Fin n) : cycDist n u v = cycDist n v u :=
  Nat.min_comm _ _

private lemma cycDist_self {n : ℕ} (u : Fin n) : cycDist n u u = 0 := by
  have : NeZero n := u.neZero; simp [cycDist]

private lemma cycDist_pos_of_ne {n : ℕ} {u v : Fin n} (h : u ≠ v) : 0 < cycDist n u v := by
  have : NeZero n := u.neZero
  have h1 : (u - v).val ≠ 0 := fun hz ↦ h (sub_eq_zero.mp (Fin.ext hz))
  have h2 : (v - u).val ≠ 0 := fun hz ↦ h (sub_eq_zero.mp (Fin.ext hz)).symm
  simp only [cycDist]; omega

private lemma cycDist_le_half {n : ℕ} (u v : Fin n) : cycDist n u v ≤ n / 2 := by
  rcases eq_or_ne u v with rfl | hne
  · simp [cycDist_self]
  · simp only [cycDist]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hlt; omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt; omega

private lemma cycDist_triangle {n : ℕ} (hn : 0 < n) (a b c : Fin n) :
    cycDist n a c ≤ cycDist n a b + cycDist n b c := by
  have : NeZero n := ⟨hn.ne'⟩
  let z : Fin n := 0
  have hd := (connected_cycleGraph_boxProd hn hn).dist_triangle (u := (a, z)) (v := (b, z))
    (w := (c, z))
  rw [dist_cycleGraph_boxProd hn hn, dist_cycleGraph_boxProd hn hn,
    dist_cycleGraph_boxProd hn hn] at hd
  change cycDist n a c + min (z - z).val (z - z).val ≤
      (cycDist n a b + min (z - z).val (z - z).val) +
      (cycDist n b c + min (z - z).val (z - z).val) at hd
  simp only [sub_self, Fin.val_zero, min_self, add_zero] at hd
  exact hd

private lemma cycDist_eq_of_le {n : ℕ} {u v : Fin n} (huv : u.val ≤ v.val)
    (hle : 2 * (v.val - u.val) ≤ n) : cycDist n u v = v.val - u.val := by
  have : NeZero n := u.neZero
  have h1 : (v - u).val = v.val - u.val := Fin.coe_sub_iff_le.mpr huv
  have h2 : v.val - u.val ≤ (u - v).val := by
    rcases eq_or_ne u v with rfl | hne
    · simp
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne (show u ≤ v from huv) hne)]; omega
  rw [cycDist, min_eq_right (h1 ▸ h2), h1]

private lemma cycDist_eq_wrap_of_le {n : ℕ} {u v : Fin n} (huv : u.val ≤ v.val)
    (hge : n ≤ 2 * (v.val - u.val)) : cycDist n u v = n - (v.val - u.val) := by
  have : NeZero n := u.neZero
  rcases eq_or_ne u v with rfl | hne
  · simp [cycDist]; omega
  · have h1 : (v - u).val = v.val - u.val := Fin.coe_sub_iff_le.mpr huv
    have h2 : (u - v).val = n + u.val - v.val :=
      Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne (show u ≤ v from huv) hne)
    rw [cycDist, h1, h2]; omega

private lemma cycDist_between_le {n : ℕ} {u x v : Fin n} (hux : u.val ≤ x.val)
    (hxv : x.val ≤ v.val) (hle : 2 * (v.val - u.val) ≤ n) :
    cycDist n u v = cycDist n u x + cycDist n x v := by
  rw [cycDist_eq_of_le (hux.trans hxv) hle, cycDist_eq_of_le hux (by omega),
    cycDist_eq_of_le hxv (by omega)]; omega

private lemma cycDist_between_ge {n : ℕ} {u x v : Fin n} (hvx : v.val ≤ x.val)
    (hxu : x.val ≤ u.val) (hle : 2 * (u.val - v.val) ≤ n) :
    cycDist n u v = cycDist n u x + cycDist n x v := by
  rw [cycDist_comm, cycDist_comm n u x, cycDist_comm n x v, add_comm]
  exact cycDist_between_le hvx hxu hle

private lemma cycDist_between_wrap_left {n : ℕ} {u x v : Fin n} (huv : u.val ≤ v.val)
    (hge : n ≤ 2 * (v.val - u.val)) (hxu : x.val ≤ u.val) :
    cycDist n u v = cycDist n u x + cycDist n x v := by
  have hv_lt := v.isLt
  rw [cycDist_eq_wrap_of_le huv hge, cycDist_comm n u x,
    cycDist_eq_of_le hxu (by omega), cycDist_eq_wrap_of_le (hxu.trans huv) (by omega)]; omega

private lemma cycDist_between_wrap_left' {n : ℕ} {u x v : Fin n} (hvu : v.val ≤ u.val)
    (hge : n ≤ 2 * (u.val - v.val)) (hxv : x.val ≤ v.val) :
    cycDist n u v = cycDist n u x + cycDist n x v := by
  rw [cycDist_comm, cycDist_comm n u x, cycDist_comm n x v, add_comm]
  exact cycDist_between_wrap_left hvu hge hxv

private lemma cycDist_between_wrap_right {n : ℕ} {u x v : Fin n} (huv : u.val ≤ v.val)
    (hge : n ≤ 2 * (v.val - u.val)) (hvx : v.val ≤ x.val) :
    cycDist n u v = cycDist n u x + cycDist n x v := by
  have hx_lt := x.isLt
  rw [cycDist_eq_wrap_of_le huv hge, cycDist_eq_wrap_of_le (huv.trans hvx) (by omega),
    cycDist_comm n x v, cycDist_eq_of_le hvx (by omega)]; omega

private lemma cycDist_between_wrap_right' {n : ℕ} {u x v : Fin n} (hvu : v.val ≤ u.val)
    (hge : n ≤ 2 * (u.val - v.val)) (hux : u.val ≤ x.val) :
    cycDist n u v = cycDist n u x + cycDist n x v := by
  rw [cycDist_comm, cycDist_comm n u x, cycDist_comm n x v, add_comm]
  exact cycDist_between_wrap_right hvu hge hux

private lemma torus_not_gp_of_cycDist {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    {u x v : Fin r × Fin s} (hu : u ∈ S) (hx : x ∈ S) (hv : v ∈ S)
    (hxu : x ≠ u) (hxv : x ≠ v)
    (h1 : cycDist r u.1 v.1 = cycDist r u.1 x.1 + cycDist r x.1 v.1)
    (h2 : cycDist s u.2 v.2 = cycDist s u.2 x.2 + cycDist s x.2 v.2) : False := by
  have hgp :=
    (connected_cycleGraph_boxProd hr hs).preconnected.isGeneralPositionSet_iff_dist_ne.mp
      hS hu hv hx hxu hxv
  rw [dist_cycleGraph_boxProd hr hs u v, dist_cycleGraph_boxProd hr hs u x,
    dist_cycleGraph_boxProd hr hs x v] at hgp
  change cycDist r u.1 v.1 + cycDist s u.2 v.2 ≠
      (cycDist r u.1 x.1 + cycDist s u.2 x.2) + (cycDist r x.1 v.1 + cycDist s x.2 v.2) at hgp
  omega

/-- Non-overlapping bottom-left quadrant `X_1' = {0..⌊r/2⌋} × {0..⌊s/2⌋}` of `C_r □ C_s`. -/
@[expose] def torusQuadrant1 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | p.1.val ≤ r / 2 ∧ p.2.val ≤ s / 2}

lemma torusQuadrant1_def (r s : ℕ) :
    torusQuadrant1 r s = {p : Fin r × Fin s | p.1.val ≤ r / 2 ∧ p.2.val ≤ s / 2} := rfl

@[simp, grind =] theorem mem_torusQuadrant1_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ torusQuadrant1 r s ↔ p.1.val ≤ r / 2 ∧ p.2.val ≤ s / 2 := Iff.rfl

/-- Non-overlapping bottom-right quadrant `X_2' = {⌊r/2⌋..r-1} × {0..⌊s/2⌋}` of `C_r □ C_s`. -/
@[expose] def torusQuadrant2 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | r / 2 ≤ p.1.val ∧ p.2.val ≤ s / 2}

lemma torusQuadrant2_def (r s : ℕ) :
    torusQuadrant2 r s = {p : Fin r × Fin s | r / 2 ≤ p.1.val ∧ p.2.val ≤ s / 2} := rfl

@[simp, grind =] theorem mem_torusQuadrant2_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ torusQuadrant2 r s ↔ r / 2 ≤ p.1.val ∧ p.2.val ≤ s / 2 := Iff.rfl

/-- Non-overlapping top-right quadrant `X_3' = {⌊r/2⌋..r-1} × {⌊s/2⌋..s-1}` of `C_r □ C_s`. -/
@[expose] def torusQuadrant3 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | r / 2 ≤ p.1.val ∧ s / 2 ≤ p.2.val}

lemma torusQuadrant3_def (r s : ℕ) :
    torusQuadrant3 r s = {p : Fin r × Fin s | r / 2 ≤ p.1.val ∧ s / 2 ≤ p.2.val} := rfl

@[simp, grind =] theorem mem_torusQuadrant3_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ torusQuadrant3 r s ↔ r / 2 ≤ p.1.val ∧ s / 2 ≤ p.2.val := Iff.rfl

/-- Non-overlapping top-left quadrant `X_4' = {0..⌊r/2⌋} × {⌊s/2⌋..s-1}` of `C_r □ C_s`. -/
@[expose] def torusQuadrant4 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | p.1.val ≤ r / 2 ∧ s / 2 ≤ p.2.val}

lemma torusQuadrant4_def (r s : ℕ) :
    torusQuadrant4 r s = {p : Fin r × Fin s | p.1.val ≤ r / 2 ∧ s / 2 ≤ p.2.val} := rfl

@[simp, grind =] theorem mem_torusQuadrant4_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ torusQuadrant4 r s ↔ p.1.val ≤ r / 2 ∧ s / 2 ≤ p.2.val := Iff.rfl

private def fwdEmbed (n : ℕ) (hn : 0 < n) (i : Fin (n - n / 2)) : Fin n :=
  ⟨n / 2, by omega⟩ + Fin.castLE (by omega) i

private lemma fwdEmbed_val (n : ℕ) (hn : 0 < n) (i : Fin (n - n / 2)) :
    (fwdEmbed n hn i).val = n / 2 + i.val := by
  have hi := i.isLt; have : NeZero n := ⟨hn.ne'⟩
  simp [fwdEmbed, Fin.val_add, Nat.mod_eq_of_lt (by omega : n / 2 + i.val < n)]

private lemma fwdEmbed_zero (n : ℕ) (hn : 0 < n) [NeZero (n - n / 2)] :
    fwdEmbed n hn 0 = ⟨n / 2, by omega⟩ := by ext; simp [fwdEmbed_val]

private lemma fwdEmbed_inj (n : ℕ) (hn : 0 < n) : Function.Injective (fwdEmbed n hn) := by
  intro i j hij; have h := congrArg Fin.val hij
  rw [fwdEmbed_val, fwdEmbed_val] at h; exact Fin.ext (by omega)

private lemma range_fwdEmbed (n : ℕ) (hn : 0 < n) :
    Set.range (fwdEmbed n hn) = {x : Fin n | n / 2 ≤ x.val} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; simp [fwdEmbed_val]
  · intro hx; have := x.isLt
    exact ⟨⟨x.val - n / 2, by omega⟩, Fin.ext (by rw [fwdEmbed_val]; exact Nat.add_sub_of_le hx)⟩

private lemma edist_fwdEmbed (n : ℕ) (hn : 0 < n) (u v : Fin (n - n / 2)) :
    (pathGraph (n - n / 2)).edist u v =
      (cycleGraph n).edist (fwdEmbed n hn u) (fwdEmbed n hn v) :=
  rem_isometric hn (by omega) ⟨n / 2, by omega⟩ u v

private def revEmbed (n : ℕ) (hn : 0 < n) (i : Fin (n / 2 + 1)) : Fin n :=
  ⟨0, hn⟩ + Fin.castLE (by omega) (TauCeti.pathGraphRevIso (n / 2 + 1) i)

private lemma revEmbed_val (n : ℕ) (hn : 0 < n) (i : Fin (n / 2 + 1)) :
    (revEmbed n hn i).val = n / 2 - i.val := by
  have : NeZero n := ⟨hn.ne'⟩; simp [revEmbed, TauCeti.pathGraphRevIso_apply, Fin.val_rev]

private lemma revEmbed_zero (n : ℕ) (hn : 0 < n) :
    revEmbed n hn 0 = ⟨n / 2, by omega⟩ := by ext; simp [revEmbed_val]

private lemma revEmbed_inj (n : ℕ) (hn : 0 < n) : Function.Injective (revEmbed n hn) := by
  intro i j hij; have := i.isLt; have := j.isLt
  have h := congrArg Fin.val hij; rw [revEmbed_val, revEmbed_val] at h; exact Fin.ext (by omega)

private lemma range_revEmbed (n : ℕ) (hn : 0 < n) :
    Set.range (revEmbed n hn) = {x : Fin n | x.val ≤ n / 2} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; simp [revEmbed_val]
  · intro hx
    exact ⟨⟨n / 2 - x.val, by omega⟩, Fin.ext (by rw [revEmbed_val]; exact Nat.sub_sub_self hx)⟩

private lemma edist_revEmbed (n : ℕ) (hn : 0 < n) (u v : Fin (n / 2 + 1)) :
    (pathGraph (n / 2 + 1)).edist u v =
      (cycleGraph n).edist (revEmbed n hn u) (revEmbed n hn v) := by
  calc (pathGraph (n / 2 + 1)).edist u v
      = (pathGraph (n / 2 + 1)).edist (TauCeti.pathGraphRevIso (n / 2 + 1) u)
          (TauCeti.pathGraphRevIso (n / 2 + 1) v) :=
        (TauCeti.pathGraphRevIso (n / 2 + 1)).edist_eq u v |>.symm
    _ = (cycleGraph n).edist (revEmbed n hn u) (revEmbed n hn v) :=
        rem_isometric hn (by omega) ⟨0, hn⟩ _ _

private lemma quadrant_ncard_and_ne {r s m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {f : Fin m₁ → Fin r} {g : Fin m₂ → Fin s}
    (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hfdist : ∀ u v, (pathGraph m₁).edist u v = (cycleGraph r).edist (f u) (f v))
    (hgdist : ∀ u v, (pathGraph m₂).edist u v = (cycleGraph s).edist (g u) (g v))
    {Q : Set (Fin r × Fin s)} (hQ : Q = Set.range (Prod.map f g))
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hw : (f 0, g 0) ∈ S) :
    ((Q \ {(f 0, g 0)}) ∩ S).ncard ≤ 2 ∧
      ∀ ⦃u v : Fin r × Fin s⦄, u ∈ (Q \ {(f 0, g 0)}) ∩ S → v ∈ (Q \ {(f 0, g 0)}) ∩ S →
        u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2 := by
  let φ := Prod.map f g
  have hT : (pathGraph m₁ □ pathGraph m₂).IsGeneralPositionSet (φ ⁻¹' S) :=
    isGeneralPositionSet_preimage_of_forall_edist_eq (edist_prod_map_of_edist_eq hfdist hgdist) hS
  have hT_le : (φ ⁻¹' S).ncard ≤ 3 :=
    ncard_le_three_of_zero_mem_pathGraph_boxProd hT (by simpa [φ] using hw)
  have him : φ '' (φ ⁻¹' S) = Q ∩ S := by
    rw [hQ, Set.image_preimage_eq_inter_range, Set.inter_comm]
  have hQ_le : (Q ∩ S).ncard ≤ 3 := by
    rw [← him, Set.ncard_image_of_injective _ (hfinj.prodMap hginj)]; exact hT_le
  have hdiff : (Q \ {(f 0, g 0)}) ∩ S = (Q ∩ S) \ {(f 0, g 0)} := by ext x; simp; tauto
  have hwQ : (f 0, g 0) ∈ Q ∩ S := ⟨hQ ▸ Set.mem_range_self ((0 : Fin m₁), (0 : Fin m₂)), hw⟩
  have hcard : ((Q \ {(f 0, g 0)}) ∩ S).ncard ≤ 2 := by
    rw [hdiff, Set.ncard_sdiff_singleton_of_mem hwQ]; omega
  refine ⟨hcard, fun u v hu hv huv ↦ ?_⟩
  rcases (hQ ▸ hu.1.1) with ⟨⟨u1, u2⟩, hu'eq⟩
  rcases (hQ ▸ hv.1.1) with ⟨⟨v1, v2⟩, hv'eq⟩
  have hsub : ({((0 : Fin m₁), (0 : Fin m₂)), (u1, u2), (v1, v2)} :
      Set (Fin m₁ × Fin m₂)) ⊆ φ ⁻¹' S := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simpa [φ] using hw
    · simpa [φ, hu'eq] using hu.2
    · simpa [φ, hv'eq] using hv.2
  have hne := rem_different (hT.subset hsub)
    (fun h ↦ hu.1.2 (by rw [← hu'eq, h]; rfl))
    (fun h ↦ hv.1.2 (by rw [← hv'eq, h]; rfl))
    (fun h ↦ huv (by rw [← hu'eq, ← hv'eq, h]))
  rw [← hu'eq, ← hv'eq]
  exact ⟨fun h1 ↦ hne.1 (hfinj h1), fun h2 ↦ hne.2 (hginj h2)⟩

private lemma quadrant_prop {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hw : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S) :
    (((torusQuadrant1 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 2 ∧
      ∀ ⦃u v : Fin r × Fin s⦄,
        u ∈ (torusQuadrant1 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        v ∈ (torusQuadrant1 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2) ∧
    (((torusQuadrant2 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 2 ∧
      ∀ ⦃u v : Fin r × Fin s⦄,
        u ∈ (torusQuadrant2 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        v ∈ (torusQuadrant2 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2) ∧
    (((torusQuadrant3 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 2 ∧
      ∀ ⦃u v : Fin r × Fin s⦄,
        u ∈ (torusQuadrant3 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        v ∈ (torusQuadrant3 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2) ∧
    (((torusQuadrant4 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 2 ∧
      ∀ ⦃u v : Fin r × Fin s⦄,
        u ∈ (torusQuadrant4 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        v ∈ (torusQuadrant4 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S →
        u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2) := by
  have : NeZero (r - r / 2) := ⟨by omega⟩; have : NeZero (s - s / 2) := ⟨by omega⟩
  have hQ1 : torusQuadrant1 r s = Set.range (Prod.map (revEmbed r hr) (revEmbed s hs)) := by
    ext ⟨x, y⟩; simp [torusQuadrant1, Set.range_prodMap, range_revEmbed]
  have hQ2 : torusQuadrant2 r s = Set.range (Prod.map (fwdEmbed r hr) (revEmbed s hs)) := by
    ext ⟨x, y⟩; simp [torusQuadrant2, Set.range_prodMap, range_fwdEmbed, range_revEmbed]
  have hQ3 : torusQuadrant3 r s = Set.range (Prod.map (fwdEmbed r hr) (fwdEmbed s hs)) := by
    ext ⟨x, y⟩; simp [torusQuadrant3, Set.range_prodMap, range_fwdEmbed]
  have hQ4 : torusQuadrant4 r s = Set.range (Prod.map (revEmbed r hr) (fwdEmbed s hs)) := by
    ext ⟨x, y⟩; simp [torusQuadrant4, Set.range_prodMap, range_revEmbed, range_fwdEmbed]
  have hfR := fwdEmbed_zero r hr; have hfS := fwdEmbed_zero s hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [revEmbed_zero] using quadrant_ncard_and_ne (revEmbed_inj r hr) (revEmbed_inj s hs)
      (edist_revEmbed r hr) (edist_revEmbed s hs) hQ1 hS (by simpa [revEmbed_zero] using hw)
  · simpa [hfR, revEmbed_zero] using quadrant_ncard_and_ne (fwdEmbed_inj r hr) (revEmbed_inj s hs)
      (edist_fwdEmbed r hr) (edist_revEmbed s hs) hQ2 hS (by simpa [hfR, revEmbed_zero] using hw)
  · simpa [hfR, hfS] using quadrant_ncard_and_ne (fwdEmbed_inj r hr) (fwdEmbed_inj s hs)
      (edist_fwdEmbed r hr) (edist_fwdEmbed s hs) hQ3 hS (by simpa [hfR, hfS] using hw)
  · simpa [revEmbed_zero, hfS] using quadrant_ncard_and_ne (revEmbed_inj r hr) (fwdEmbed_inj s hs)
      (edist_revEmbed r hr) (edist_fwdEmbed s hs) hQ4 hS (by simpa [revEmbed_zero, hfS] using hw)

end CycleAndQuadrantHelpers

/-! ### 3. Repaired Quadrant Claim and Upper Bound (`thm:torus_up`) -/

section TorusUpperBound

private lemma ncard_sdiff_center_eq_two {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {Q S : Set (Fin r × Fin s)} (hwQ : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ Q)
    (hwS : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S)
    (hQ : (Q ∩ S).ncard = 3) :
    ((Q \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard = 2 := by
  have hdiff : (Q \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S =
      (Q ∩ S) \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)} := by ext x; simp; tauto
  have hmem : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ Q ∩ S := ⟨hwQ, hwS⟩
  rw [hdiff, Set.ncard_sdiff_singleton_of_mem hmem, hQ]

private lemma ncard_inter_of_sdiff_two {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {Q S : Set (Fin r × Fin s)} (hwQ : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ Q)
    (hwS : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S)
    (hQ : ((Q \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard = 2) :
    (Q ∩ S).ncard = 3 := by
  have hdiff : (Q \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S =
      (Q ∩ S) \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)} := by ext x; simp; tauto
  have hmem : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ Q ∩ S := ⟨hwQ, hwS⟩
  have heq := Set.ncard_sdiff_singleton_of_mem hmem
  rw [← hdiff, hQ] at heq
  omega

private lemma quadrant2_sdiff_le_one_of_quadrant1_3 {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hw : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S)
    (h1 : ((torusQuadrant1 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard = 2)
    (h3 : ((torusQuadrant3 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard = 2) :
    ((torusQuadrant2 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 1 := by
  have hrpos : 0 < r := by omega
  have hspos : 0 < s := by omega
  let w : Fin r × Fin s := (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)
  change ((torusQuadrant2 r s \ {w}) ∩ S).ncard ≤ 1
  by_contra hgt
  have hqp := quadrant_prop hrpos hspos hS hw
  have h2eq : ((torusQuadrant2 r s \ {w}) ∩ S).ncard = 2 := le_antisymm hqp.2.1.1 (by omega)
  obtain ⟨u₁, u₂, hu12, hQ1⟩ := Set.ncard_eq_two.mp h1
  obtain ⟨u₃, u₄, hu34, hQ3⟩ := Set.ncard_eq_two.mp h3
  obtain ⟨u₅, u₆, hu56, hQ2⟩ := Set.ncard_eq_two.mp h2eq
  have hu₁_mem : u₁ ∈ (torusQuadrant1 r s \ {w}) ∩ S := by rw [hQ1]; simp
  have hu₂_mem : u₂ ∈ (torusQuadrant1 r s \ {w}) ∩ S := by rw [hQ1]; simp
  have hu₃_mem : u₃ ∈ (torusQuadrant3 r s \ {w}) ∩ S := by rw [hQ3]; simp
  have hu₄_mem : u₄ ∈ (torusQuadrant3 r s \ {w}) ∩ S := by rw [hQ3]; simp
  have hu₅_mem : u₅ ∈ (torusQuadrant2 r s \ {w}) ∩ S := by rw [hQ2]; simp
  have hu₆_mem : u₆ ∈ (torusQuadrant2 r s \ {w}) ∩ S := by rw [hQ2]; simp
  wlog hx12 : u₁.1.val < u₂.1.val generalizing u₁ u₂
  · have hne := (hqp.1.2 hu₁_mem hu₂_mem hu12).1
    exact this u₂ u₁ hu12.symm (hQ1.trans (Set.pair_comm u₁ u₂)) hu₂_mem hu₁_mem (by omega)
  wlog hx34 : u₃.1.val < u₄.1.val generalizing u₃ u₄
  · have hne := (hqp.2.2.1.2 hu₃_mem hu₄_mem hu34).1
    exact this u₄ u₃ hu34.symm (hQ3.trans (Set.pair_comm u₃ u₄)) hu₄_mem hu₃_mem (by omega)
  wlog hx56 : u₅.1.val < u₆.1.val generalizing u₅ u₆
  · have hne := (hqp.2.1.2 hu₅_mem hu₆_mem hu56).1
    exact this u₆ u₅ hu56.symm (hQ2.trans (Set.pair_comm u₅ u₆)) hu₆_mem hu₅_mem (by omega)
  have hne12 : u₁.2 ≠ u₂.2 := (hqp.1.2 hu₁_mem hu₂_mem hu12).2
  have hne34 : u₃.2 ≠ u₄.2 := (hqp.2.2.1.2 hu₃_mem hu₄_mem hu34).2
  have hne56 : u₅.2 ≠ u₆.2 := (hqp.2.1.2 hu₅_mem hu₆_mem hu56).2
  have hu1_q := hu₁_mem.1.1; have hu2_q := hu₂_mem.1.1
  have hu3_q := hu₃_mem.1.1; have hu4_q := hu₄_mem.1.1
  have hu5_q := hu₅_mem.1.1; have hu6_q := hu₆_mem.1.1
  simp only [mem_torusQuadrant1_iff] at hu1_q hu2_q
  simp only [mem_torusQuadrant3_iff] at hu3_q hu4_q
  simp only [mem_torusQuadrant2_iff] at hu5_q hu6_q
  have hu1_w : u₁ ≠ w := hu₁_mem.1.2; have hu2_w : u₂ ≠ w := hu₂_mem.1.2
  have hu3_w : u₃ ≠ w := hu₃_mem.1.2; have hu4_w : u₄ ≠ w := hu₄_mem.1.2
  have hu5_w : u₅ ≠ w := hu₅_mem.1.2
  have hy21 : u₂.2.val < u₁.2.val := by
    by_contra hle; have hlt : u₁.2.val < u₂.2.val := by omega
    exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hu₂_mem.2 hw hu12.symm hu2_w
      (cycDist_between_le hx12.le hu2_q.1 (by dsimp [w]; omega))
      (cycDist_between_le hlt.le hu2_q.2 (by dsimp [w]; omega))
  have hy43 : u₄.2.val < u₃.2.val := by
    by_contra hle; have hlt : u₃.2.val < u₄.2.val := by omega
    exact torus_not_gp_of_cycDist hrpos hspos hS hw hu₃_mem.2 hu₄_mem.2 hu3_w hu34
      (cycDist_between_le hu3_q.1 hx34.le (by dsimp [w]; have := u₄.1.isLt; omega))
      (cycDist_between_le hu3_q.2 hlt.le (by dsimp [w]; have := u₄.2.isLt; omega))
  have hy56 : u₅.2.val < u₆.2.val := by
    by_contra hle; have hlt : u₆.2.val < u₅.2.val := by omega
    exact torus_not_gp_of_cycDist hrpos hspos hS hw hu₅_mem.2 hu₆_mem.2 hu5_w hu56
      (cycDist_between_le hu5_q.1 hx56.le (by dsimp [w]; have := u₆.1.isLt; omega))
      (cycDist_between_ge hlt.le hu5_q.2 (by dsimp [w]; omega))
  have hx31 : r < 2 * (u₃.1.val - u₁.1.val) := by
    by_contra hle
    rcases le_total (2 * (u₃.2.val - u₁.2.val)) s with hys | hys
    · exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hw hu₃_mem.2 hu1_w.symm hu3_w.symm
        (cycDist_between_le (by dsimp [w]; omega) (by dsimp [w]; omega) (by omega))
        (cycDist_between_le (by dsimp [w]; omega) (by dsimp [w]; omega) hys)
    · exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hu₂_mem.2 hu₃_mem.2 hu12.symm
        (ne_snd (by omega)) (cycDist_between_le hx12.le (by omega) (by omega))
        (cycDist_between_wrap_left (by omega) hys hy21.le)
  have hy31 : s < 2 * (u₃.2.val - u₁.2.val) := by
    by_contra hle
    exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hu₄_mem.2 hu₃_mem.2
      (ne_fst (by omega)) hu34.symm (cycDist_between_wrap_right (by omega) (by omega) hx34.le)
      (cycDist_between_le (by omega) hy43.le (by omega))
  have hx42 : r < 2 * (u₄.1.val - u₂.1.val) := by
    by_contra hle
    rcases le_total (2 * (u₄.2.val - u₂.2.val)) s with hys | hys
    · exact torus_not_gp_of_cycDist hrpos hspos hS hu₂_mem.2 hw hu₄_mem.2 hu2_w.symm hu4_w.symm
        (cycDist_between_le (by dsimp [w]; omega) (by dsimp [w]; omega) (by omega))
        (cycDist_between_le (by dsimp [w]; omega) (by dsimp [w]; omega) hys)
    · exact torus_not_gp_of_cycDist hrpos hspos hS hu₂_mem.2 hu₃_mem.2 hu₄_mem.2
        (ne_snd (by omega)) hu34 (cycDist_between_le (by omega) hx34.le (by omega))
        (cycDist_between_wrap_right (by omega) hys hy43.le)
  have hy42 : s < 2 * (u₄.2.val - u₂.2.val) := by
    by_contra hle
    exact torus_not_gp_of_cycDist hrpos hspos hS hu₂_mem.2 hu₁_mem.2 hu₄_mem.2 hu12
      (ne_fst (by omega)) (cycDist_between_wrap_left (by omega) (by omega) hx12.le)
      (cycDist_between_le hy21.le (by omega) (by omega))
  have hx4_lt := u₄.1.isLt; have hy3_lt := u₃.2.isLt; have hx6_lt := u₆.1.isLt
  have hx2_lt : u₂.1.val < r / 2 := by omega
  have hx3_gt : r / 2 < u₃.1.val := by omega
  have hy1_lt : u₁.2.val < s / 2 := by omega
  have hy4_gt : s / 2 < u₄.2.val := by omega
  rcases le_or_gt s (2 * (u₃.2.val - u₆.2.val)) with hy36 | hy36
  · have hx53 : u₅.1.val < u₃.1.val := by
      by_contra hle
      exact torus_not_gp_of_cycDist hrpos hspos hS hu₃_mem.2 hu₅_mem.2 hu₆_mem.2
        (ne_snd (by omega)) hu56 (cycDist_between_le (by omega) hx56.le (by omega))
        (cycDist_between_wrap_left' (by omega) hy36 hy56.le)
    have hy45 : 2 * (u₄.2.val - u₅.2.val) < s := by
      by_contra hle
      exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₃_mem.2 hu₄_mem.2
        (ne_snd (by omega)) hu34 (cycDist_between_le hx53.le hx34.le (by omega))
        (cycDist_between_wrap_right (by omega) (by omega) hy43.le)
    rcases le_or_gt u₃.1.val u₆.1.val with hx36 | hx63
    · have hx46 : u₄.1.val < u₆.1.val := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₆_mem.2 hu₄_mem.2
          hu56.symm (ne_snd (by omega)) (cycDist_between_le hx56.le (by omega) (by omega))
          (cycDist_between_le hy56.le (by omega) hy45.le)
      rcases le_or_gt u₁.2.val u₆.2.val with hy16 | hy61
      · exact torus_not_gp_of_cycDist hrpos hspos hS hu₂_mem.2 hu₁_mem.2 hu₆_mem.2
          hu12 (ne_fst (by omega)) (cycDist_between_wrap_left (by omega) (by omega) hx12.le)
          (cycDist_between_le hy21.le hy16 (by omega))
      · exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hu₆_mem.2 hu₃_mem.2
          (ne_fst (by omega)) (ne_snd (by omega))
          (cycDist_between_wrap_right (by omega) (by omega) (by omega))
          (cycDist_between_wrap_left (by omega) (by omega) hy61.le)
    · exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₆_mem.2 hu₄_mem.2
        hu56.symm (ne_snd (by omega)) (cycDist_between_le hx56.le (by omega) (by omega))
        (cycDist_between_le hy56.le (by omega) hy45.le)
  · rcases le_or_gt u₃.1.val u₆.1.val with hx36 | hx63
    · have hx64 : u₆.1.val < u₄.1.val := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₃_mem.2 hu₄_mem.2 hu₆_mem.2
          hu34.symm (ne_snd (by omega)) (cycDist_between_le hx34.le (by omega) (by omega))
          (cycDist_between_ge (by omega) hy43.le (by omega))
      have hy45 : s < 2 * (u₄.2.val - u₅.2.val) := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₆_mem.2 hu₄_mem.2
          hu56.symm (ne_snd (by omega)) (cycDist_between_le hx56.le hx64.le (by omega))
          (cycDist_between_le hy56.le (by omega) (by omega))
      have hx35 : u₃.1.val < u₅.1.val := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₃_mem.2 hu₄_mem.2
          (ne_snd (by omega)) hu34 (cycDist_between_le (by omega) hx34.le (by omega))
          (cycDist_between_wrap_right (by omega) hy45.le hy43.le)
      have hy16 : u₁.2.val < u₆.2.val := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hu₆_mem.2 hu₅_mem.2
          (ne_fst (by omega)) hu56.symm
          (cycDist_between_wrap_right (by omega) (by omega) hx56.le)
          (cycDist_between_ge hy56.le (by omega) (by omega))
      have hx62 : 2 * (u₆.1.val - u₂.1.val) < r := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₂_mem.2 hu₁_mem.2 hu₆_mem.2
          hu12 (ne_fst (by omega)) (cycDist_between_wrap_left (by omega) (by omega) hx12.le)
          (cycDist_between_le hy21.le hy16.le (by omega))
      have hy52 : u₅.2.val < u₂.2.val := by
        by_contra hle
        exact torus_not_gp_of_cycDist hrpos hspos hS hu₂_mem.2 hu₅_mem.2 hu₆_mem.2
          (ne_fst (by omega)) hu56 (cycDist_between_le (by omega) hx56.le hx62.le)
          (cycDist_between_le (by omega) hy56.le (by omega))
      exact torus_not_gp_of_cycDist hrpos hspos hS hu₁_mem.2 hu₅_mem.2 hu₃_mem.2
        (ne_fst (by omega)) (ne_snd (by omega))
        (cycDist_between_wrap_right (by omega) (by omega) hx35.le)
        (cycDist_between_wrap_left (by omega) (by omega) (by omega))
    · rcases le_or_gt s (2 * (u₄.2.val - u₅.2.val)) with hy45 | hy45
      · exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₃_mem.2 hu₄_mem.2
          (ne_snd (by omega)) hu34 (cycDist_between_le (by omega) hx34.le (by omega))
          (cycDist_between_wrap_right (by omega) hy45 hy43.le)
      · exact torus_not_gp_of_cycDist hrpos hspos hS hu₅_mem.2 hu₆_mem.2 hu₄_mem.2
          hu56.symm (ne_snd (by omega)) (cycDist_between_le hx56.le (by omega) (by omega))
          (cycDist_between_le hy56.le (by omega) hy45.le)

private lemma boxProdComm_image_sdiff_quad {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (Q : Set (Fin r × Fin s)) (Q' : Set (Fin s × Fin r)) (S : Set (Fin r × Fin s))
    (hQQ : ∀ a b, (a, b) ∈ Q ↔ (b, a) ∈ Q') :
    boxProdComm (G := cycleGraph r) (H := cycleGraph s) ''
        ((Q \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S) =
      (Q' \ {(⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩)}) ∩
        (boxProdComm (G := cycleGraph r) (H := cycleGraph s) '' S) := by
  ext p; constructor
  · rintro ⟨q, ⟨⟨hQ, hne⟩, hS⟩, rfl⟩
    exact ⟨⟨(hQQ q.1 q.2).mp hQ,
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩, ⟨q, hS, rfl⟩⟩
  · rintro ⟨⟨hQ', hne⟩, q, hS, rfl⟩
    exact ⟨q, ⟨⟨(hQQ q.1 q.2).mpr hQ',
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩, hS⟩, rfl⟩

/-- Repaired Quadrant Claim for `thm:torus_up` (fixing `main.tex:997`): if `w = (r/2, s/2) ∈ S`
and `|X_1' ∩ S| = 3` and `|X_3' ∩ S| = 3`, then `|(X_2' \ {w}) ∩ S| ≤ 1` and
`|(X_4' \ {w}) ∩ S| ≤ 1`, hence `|(X_2' ∪ X_4') ∩ S| ≤ 3`. -/
theorem repaired_quadrant_claim {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hw : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S)
    (h1 : (torusQuadrant1 r s ∩ S).ncard = 3) (h3 : (torusQuadrant3 r s ∩ S).ncard = 3) :
    ((torusQuadrant2 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 1 ∧
      ((torusQuadrant4 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard ≤ 1 ∧
      ((torusQuadrant2 r s ∪ torusQuadrant4 r s) ∩ S).ncard ≤ 3 := by
  let w : Fin r × Fin s := (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)
  have h1' := ncard_sdiff_center_eq_two hr hs (by simp) hw h1
  have h3' := ncard_sdiff_center_eq_two hr hs (by simp) hw h3
  have hc2 := quadrant2_sdiff_le_one_of_quadrant1_3 hr hs hS hw h1' h3'
  let e := boxProdComm (G := cycleGraph r) (H := cycleGraph s)
  let S' : Set (Fin s × Fin r) := e '' S
  have hS' : (cycleGraph s □ cycleGraph r).IsGeneralPositionSet S' :=
    e.isGeneralPositionSet_image_iff.mpr hS
  have hw' : (⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩) ∈ S' := ⟨w, hw, rfl⟩
  have him1 := boxProdComm_image_sdiff_quad hr hs (torusQuadrant1 r s) (torusQuadrant1 s r) S
    fun a b ↦ by simp [and_comm]
  have him3 := boxProdComm_image_sdiff_quad hr hs (torusQuadrant3 r s) (torusQuadrant3 s r) S
    fun a b ↦ by simp [and_comm]
  have him4 := boxProdComm_image_sdiff_quad hr hs (torusQuadrant4 r s) (torusQuadrant2 s r) S
    fun a b ↦ by simp [and_comm]
  have h1s :
      ((torusQuadrant1 s r \ {(⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩)}) ∩ S').ncard = 2 := by
    rw [← him1, Set.ncard_image_of_injective _ e.injective, h1']
  have h3s :
      ((torusQuadrant3 s r \ {(⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩)}) ∩ S').ncard = 2 := by
    rw [← him3, Set.ncard_image_of_injective _ e.injective, h3']
  have hc4 : ((torusQuadrant4 r s \ {w}) ∩ S).ncard ≤ 1 := by
    rw [← Set.ncard_image_of_injective _ e.injective, him4]
    exact quadrant2_sdiff_le_one_of_quadrant1_3 hs hr hS' hw' h1s h3s
  refine ⟨hc2, hc4, ?_⟩
  have hsub : (torusQuadrant2 r s ∪ torusQuadrant4 r s) ∩ S ⊆
      ({w} : Set (Fin r × Fin s)) ∪ ((torusQuadrant2 r s \ {w}) ∩ S) ∪
        ((torusQuadrant4 r s \ {w}) ∩ S) := by
    rintro x ⟨hq2 | hq4, hxS⟩
    · by_cases hxw : x = w <;>
        [exact Or.inl (Or.inl hxw); exact Or.inl (Or.inr ⟨⟨hq2, hxw⟩, hxS⟩)]
    · by_cases hxw : x = w <;>
        [exact Or.inl (Or.inl hxw); exact Or.inr ⟨⟨hq4, hxw⟩, hxS⟩]
  have hc2' : ((torusQuadrant2 r s \ {w}) ∩ S).ncard ≤ 1 := hc2
  have hc4' : ((torusQuadrant4 r s \ {w}) ∩ S).ncard ≤ 1 := hc4
  have h1 := Set.ncard_union_le ({w} : Set (Fin r × Fin s)) ((torusQuadrant2 r s \ {w}) ∩ S)
  have h2 := Set.ncard_union_le (({w} : Set (Fin r × Fin s)) ∪ ((torusQuadrant2 r s \ {w}) ∩ S))
    ((torusQuadrant4 r s \ {w}) ∩ S)
  have h3 := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at h1; omega

private def reflectCenterR (r : ℕ) (hr : 3 ≤ r) : Fin r → Fin r :=
  fun x ↦ ⟨r / 2, by omega⟩ + ⟨r / 2, by omega⟩ - x

private lemma reflectCenterR_val {r : ℕ} [NeZero r] (hr : 3 ≤ r) (x : Fin r) :
    (reflectCenterR r hr x).val =
      if 2 * (r / 2) = r then (if x.val = 0 then 0 else r - x.val) else r - 1 - x.val := by
  have hx := x.isLt; dsimp [reflectCenterR]; let a : Fin r := ⟨r / 2, by omega⟩
  by_cases heven : 2 * (r / 2) = r
  · have h2a : a + a = 0 := Fin.ext (by
      have hsum : r / 2 + r / 2 = r := by omega
      change (r / 2 + r / 2) % r = 0; rw [hsum, Nat.mod_self])
    simp only [heven, ite_true]; change (a + a - x).val = _
    rw [h2a, zero_sub, Fin.val_neg]; by_cases hx0 : x = 0 <;> simp [hx0]
  · have h2a_val : (a + a).val = r - 1 := by
      have hsum : r / 2 + r / 2 = r - 1 := by omega
      change (r / 2 + r / 2) % r = r - 1; rw [hsum, Nat.mod_eq_of_lt (by omega)]
    simp only [heven, ite_false]; change (a + a - x).val = r - 1 - x.val
    rw [Fin.coe_sub_iff_le.mpr (by change x.val ≤ (a + a).val; rw [h2a_val]; omega), h2a_val]

private lemma ncard_le_one_add_quadrants {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (S : Set (Fin r × Fin s)) :
    let w : Fin r × Fin s := (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)
    S.ncard ≤ 1 + ((torusQuadrant1 r s \ {w}) ∩ S).ncard +
      ((torusQuadrant2 r s \ {w}) ∩ S).ncard + ((torusQuadrant3 r s \ {w}) ∩ S).ncard +
      ((torusQuadrant4 r s \ {w}) ∩ S).ncard := by
  intro w
  have hsub : S ⊆ ({w} : Set (Fin r × Fin s)) ∪ ((torusQuadrant1 r s \ {w}) ∩ S) ∪
      ((torusQuadrant2 r s \ {w}) ∩ S) ∪ ((torusQuadrant3 r s \ {w}) ∩ S) ∪
      ((torusQuadrant4 r s \ {w}) ∩ S) := by
    intro x hxS; by_cases hxw : x = w
    · exact Or.inl (Or.inl (Or.inl (Or.inl hxw)))
    · rcases le_total x.1.val (r / 2) with hx1 | hx1 <;>
        rcases le_total x.2.val (s / 2) with hx2 | hx2
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨⟨hx1, hx2⟩, hxw⟩, hxS⟩)))
      · exact Or.inr ⟨⟨⟨hx1, hx2⟩, hxw⟩, hxS⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hx1, hx2⟩, hxw⟩, hxS⟩))
      · exact Or.inl (Or.inr ⟨⟨⟨hx1, hx2⟩, hxw⟩, hxS⟩)
  have h1 := Set.ncard_union_le ({w} : Set (Fin r × Fin s)) ((torusQuadrant1 r s \ {w}) ∩ S)
  have h2 := Set.ncard_union_le (({w} : Set (Fin r × Fin s)) ∪ ((torusQuadrant1 r s \ {w}) ∩ S))
    ((torusQuadrant2 r s \ {w}) ∩ S)
  have h3 := Set.ncard_union_le (({w} : Set (Fin r × Fin s)) ∪ ((torusQuadrant1 r s \ {w}) ∩ S) ∪
    ((torusQuadrant2 r s \ {w}) ∩ S)) ((torusQuadrant3 r s \ {w}) ∩ S)
  have h4 := Set.ncard_union_le (({w} : Set (Fin r × Fin s)) ∪ ((torusQuadrant1 r s \ {w}) ∩ S) ∪
    ((torusQuadrant2 r s \ {w}) ∩ S) ∪ ((torusQuadrant3 r s \ {w}) ∩ S))
    ((torusQuadrant4 r s \ {w}) ∩ S)
  have h5 := Set.ncard_le_ncard hsub; rw [Set.ncard_singleton] at h1; omega

private lemma reflect_quad_sub {r s : ℕ} {w : Fin r × Fin s} {S : Set (Fin r × Fin s)}
    (e : cycleGraph r □ cycleGraph s ≃g cycleGraph r □ cycleGraph s) (hew : e w = w)
    {Q₁ Q₂ : Set (Fin r × Fin s)} (hmap : ∀ x ∈ (Q₁ \ {w}) ∩ S, e x ∈ Q₂) :
    e '' ((Q₁ \ {w}) ∩ S) ⊆ (Q₂ \ {w}) ∩ (e '' S) := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨⟨hmap x hx, fun h ↦ hx.1.2 (e.injective (h.trans hew.symm))⟩, ⟨x, hx.2, rfl⟩⟩

private lemma ncard_le_seven_of_q24_not_zero {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hw : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S)
    (h2 : ((torusQuadrant2 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard = 2)
    (h4 : ((torusQuadrant4 r s \ {(⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)}) ∩ S).ncard = 2)
    (hno0 : ¬ (2 * (r / 2) = r ∧ ∃ y₀ : Fin s, s / 2 ≤ y₀.val ∧ (⟨0, by omega⟩, y₀) ∈ S)) :
    S.ncard ≤ 7 := by
  have hrpos : 0 < r := by omega
  have hspos : 0 < s := by omega
  have : NeZero r := ⟨hrpos.ne'⟩
  let w : Fin r × Fin s := (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)
  let a : Fin r := ⟨r / 2, by omega⟩
  let e : cycleGraph r □ cycleGraph s ≃g cycleGraph r □ cycleGraph s :=
    boxProdCongr ((cycleGraphNegIso r).trans (cycleGraphAddIso r (a + a))) (RelIso.refl _)
  have he_apply : ∀ p : Fin r × Fin s, e p = (reflectCenterR r hr p.1, p.2) := fun p ↦ by
    simp [e, reflectCenterR, a, sub_eq_add_neg]
  have hew : e w = w := by rw [he_apply]; ext <;> [simp [reflectCenterR, w]; rfl]
  let S' := e '' S
  have hS' : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S' :=
    e.isGeneralPositionSet_image_iff.mpr hS
  have hw' : w ∈ S' := hew ▸ ⟨w, hw, rfl⟩
  have hqp' := quadrant_prop hrpos hspos hS' hw'
  have h21_sub : e '' ((torusQuadrant2 r s \ {w}) ∩ S) ⊆ (torusQuadrant1 r s \ {w}) ∩ S' :=
    reflect_quad_sub e hew fun x hx ↦ by
      rw [he_apply]; refine ⟨?_, hx.1.1.2⟩
      change (reflectCenterR r hr x.1).val ≤ r / 2; rw [reflectCenterR_val]
      have hx1 := hx.1.1.1; have := x.1.isLt; split_ifs <;> omega
  have h43_sub : e '' ((torusQuadrant4 r s \ {w}) ∩ S) ⊆ (torusQuadrant3 r s \ {w}) ∩ S' :=
    reflect_quad_sub e hew fun x hx ↦ by
      rw [he_apply]; refine ⟨?_, hx.1.1.2⟩
      change r / 2 ≤ (reflectCenterR r hr x.1).val; rw [reflectCenterR_val]
      have hx1 := hx.1.1.1; have := x.1.isLt
      have hne0 : 2 * (r / 2) = r → x.1.val ≠ 0 := fun heven h0 ↦
        hno0 ⟨heven, x.2, hx.1.1.2, by convert hx.2 using 2; exact Fin.ext h0.symm⟩
      split_ifs with heven h0
      · exact absurd h0 (hne0 heven)
      · omega
      · omega
  have hc1' : ((torusQuadrant1 r s \ {w}) ∩ S').ncard = 2 := le_antisymm hqp'.1.1 (by
    calc 2 = (e '' ((torusQuadrant2 r s \ {w}) ∩ S)).ncard := by
          rw [Set.ncard_image_of_injective _ e.injective]; exact h2.symm
      _ ≤ _ := Set.ncard_le_ncard h21_sub)
  have hc3' : ((torusQuadrant3 r s \ {w}) ∩ S').ncard = 2 := le_antisymm hqp'.2.2.1.1 (by
    calc 2 = (e '' ((torusQuadrant4 r s \ {w}) ∩ S)).ncard := by
          rw [Set.ncard_image_of_injective _ e.injective]; exact h4.symm
      _ ≤ _ := Set.ncard_le_ncard h43_sub)
  have hrep' := repaired_quadrant_claim hr hs hS' hw'
    (ncard_inter_of_sdiff_two hr hs (by simp) hw' hc1')
    (ncard_inter_of_sdiff_two hr hs (by simp) hw' hc3')
  have hc3_le1 : ((torusQuadrant3 r s \ {w}) ∩ S).ncard ≤ 1 := by
    have h34_sub := reflect_quad_sub e hew (Q₁ := torusQuadrant3 r s) (Q₂ := torusQuadrant4 r s)
      (S := S) fun x hx ↦ by
        rw [he_apply]; refine ⟨?_, hx.1.1.2⟩
        change (reflectCenterR r hr x.1).val ≤ r / 2; rw [reflectCenterR_val]
        have hx1 := hx.1.1.1; have := x.1.isLt; split_ifs <;> omega
    calc ((torusQuadrant3 r s \ {w}) ∩ S).ncard
        = (e '' ((torusQuadrant3 r s \ {w}) ∩ S)).ncard :=
          (Set.ncard_image_of_injective _ e.injective).symm
      _ ≤ _ := Set.ncard_le_ncard h34_sub
      _ ≤ 1 := hrep'.2.1
  have hc1_le1 : ((torusQuadrant1 r s \ {w}) ∩ S).ncard ≤ 1 := by
    have h0r : (⟨0, hrpos⟩ : Fin r).val = 0 := rfl
    have hwr : w.1.val = r / 2 := rfl
    have hnot0 : 2 * (r / 2) = r → ∀ y : Fin s, y.val ≤ s / 2 → (⟨0, hrpos⟩, y) ∉ S := by
      intro heven y hy hyS
      have hy' : (⟨0, hrpos⟩, y) ∈ S' := ⟨(⟨0, hrpos⟩, y), hyS, by
        rw [he_apply]; ext
        · change (reflectCenterR r hr ⟨0, hrpos⟩).val = 0
          rw [reflectCenterR_val, h0r]; split_ifs; omega
        · rfl⟩
      have hy_q1 : (⟨0, hrpos⟩, y) ∈ (torusQuadrant1 r s \ {w}) ∩ S' :=
        ⟨⟨⟨by change (⟨0, hrpos⟩ : Fin r).val ≤ r / 2; rw [h0r]; omega, hy⟩,
          ne_fst (Fin.ne_of_val_ne (by rw [h0r, hwr]; omega))⟩, hy'⟩
      have hnotmem : (⟨0, hrpos⟩, y) ∉ e '' ((torusQuadrant2 r s \ {w}) ∩ S) := by
        rintro ⟨x, ⟨⟨hx2, _⟩, _⟩, heq⟩
        have h0 : (reflectCenterR r hr x.1).val = 0 := by
          have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) heq
          rw [he_apply] at this; exact this.trans h0r
        rw [reflectCenterR_val] at h0
        have hx1 := hx2.1; have := x.1.isLt; split_ifs at h0 <;> omega
      have hss : insert (⟨0, hrpos⟩, y) (e '' ((torusQuadrant2 r s \ {w}) ∩ S)) ⊆
          (torusQuadrant1 r s \ {w}) ∩ S' := Set.insert_subset hy_q1 h21_sub
      have hinc : (insert (⟨0, hrpos⟩, y) (e '' ((torusQuadrant2 r s \ {w}) ∩ S))).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem hnotmem, Set.ncard_image_of_injective _ e.injective, h2]
      have hle := Set.ncard_le_ncard hss; omega
    have h12_sub := reflect_quad_sub e hew (Q₁ := torusQuadrant1 r s) (Q₂ := torusQuadrant2 r s)
      (S := S) fun x hx ↦ by
        rw [he_apply]; refine ⟨?_, hx.1.1.2⟩
        change r / 2 ≤ (reflectCenterR r hr x.1).val; rw [reflectCenterR_val]
        have hx1 := hx.1.1.1
        have hne0 : 2 * (r / 2) = r → x.1.val ≠ 0 := fun heven h0 ↦
          hnot0 heven x.2 hx.1.1.2 (by convert hx.2 using 2; exact Fin.ext h0.symm)
        split_ifs with heven h0
        · exact absurd h0 (hne0 heven)
        · omega
        · omega
    calc ((torusQuadrant1 r s \ {w}) ∩ S).ncard
        = (e '' ((torusQuadrant1 r s \ {w}) ∩ S)).ncard :=
          (Set.ncard_image_of_injective _ e.injective).symm
      _ ≤ _ := Set.ncard_le_ncard h12_sub
      _ ≤ 1 := hrep'.1
  have hS_le := ncard_le_one_add_quadrants hr hs S
  change S.ncard ≤ 1 + ((torusQuadrant1 r s \ {w}) ∩ S).ncard +
    ((torusQuadrant2 r s \ {w}) ∩ S).ncard + ((torusQuadrant3 r s \ {w}) ∩ S).ncard +
    ((torusQuadrant4 r s \ {w}) ∩ S).ncard at hS_le
  rw [h2, h4] at hS_le; omega

private lemma ncard_le_seven_of_center_mem {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    {S : Set (Fin r × Fin s)} (hS : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S)
    (hw : (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S) : S.ncard ≤ 7 := by
  have hrpos : 0 < r := by omega
  have hspos : 0 < s := by omega
  let w : Fin r × Fin s := (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)
  let c₁ := ((torusQuadrant1 r s \ {w}) ∩ S).ncard
  let c₂ := ((torusQuadrant2 r s \ {w}) ∩ S).ncard
  let c₃ := ((torusQuadrant3 r s \ {w}) ∩ S).ncard
  let c₄ := ((torusQuadrant4 r s \ {w}) ∩ S).ncard
  have hqp := quadrant_prop hrpos hspos hS hw
  have hc1_le : c₁ ≤ 2 := hqp.1.1; have hc2_le : c₂ ≤ 2 := hqp.2.1.1
  have hc3_le : c₃ ≤ 2 := hqp.2.2.1.1; have hc4_le : c₄ ≤ 2 := hqp.2.2.2.1
  have hS_le : S.ncard ≤ 1 + c₁ + c₂ + c₃ + c₄ := ncard_le_one_add_quadrants hr hs S
  by_cases h13 : c₁ = 2 ∧ c₃ = 2
  · have hrep := repaired_quadrant_claim hr hs hS hw
      (ncard_inter_of_sdiff_two hr hs (by simp) hw h13.1)
      (ncard_inter_of_sdiff_two hr hs (by simp) hw h13.2)
    have hc21 : c₂ ≤ 1 := hrep.1; have hc41 : c₄ ≤ 1 := hrep.2.1; omega
  · by_cases h24 : c₂ = 2 ∧ c₄ = 2
    · by_cases hno0R : ¬ (2 * (r / 2) = r ∧ ∃ y₀ : Fin s, s / 2 ≤ y₀.val ∧ (⟨0, hrpos⟩, y₀) ∈ S)
      · exact ncard_le_seven_of_q24_not_zero hr hs hS hw h24.1 h24.2 hno0R
      · by_cases hno0S :
            ¬ (2 * (s / 2) = s ∧ ∃ x₀ : Fin r, r / 2 ≤ x₀.val ∧ (x₀, ⟨0, hspos⟩) ∈ S)
        · let e := boxProdComm (G := cycleGraph r) (H := cycleGraph s); let S' := e '' S
          have hS' : (cycleGraph s □ cycleGraph r).IsGeneralPositionSet S' :=
            e.isGeneralPositionSet_image_iff.mpr hS
          have hw' : (⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩) ∈ S' := ⟨w, hw, rfl⟩
          have him2 :=
            boxProdComm_image_sdiff_quad hr hs (torusQuadrant2 r s) (torusQuadrant4 s r) S
              fun a b ↦ by simp [and_comm]
          have him4 :=
            boxProdComm_image_sdiff_quad hr hs (torusQuadrant4 r s) (torusQuadrant2 s r) S
              fun a b ↦ by simp [and_comm]
          have h2' :
              ((torusQuadrant2 s r \ {(⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩)}) ∩ S').ncard =
              2 := by rw [← him4, Set.ncard_image_of_injective _ e.injective]; exact h24.2
          have h4' :
              ((torusQuadrant4 s r \ {(⟨s / 2, by omega⟩, ⟨r / 2, by omega⟩)}) ∩ S').ncard =
              2 := by rw [← him2, Set.ncard_image_of_injective _ e.injective]; exact h24.1
          have hno0S' : ¬ (2 * (s / 2) = s ∧
              ∃ x₀ : Fin r, r / 2 ≤ x₀.val ∧ (⟨0, hspos⟩, x₀) ∈ S') := by
            rintro ⟨hevenS, x₀, hx₀, p, hpS, heq⟩
            rcases Prod.ext_iff.mp heq with ⟨hp2, hp1⟩
            have hp_eq : p = (x₀, ⟨0, hspos⟩) := Prod.ext hp1 hp2
            exact hno0S ⟨hevenS, x₀, hx₀, hp_eq ▸ hpS⟩
          rw [← Set.ncard_image_of_injective S e.injective]
          exact ncard_le_seven_of_q24_not_zero hs hr hS' hw' h2' h4' hno0S'
        · push Not at hno0R hno0S
          rcases hno0R with ⟨hevenR, y₀, hy₀, hp₀S⟩; rcases hno0S with ⟨hevenS, x₀, hx₀, hq₀S⟩
          have hc3_zero : c₃ = 0 := by
            have hempty : (torusQuadrant3 r s \ {w}) ∩ S = ∅ := by
              rw [Set.eq_empty_iff_forall_notMem]
              rintro v ⟨⟨hv3, hvw⟩, hvS⟩
              rcases hv3 with ⟨hv3_1, hv3_2⟩
              let p₀ : Fin r × Fin s := (⟨0, hrpos⟩, y₀)
              let q₀ : Fin r × Fin s := (x₀, ⟨0, hspos⟩)
              have hp0_1 : p₀.1.val = 0 := rfl; have hp0_2 : p₀.2.val = y₀.val := rfl
              have hq0_1 : q₀.1.val = x₀.val := rfl; have hq0_2 : q₀.2.val = 0 := rfl
              have hw1 : w.1.val = r / 2 := rfl; have hw2 : w.2.val = s / 2 := rfl
              have hvp₀ : v ≠ p₀ := ne_fst (Fin.ne_of_val_ne (by rw [hp0_1]; omega))
              have hvq₀ : v ≠ q₀ := ne_snd (Fin.ne_of_val_ne (by rw [hq0_2]; omega))
              have hy0_lt := y₀.isLt; have hx0_lt := x₀.isLt
              have hy0v : y₀.val < v.2.val := by
                by_contra hle
                exact torus_not_gp_of_cycDist hrpos hspos hS hw hvS hp₀S hvw hvp₀
                  (cycDist_between_wrap_right' (by rw [hp0_1, hw1]; omega)
                    (by rw [hp0_1, hw1]; omega) (by rw [hw1]; exact hv3_1))
                  (cycDist_between_le (by rw [hw2]; exact hv3_2) (by rw [hp0_2]; omega)
                    (by rw [hw2, hp0_2]; omega))
              have hx0v : x₀.val < v.1.val := by
                by_contra hle
                exact torus_not_gp_of_cycDist hrpos hspos hS hw hvS hq₀S hvw hvq₀
                  (cycDist_between_le (by rw [hw1]; exact hv3_1) (by rw [hq0_1]; omega)
                    (by rw [hw1, hq0_1]; omega))
                  (cycDist_between_wrap_right' (by rw [hq0_2, hw2]; omega)
                    (by rw [hq0_2, hw2]; omega) (by rw [hw2]; exact hv3_2))
              exact torus_not_gp_of_cycDist hrpos hspos hS hq₀S hvS hp₀S hvq₀ hvp₀
                (cycDist_between_wrap_right' (by rw [hp0_1, hq0_1]; omega)
                  (by rw [hp0_1, hq0_1]; omega) (by rw [hq0_1]; exact hx0v.le))
                (cycDist_between_wrap_right (by rw [hq0_2, hp0_2]; omega)
                  (by rw [hq0_2, hp0_2]; omega) (by rw [hp0_2]; exact hy0v.le))
            change ((torusQuadrant3 r s \ {w}) ∩ S).ncard = 0; rw [hempty, Set.ncard_empty]
          omega
    · omega

/-- Upper bound on the general position number of torus graphs: for `r ≥ 3` and `s ≥ 3`,
`(cycleGraph r □ cycleGraph s).generalPositionNumber ≤ 7`. -/
theorem thm_torus_up {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (cycleGraph r □ cycleGraph s).generalPositionNumber ≤ 7 := by
  obtain ⟨S, hS, hcard⟩ := (cycleGraph r □ cycleGraph s).exists_isGeneralPositionSet_ncard_eq
  rw [← hcard]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have : NeZero r := ⟨by omega⟩; have : NeZero s := ⟨by omega⟩
    let w : Fin r × Fin s := (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩)
    let e := boxProdCongr (cycleGraphAddIso r (w.1 - x₀.1)) (cycleGraphAddIso s (w.2 - x₀.2))
    have hS' : (cycleGraph r □ cycleGraph s).IsGeneralPositionSet (e '' S) :=
      e.isGeneralPositionSet_image_iff.mpr hS
    have hw' : w ∈ e '' S := ⟨x₀, hx₀, by ext <;> simp [e, sub_add_cancel]⟩
    rw [← Set.ncard_image_of_injective S e.injective]
    exact ncard_le_seven_of_center_mem hr hs hS' hw'

end TorusUpperBound

/-! ### 4. Seven-Vertex Witness in `C_7 □ C_7` and Erratum 3 Disproof -/

section SevenVertexAndErratum3

private def sevenPt (i : Fin 7) : Fin 7 × Fin 7 := (i, 3 * i + 1)

private lemma sevenPt_inj : Function.Injective sevenPt := fun _ _ h ↦ congrArg Prod.fst h

/-- The 7-element general position set `S_7 = {(0,1), (1,4), (2,0), (3,3), (4,6), (5,2), (6,5)}`
of `cycleGraph 7 □ cycleGraph 7` (, `main.tex:1042-1048`). -/
@[expose] def sevenVertexSet : Set (Fin 7 × Fin 7) :=
  {(0, 1), (1, 4), (2, 0), (3, 3), (4, 6), (5, 2), (6, 5)}

lemma sevenVertexSet_def :
    sevenVertexSet = {(0, 1), (1, 4), (2, 0), (3, 3), (4, 6), (5, 2), (6, 5)} := rfl

@[simp, grind =] theorem mem_sevenVertexSet_iff {p : Fin 7 × Fin 7} :
    p ∈ sevenVertexSet ↔
      p = (0, 1) ∨ p = (1, 4) ∨ p = (2, 0) ∨ p = (3, 3) ∨
        p = (4, 6) ∨ p = (5, 2) ∨ p = (6, 5) := by
  simp [sevenVertexSet]

private lemma sevenVertexSet_eq_range : sevenVertexSet = Set.range sevenPt := by
  ext p; rw [mem_sevenVertexSet_iff]; constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [sevenPt]

/-- `sevenVertexSet` has cardinality `7`. -/
theorem seven_vertex_ncard : sevenVertexSet.ncard = 7 := by
  rw [sevenVertexSet_eq_range, Set.ncard_range_of_injective sevenPt_inj]; simp

/-- Every pair of distinct vertices in `sevenVertexSet` has distance between `3` and `5`, hence
`sevenVertexSet` is a general position set in `cycleGraph 7 □ cycleGraph 7`. -/
theorem seven_vertex_isGeneralPositionSet :
    (cycleGraph 7 □ cycleGraph 7).IsGeneralPositionSet sevenVertexSet := by
  have hgp :=
    (connected_cycleGraph_boxProd (r := 7) (s := 7) (by decide) (by decide)).preconnected
  rw [hgp.isGeneralPositionSet_iff_forall_ne_dist_lt]
  intro u v x hu hv hx huv hux hvx
  rw [sevenVertexSet_eq_range] at hu hv hx
  rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩; rcases hx with ⟨k, rfl⟩
  have hij : i ≠ j := fun h ↦ huv (by rw [h])
  have hik : i ≠ k := fun h ↦ hux (by rw [h])
  have hjk : j ≠ k := fun h ↦ hvx (by rw [h])
  rw [dist_cycleGraph_boxProd (by decide) (by decide),
    dist_cycleGraph_boxProd (by decide) (by decide),
    dist_cycleGraph_boxProd (by decide) (by decide)]
  have hbound : ∀ a b : Fin 7, a ≠ b →
      3 ≤ min ((sevenPt a).1 - (sevenPt b).1).val ((sevenPt b).1 - (sevenPt a).1).val +
        min ((sevenPt a).2 - (sevenPt b).2).val ((sevenPt b).2 - (sevenPt a).2).val ∧
      min ((sevenPt a).1 - (sevenPt b).1).val ((sevenPt b).1 - (sevenPt a).1).val +
        min ((sevenPt a).2 - (sevenPt b).2).val ((sevenPt b).2 - (sevenPt a).2).val ≤ 5 := by
    decide
  have h1 := (hbound i j hij).2; have h2 := (hbound i k hik).1; have h3 := (hbound k j hjk.symm).1
  omega

/-- Exact general position number `(cycleGraph 7 □ cycleGraph 7).generalPositionNumber = 7`. -/
theorem seven_vertex_generalPositionNumber :
    (cycleGraph 7 □ cycleGraph 7).generalPositionNumber = 7 := by
  refine le_antisymm (thm_torus_up (by decide) (by decide)) ?_
  calc 7 = sevenVertexSet.ncard := seven_vertex_ncard.symm
    _ ≤ (cycleGraph 7 □ cycleGraph 7).generalPositionNumber :=
      seven_vertex_isGeneralPositionSet.ncard_le_generalPositionNumber

/-- Paper's quadrant `X_1` from `main.tex:988`. -/
@[expose] def paperQuadrant1 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | (∃ i ≤ r / 2, p.1.val = i % r) ∧ (∃ j ≤ s / 2, p.2.val = j % s)}

/-- Paper's quadrant `X_2` from `main.tex:989` (modulo `r`, wrapping to `0` when `r` is even). -/
@[expose] def paperQuadrant2 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | (∃ i ≤ r / 2, p.1.val = (r / 2 + i) % r) ∧ (∃ j ≤ s / 2, p.2.val = j % s)}

/-- Paper's quadrant `X_3` from `main.tex:990` (modulo `r, s`). -/
@[expose] def paperQuadrant3 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | (∃ i ≤ r / 2, p.1.val = (r / 2 + i) % r) ∧ (∃ j ≤ s / 2, p.2.val = (s / 2 + j) % s)}

/-- Paper's quadrant `X_4` from `main.tex:991` (modulo `s`). -/
@[expose] def paperQuadrant4 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | (∃ i ≤ r / 2, p.1.val = i % r) ∧ (∃ j ≤ s / 2, p.2.val = (s / 2 + j) % s)}

lemma paperQuadrant1_def (r s : ℕ) : paperQuadrant1 r s =
    {p : Fin r × Fin s | (∃ i ≤ r / 2, p.1.val = i % r) ∧ (∃ j ≤ s / 2, p.2.val = j % s)} := rfl

lemma paperQuadrant2_def (r s : ℕ) : paperQuadrant2 r s = {p : Fin r × Fin s |
    (∃ i ≤ r / 2, p.1.val = (r / 2 + i) % r) ∧ (∃ j ≤ s / 2, p.2.val = j % s)} := rfl

lemma paperQuadrant3_def (r s : ℕ) : paperQuadrant3 r s = {p : Fin r × Fin s |
    (∃ i ≤ r / 2, p.1.val = (r / 2 + i) % r) ∧ (∃ j ≤ s / 2, p.2.val = (s / 2 + j) % s)} :=
  rfl

lemma paperQuadrant4_def (r s : ℕ) : paperQuadrant4 r s = {p : Fin r × Fin s |
    (∃ i ≤ r / 2, p.1.val = i % r) ∧ (∃ j ≤ s / 2, p.2.val = (s / 2 + j) % s)} := rfl

@[simp, grind =] theorem mem_paperQuadrant1_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ paperQuadrant1 r s ↔
      (∃ i ≤ r / 2, p.1.val = i % r) ∧ (∃ j ≤ s / 2, p.2.val = j % s) := Iff.rfl

@[simp, grind =] theorem mem_paperQuadrant2_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ paperQuadrant2 r s ↔
      (∃ i ≤ r / 2, p.1.val = (r / 2 + i) % r) ∧ (∃ j ≤ s / 2, p.2.val = j % s) := Iff.rfl

@[simp, grind =] theorem mem_paperQuadrant3_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ paperQuadrant3 r s ↔
      (∃ i ≤ r / 2, p.1.val = (r / 2 + i) % r) ∧ (∃ j ≤ s / 2, p.2.val = (s / 2 + j) % s) :=
  Iff.rfl

@[simp, grind =] theorem mem_paperQuadrant4_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ paperQuadrant4 r s ↔
      (∃ i ≤ r / 2, p.1.val = i % r) ∧ (∃ j ≤ s / 2, p.2.val = (s / 2 + j) % s) := Iff.rfl

/-- Wraparound overlap in the paper's `X_2`: when `r` is even (`0 < r`, `0 < s`), `(0, 0) ∈ X_2`
even though `(0, 0)` also lies in `X_1`. -/
theorem paperQuadrant2_zero_mem_of_even {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (heven : 2 ∣ r) :
    (⟨0, hr⟩, ⟨0, hs⟩) ∈ paperQuadrant2 r s := by
  refine ⟨⟨r / 2, le_rfl, ?_⟩, ⟨0, Nat.zero_le _, by simp⟩⟩
  rcases heven with ⟨k, rfl⟩; simp [show k + k = 2 * k by omega]

private def erratum3LeftFinset : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (2, 0), (3, 3), (4, 6), (6, 5)}

private def erratum3RightFinset : Finset (Fin 7 × Fin 7) :=
  {(1, 4), (3, 3), (5, 2)}

/-- For `sevenVertexSet` around `w = (3, 3)` in `C_7 □ C_7`, `|(X_1 ∪ X_3) ∩ S_7| = 5`. -/
theorem erratum3_seven_vertex_union_13_ncard :
    ((paperQuadrant1 7 7 ∪ paperQuadrant3 7 7) ∩ sevenVertexSet).ncard = 5 := by
  have heq : (paperQuadrant1 7 7 ∪ paperQuadrant3 7 7) ∩ sevenVertexSet =
      (erratum3LeftFinset : Set (Fin 7 × Fin 7)) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_union, mem_paperQuadrant1_iff, mem_paperQuadrant3_iff,
      mem_sevenVertexSet_iff, Finset.mem_coe, erratum3LeftFinset, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases p <;> decide
  rw [heq, Set.ncard_coe_finset]; decide

/-- For `sevenVertexSet` around `w = (3, 3)` in `C_7 □ C_7`, `|(X_2 ∪ X_4) ∩ S_7| = 3`,
exceeding the claimed `≤ 2` bound of `main.tex:997`. -/
theorem erratum3_seven_vertex_union_24_ncard :
    ((paperQuadrant2 7 7 ∪ paperQuadrant4 7 7) ∩ sevenVertexSet).ncard = 3 := by
  have heq : (paperQuadrant2 7 7 ∪ paperQuadrant4 7 7) ∩ sevenVertexSet =
      (erratum3RightFinset : Set (Fin 7 × Fin 7)) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_union, mem_paperQuadrant2_iff, mem_paperQuadrant4_iff,
      mem_sevenVertexSet_iff, Finset.mem_coe, erratum3RightFinset, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases p <;> decide
  rw [heq, Set.ncard_coe_finset]; decide

/-- Explicit refutation of the paper's Claim at `main.tex:997`: `S_7` is a general position set of
`C_7 □ C_7` containing `w = (3, 3)` with `|(X_1 ∪ X_3) ∩ S_7| = 5`, yet
`|(X_2 ∪ X_4) ∩ S_7| = 3 ≰ 2`. -/
theorem erratum3_paper_claim_refuted :
    ¬ (∀ (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (S : Set (Fin r × Fin s)),
      (cycleGraph r □ cycleGraph s).IsGeneralPositionSet S →
      (⟨r / 2, by omega⟩, ⟨s / 2, by omega⟩) ∈ S →
      ((paperQuadrant1 r s ∪ paperQuadrant3 r s) ∩ S).ncard = 5 →
      ((paperQuadrant2 r s ∪ paperQuadrant4 r s) ∩ S).ncard ≤ 2) := by
  intro hclaim
  have hw : (⟨7 / 2, by decide⟩, ⟨7 / 2, by decide⟩) ∈ sevenVertexSet := by
    rw [mem_sevenVertexSet_iff]; decide
  have h2 := hclaim 7 7 (by decide) (by decide) sevenVertexSet seven_vertex_isGeneralPositionSet
    hw erratum3_seven_vertex_union_13_ncard
  have h3 := erratum3_seven_vertex_union_24_ncard
  omega

end SevenVertexAndErratum3

/-! ### 5. Main Torus Theorem (`thm:torus`), `C_3 □ C_s`, and Open Problem -/

section MainTorusTheorem

/-- The 6-element general position set `S` of `cycleGraph r □ cycleGraph s` from
`main.tex:1066-1071` for `r ≥ 6`, `s ≥ 3`, `s ≠ 4`. -/
@[expose] def torusSixSet (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | (p.1.val = 0 ∧ p.2.val = 0) ∨
    (p.1.val = r / 2 ∧ p.2.val = 0) ∨
    (p.1.val = r / 6 ∧ p.2.val = s / 3) ∨
    (p.1.val = r / 6 + r / 2 ∧ p.2.val = s / 3) ∨
    (p.1.val = 2 * r / 6 ∧ p.2.val = 2 * s / 3) ∨
    (p.1.val = 2 * r / 6 + r / 2 ∧ p.2.val = 2 * s / 3)}

lemma torusSixSet_def (r s : ℕ) : torusSixSet r s =
    {p : Fin r × Fin s | (p.1.val = 0 ∧ p.2.val = 0) ∨ (p.1.val = r / 2 ∧ p.2.val = 0) ∨
      (p.1.val = r / 6 ∧ p.2.val = s / 3) ∨ (p.1.val = r / 6 + r / 2 ∧ p.2.val = s / 3) ∨
      (p.1.val = 2 * r / 6 ∧ p.2.val = 2 * s / 3) ∨
      (p.1.val = 2 * r / 6 + r / 2 ∧ p.2.val = 2 * s / 3)} := rfl

@[simp, grind =] theorem mem_torusSixSet_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ torusSixSet r s ↔
      (p.1.val = 0 ∧ p.2.val = 0) ∨ (p.1.val = r / 2 ∧ p.2.val = 0) ∨
      (p.1.val = r / 6 ∧ p.2.val = s / 3) ∨ (p.1.val = r / 6 + r / 2 ∧ p.2.val = s / 3) ∨
      (p.1.val = 2 * r / 6 ∧ p.2.val = 2 * s / 3) ∨
      (p.1.val = 2 * r / 6 + r / 2 ∧ p.2.val = 2 * s / 3) := Iff.rfl

private def torusSixPt (r s : ℕ) (hr : 6 ≤ r) (hs : 3 ≤ s) : Fin 6 → Fin r × Fin s
  | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨r / 2, by omega⟩, ⟨0, by omega⟩)
  | 2 => (⟨r / 6, by omega⟩, ⟨s / 3, by omega⟩)
  | 3 => (⟨r / 6 + r / 2, by omega⟩, ⟨s / 3, by omega⟩)
  | 4 => (⟨2 * r / 6, by omega⟩, ⟨2 * s / 3, by omega⟩)
  | 5 => (⟨2 * r / 6 + r / 2, by omega⟩, ⟨2 * s / 3, by omega⟩)

private lemma torusSixPt_fst_inj {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) :
    Function.Injective (fun i ↦ (torusSixPt r s hr hs i).1) := by
  intro i j hij; have hval := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> dsimp [torusSixPt] at hval <;> first | rfl | omega

private lemma torusSixPt_inj {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) :
    Function.Injective (torusSixPt r s hr hs) :=
  fun _ _ h ↦ torusSixPt_fst_inj hr hs (congrArg Prod.fst h)

private lemma torusSixSet_eq_range {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) :
    torusSixSet r s = Set.range (torusSixPt r s hr hs) := by
  ext ⟨x, y⟩; rw [mem_torusSixSet_iff]; constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> first
      | exact ⟨0, Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩
      | exact ⟨1, Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩
      | exact ⟨2, Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩
      | exact ⟨3, Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩
      | exact ⟨4, Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩
      | exact ⟨5, Prod.ext (Fin.ext hx.symm) (Fin.ext hy.symm)⟩
  · rintro ⟨i, heq⟩; rw [← heq]; fin_cases i <;> simp [torusSixPt]

/-- For `r ≥ 6` and `s ≥ 3`, `torusSixSet r s` has cardinality `6`. -/
theorem torusSixSet_ncard {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) :
    (torusSixSet r s).ncard = 6 := by
  rw [torusSixSet_eq_range hr hs, Set.ncard_range_of_injective (torusSixPt_inj hr hs)]; simp

private lemma cycDist_three_lt {s : ℕ} (hs : 3 ≤ s) (hs4 : s ≠ 4) {a b c : Fin s}
    (ha : a.val = 0 ∨ a.val = s / 3 ∨ a.val = 2 * s / 3)
    (hb : b.val = 0 ∨ b.val = s / 3 ∨ b.val = 2 * s / 3)
    (hc : c.val = 0 ∨ c.val = s / 3 ∨ c.val = 2 * s / 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycDist s a c < cycDist s a b + cycDist s b c := by
  wlog hac_lt : a.val < c.val generalizing a c
  · have hlt : c.val < a.val := lt_of_le_of_ne (not_lt.mp hac_lt) (fun h ↦ hac (Fin.ext h.symm))
    rw [cycDist_comm s a c, cycDist_comm s a b, cycDist_comm s b c, add_comm]
    exact this hc ha hbc.symm hac.symm hab.symm hlt
  have h1 : 2 * (s / 3) < s := by omega
  have h2 : 2 * (2 * s / 3 - s / 3) < s := by omega
  have h3 : 2 * (s - 2 * s / 3) < s := by omega
  have hab_v : a.val ≠ b.val := fun heq ↦ hab (Fin.ext heq)
  have hac_v : a.val ≠ c.val := fun heq ↦ hac (Fin.ext heq)
  have hbc_v : b.val ≠ c.val := fun heq ↦ hbc (Fin.ext heq)
  have ha_cases : (a.val = 0 ∧ c.val = s / 3 ∧ b.val = 2 * s / 3) ∨
      (a.val = 0 ∧ c.val = 2 * s / 3 ∧ b.val = s / 3) ∨
      (a.val = s / 3 ∧ c.val = 2 * s / 3 ∧ b.val = 0) := by
    rcases ha with h | h | h <;> rcases hc with g | g | g <;> rcases hb with k | k | k <;> omega
  rcases ha_cases with ⟨ha0, hc1, hb2⟩ | ⟨ha0, hc2, hb1⟩ | ⟨ha1, hc2, hb0⟩
  · rw [cycDist_eq_of_le hac_lt.le (by omega), cycDist_eq_wrap_of_le (by omega) (by omega),
      cycDist_comm s b c, cycDist_eq_of_le (by omega) (by omega)]; omega
  · rw [cycDist_eq_wrap_of_le hac_lt.le (by omega), cycDist_eq_of_le (by omega) (by omega),
      cycDist_eq_of_le (by omega) (by omega)]; omega
  · rw [cycDist_eq_of_le hac_lt.le (by omega), cycDist_comm s a b,
      cycDist_eq_of_le (by omega) (by omega), cycDist_eq_wrap_of_le (by omega) (by omega)]; omega

private lemma torusSixPt_same_layer_dist {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s)
    {i j : Fin 6} (hij : i ≠ j) (h2 : (torusSixPt r s hr hs i).2 = (torusSixPt r s hr hs j).2) :
    cycDist r (torusSixPt r s hr hs i).1 (torusSixPt r s hr hs j).1 = r / 2 := by
  fin_cases i <;> fin_cases j <;> dsimp [torusSixPt] at hij h2 ⊢
  all_goals first
    | exact absurd rfl hij
    | (have hv := congrArg Fin.val h2; dsimp at hv; omega)
    | (refine (cycDist_eq_of_le ?_ ?_).trans ?_ <;> (dsimp only; omega))
    | (rw [cycDist_comm]; refine (cycDist_eq_of_le ?_ ?_).trans ?_ <;> (dsimp only; omega))

private lemma torusSixPt_layer {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) {a b : Fin 6}
    (hab : (torusSixPt r s hr hs a).2 = (torusSixPt r s hr hs b).2) :
    a.val / 2 = b.val / 2 := by
  have hv := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> dsimp [torusSixPt] at hv <;> first | rfl | omega

/-- `torusSixSet r s` is a general position set in `cycleGraph r □ cycleGraph s` whenever
`6 ≤ r`, `3 ≤ s`, and `s ≠ 4`. -/
theorem torusSixSet_isGeneralPositionSet {r s : ℕ} (hr : 6 ≤ r) (hs : 3 ≤ s) (hs4 : s ≠ 4) :
    (cycleGraph r □ cycleGraph s).IsGeneralPositionSet (torusSixSet r s) := by
  have hrpos : 0 < r := by omega
  have hspos : 0 < s := by omega
  have hgp := (connected_cycleGraph_boxProd hrpos hspos).preconnected
  rw [hgp.isGeneralPositionSet_iff_forall_ne_dist_lt]
  intro u v x hu hv hx huv hux hvx
  rw [torusSixSet_eq_range hr hs] at hu hv hx
  rcases hu with ⟨i, rfl⟩; rcases hv with ⟨j, rfl⟩; rcases hx with ⟨k, rfl⟩
  have hij : i ≠ j := fun h ↦ huv (by rw [h])
  have hik : i ≠ k := fun h ↦ hux (by rw [h])
  have hjk : j ≠ k := fun h ↦ hvx (by rw [h])
  rw [dist_cycleGraph_boxProd hrpos hspos, dist_cycleGraph_boxProd hrpos hspos,
    dist_cycleGraph_boxProd hrpos hspos]
  change cycDist r (torusSixPt r s hr hs i).1 (torusSixPt r s hr hs j).1 +
        cycDist s (torusSixPt r s hr hs i).2 (torusSixPt r s hr hs j).2 <
      (cycDist r (torusSixPt r s hr hs i).1 (torusSixPt r s hr hs k).1 +
        cycDist s (torusSixPt r s hr hs i).2 (torusSixPt r s hr hs k).2) +
      (cycDist r (torusSixPt r s hr hs k).1 (torusSixPt r s hr hs j).1 +
        cycDist s (torusSixPt r s hr hs k).2 (torusSixPt r s hr hs j).2)
  have htri1 := cycDist_triangle hrpos (torusSixPt r s hr hs i).1
    (torusSixPt r s hr hs k).1 (torusSixPt r s hr hs j).1
  have htri2 := cycDist_triangle hspos (torusSixPt r s hr hs i).2
    (torusSixPt r s hr hs k).2 (torusSixPt r s hr hs j).2
  have hsnd_mem : ∀ t : Fin 6, (torusSixPt r s hr hs t).2.val = 0 ∨
      (torusSixPt r s hr hs t).2.val = s / 3 ∨ (torusSixPt r s hr hs t).2.val = 2 * s / 3 := by
    intro t; fin_cases t <;> simp [torusSixPt]
  have hnot3 : ¬ ((torusSixPt r s hr hs i).2 = (torusSixPt r s hr hs j).2 ∧
      (torusSixPt r s hr hs i).2 = (torusSixPt r s hr hs k).2) := fun ⟨h1, h2⟩ ↦
    (by decide : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      ¬ (a.val / 2 = b.val / 2 ∧ a.val / 2 = c.val / 2))
      i j k hij hik hjk ⟨torusSixPt_layer hr hs h1, torusSixPt_layer hr hs h2⟩
  by_cases hij2 : (torusSixPt r s hr hs i).2 = (torusSixPt r s hr hs j).2
  · have hik2 : (torusSixPt r s hr hs i).2 ≠ (torusSixPt r s hr hs k).2 :=
      fun h ↦ hnot3 ⟨hij2, h⟩
    have hkj2 : (torusSixPt r s hr hs k).2 ≠ (torusSixPt r s hr hs j).2 :=
      hij2 ▸ hik2.symm
    have hs0 : cycDist s (torusSixPt r s hr hs i).2 (torusSixPt r s hr hs j).2 = 0 := by
      rw [hij2, cycDist_self]
    have := cycDist_pos_of_ne hik2; have := cycDist_pos_of_ne hkj2; omega
  · by_cases hik2 : (torusSixPt r s hr hs i).2 = (torusSixPt r s hr hs k).2
    · have hhalf := torusSixPt_same_layer_dist hr hs hik hik2
      have hne_kj : (torusSixPt r s hr hs k).1 ≠ (torusSixPt r s hr hs j).1 :=
        fun heq ↦ hjk (torusSixPt_fst_inj hr hs heq.symm)
      have hpos : 0 < cycDist r (torusSixPt r s hr hs k).1 (torusSixPt r s hr hs j).1 :=
        cycDist_pos_of_ne hne_kj
      have hle := cycDist_le_half (torusSixPt r s hr hs i).1 (torusSixPt r s hr hs j).1
      rw [hik2, cycDist_self] at htri2 ⊢; omega
    · by_cases hkj2 : (torusSixPt r s hr hs k).2 = (torusSixPt r s hr hs j).2
      · have hhalf := torusSixPt_same_layer_dist hr hs hjk.symm hkj2
        have hne_ik : (torusSixPt r s hr hs i).1 ≠ (torusSixPt r s hr hs k).1 :=
          fun heq ↦ hik (torusSixPt_fst_inj hr hs heq)
        have hpos : 0 < cycDist r (torusSixPt r s hr hs i).1 (torusSixPt r s hr hs k).1 :=
          cycDist_pos_of_ne hne_ik
        have hle := cycDist_le_half (torusSixPt r s hr hs i).1 (torusSixPt r s hr hs j).1
        rw [hkj2, cycDist_self] at htri2 ⊢; omega
      · have hlt := cycDist_three_lt hs hs4 (hsnd_mem i) (hsnd_mem k) (hsnd_mem j)
          hik2 hij2 hkj2
        omega

/-- Main theorem of Section 4 (, `main.tex:1058`): if `r ≥ s ≥ 3`, `s ≠ 4`,
and `r ≥ 6`, then `(cycleGraph r □ cycleGraph s).generalPositionNumber ∈ {6, 7}`. -/
theorem thm_torus {r s : ℕ} (hs : 3 ≤ s) (hsr : s ≤ r) (hs4 : s ≠ 4) (hr : 6 ≤ r) :
    (cycleGraph r □ cycleGraph s).generalPositionNumber = 6 ∨
      (cycleGraph r □ cycleGraph s).generalPositionNumber = 7 := by
  have hup := thm_torus_up (hs.trans hsr) hs
  have hlo : 6 ≤ (cycleGraph r □ cycleGraph s).generalPositionNumber := by
    rw [← torusSixSet_ncard hr hs]
    exact (torusSixSet_isGeneralPositionSet hr hs hs4).ncard_le_generalPositionNumber
  omega

/-- Exact correspondence between `torusSixSet 6 3` and Figure `fig:C6-times-C3`
(`main.tex:1075-1102`, shifted to 0-based `Fin 6 × Fin 3`). -/
theorem fig_C6_times_C3_eq :
    torusSixSet 6 3 = {(0, 0), (3, 0), (1, 1), (4, 1), (2, 2), (5, 2)} := by
  ext p; simp only [mem_torusSixSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases p <;> decide

private lemma cycleGraph_ncard_le_three {s : ℕ} (hs : 0 < s) {T : Set (Fin s)}
    (hT : (cycleGraph s).IsGeneralPositionSet T) : T.ncard ≤ 3 := by
  by_contra hgt
  let z : Fin s := ⟨0, hs⟩
  let φ : Fin s → Fin s × Fin s := (cycleGraph s).boxProdLeft (cycleGraph s) z
  have hS : (cycleGraph s □ cycleGraph s).IsGeneralPositionSet (φ '' T) := by
    rw [isGeneralPositionSet_image_iff_of_forall_edist_eq
      (edist_boxProdLeft (cycleGraph s) (cycleGraph s) z)]
    exact hT
  have hcard : 4 ≤ (φ '' T).ncard := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]; omega
  let Tf := (Set.toFinite T).toFinset
  have hTf : 4 ≤ Tf.card := by
    rw [← Set.ncard_eq_toFinset_card T (Set.toFinite T)]; omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hTf
  let e : Fin 4 ≃ U := (U.equivFinOfCardEq hUcard).symm
  let g : Fin 4 → Fin s := fun i ↦ (e i).1
  have hginj : Function.Injective g := fun i j hij ↦ e.injective (Subtype.ext hij)
  let σ := Tuple.sort g
  let x : Fin 4 → Fin s := g ∘ σ
  have hxinj : Function.Injective x := hginj.comp σ.injective
  have hxmem : ∀ i, φ (x i) ∈ φ '' T := fun i ↦
    ⟨x i, (Set.toFinite T).mem_toFinset.mp (hUsub (e (σ i)).2), rfl⟩
  have hmono : Monotone x := Tuple.monotone_sort g
  have h01 : (x 0).val < (x 1).val := lt_of_le_of_ne (hmono (by decide : (0 : Fin 4) ≤ 1))
    fun h ↦ absurd (hxinj (Fin.ext h)) (by decide)
  have h12 : (x 1).val < (x 2).val := lt_of_le_of_ne (hmono (by decide : (1 : Fin 4) ≤ 2))
    fun h ↦ absurd (hxinj (Fin.ext h)) (by decide)
  have h23 : (x 2).val < (x 3).val := lt_of_le_of_ne (hmono (by decide : (2 : Fin 4) ≤ 3))
    fun h ↦ absurd (hxinj (Fin.ext h)) (by decide)
  rcases le_or_gt (2 * ((x 2).val - (x 0).val)) s with hle | hge
  · exact torus_not_gp_of_cycDist hs hs hS (hxmem 0) (hxmem 1) (hxmem 2)
      (ne_fst fun h ↦ absurd (hxinj h) (by decide)) (ne_fst fun h ↦ absurd (hxinj h) (by decide))
      (cycDist_between_le h01.le h12.le hle) (by simp [φ, cycDist_self])
  · exact torus_not_gp_of_cycDist hs hs hS (hxmem 0) (hxmem 3) (hxmem 2)
      (ne_fst fun h ↦ absurd (hxinj h) (by decide)) (ne_fst fun h ↦ absurd (hxinj h) (by decide))
      (cycDist_between_wrap_right (h01.le.trans h12.le) hge.le h23.le) (by simp [φ, cycDist_self])

/-- For every `s ≥ 3`, `(cycleGraph 3 □ cycleGraph s).generalPositionNumber ≤ 6`
(cf. `main.tex:103`). -/
theorem cycleGraph_three_boxProd_generalPositionNumber_le_six {s : ℕ} (hs : 3 ≤ s) :
    (cycleGraph 3 □ cycleGraph s).generalPositionNumber ≤ 6 := by
  have hspos : 0 < s := by omega
  obtain ⟨S, hS, hcard⟩ := (cycleGraph 3 □ cycleGraph s).exists_isGeneralPositionSet_ncard_eq
  rw [← hcard]
  let L : Fin 3 → Set (Fin 3 × Fin s) := fun i ↦ S ∩ {p | p.1 = i}
  have hL_le : ∀ i : Fin 3, (L i).ncard ≤ 3 := fun i ↦ by
    let φ : Fin s → Fin 3 × Fin s := (cycleGraph 3).boxProdRight (cycleGraph s) i
    have hT : (cycleGraph s).IsGeneralPositionSet (φ ⁻¹' S) :=
      isGeneralPositionSet_preimage_of_forall_edist_eq
        (edist_boxProdRight (cycleGraph 3) (cycleGraph s) i) hS
    have him : φ '' (φ ⁻¹' S) = L i := by
      ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_ofPred_eq, L, φ, boxProdRight_apply]; constructor
      · rintro ⟨y, hyS, h⟩; rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hyS, rfl⟩
      · rintro ⟨hyS, rfl⟩; exact ⟨b, hyS, rfl⟩
    rw [← him, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    exact cycleGraph_ncard_le_three hspos hT
  by_cases h3 : ∃ i : Fin 3, (L i).ncard = 3
  · obtain ⟨i, hi3⟩ := h3
    have hsub : S ⊆ L i := by
      intro p hp; by_contra hpL
      have hji : p.1 ≠ i := fun h ↦ hpL ⟨hp, h⟩
      let Lf := (Set.toFinite (L i)).toFinset
      have hLf_card : Lf.card = 3 := by
        rw [← Set.ncard_eq_toFinset_card (L i) (Set.toFinite (L i))]; exact hi3
      obtain ⟨q₁, q₂, q₃, h12, h13, h23, hLf⟩ := Finset.card_eq_three.mp hLf_card
      let U : Finset (Fin 3 × Fin s) := {q₁, q₂, q₃}
      have hUcard : U.card = 3 := by simp [U, h12, h13, h23]
      let e : Fin 3 ≃ U := (U.equivFinOfCardEq hUcard).symm
      let key : Fin 3 → Fin s := fun t ↦ (e t).1.2
      let σ := Tuple.sort key
      let q : Fin 3 → Fin 3 × Fin s := fun t ↦ (e (σ t)).1
      have hqinj : Function.Injective q := fun _ _ h ↦ σ.injective (e.injective (Subtype.ext h))
      have hqmem : ∀ t, q t ∈ L i := fun t ↦ by
        have hm : (e (σ t)).1 ∈ Lf := by rw [hLf]; exact (e (σ t)).2
        exact (Set.toFinite (L i)).mem_toFinset.mp hm
      have hq1 : ∀ t, (q t).1 = i := fun t ↦ (hqmem t).2
      have hqS : ∀ t, (q t) ∈ S := fun t ↦ (hqmem t).1
      have hmono : Monotone fun t ↦ (q t).2 := Tuple.monotone_sort key
      have hy01 : (q 0).2.val < (q 1).2.val :=
        lt_of_le_of_ne (hmono (by decide : (0 : Fin 3) ≤ 1))
          fun h ↦ absurd (hqinj (Prod.ext (by rw [hq1 0, hq1 1]) (Fin.ext h))) (by decide)
      have hy12 : (q 1).2.val < (q 2).2.val :=
        lt_of_le_of_ne (hmono (by decide : (1 : Fin 3) ≤ 2))
          fun h ↦ absurd (hqinj (Prod.ext (by rw [hq1 1, hq1 2]) (Fin.ext h))) (by decide)
      have hc1 : cycDist 3 p.1 i = 1 :=
        (by decide : ∀ a b : Fin 3, a ≠ b → cycDist 3 a b = 1) p.1 i hji
      have h_3p : ∀ t, cycDist 3 p.1 (q t).1 = 1 := fun t ↦ by rw [hq1 t]; exact hc1
      have h_3q : ∀ a b, cycDist 3 (q a).1 (q b).1 = 0 := fun a b ↦ by
        rw [hq1 a, hq1 b, cycDist_self]
      have hq20_lt : s < 2 * ((q 2).2.val - (q 0).2.val) := by
        by_contra hle
        exact torus_not_gp_of_cycDist (by decide) hspos hS (hqS 0) (hqS 1) (hqS 2)
          (ne_snd (by omega)) (ne_snd (by omega))
          (by rw [h_3q, h_3q, h_3q]) (cycDist_between_le hy01.le hy12.le (by omega))
      have hq10_lt : 2 * ((q 1).2.val - (q 0).2.val) < s := by
        by_contra hle
        exact torus_not_gp_of_cycDist (by decide) hspos hS (hqS 0) (hqS 2) (hqS 1)
          (ne_snd (by omega)) (ne_snd (by omega))
          (by rw [h_3q, h_3q, h_3q]) (cycDist_between_wrap_right hy01.le (by omega) hy12.le)
      have hq21_lt : 2 * ((q 2).2.val - (q 1).2.val) < s := by
        by_contra hle
        exact torus_not_gp_of_cycDist (by decide) hspos hS (hqS 1) (hqS 0) (hqS 2)
          (ne_snd (by omega)) (ne_snd (by omega))
          (by rw [h_3q, h_3q, h_3q]) (cycDist_between_wrap_left hy12.le (by omega) hy01.le)
      have hq_fst : ∀ t, p ≠ q t := fun t h ↦ hji (by rw [h, hq1 t])
      have hp_lt := p.2.isLt; have hq2_lt := (q 2).2.isLt
      rcases lt_trichotomy p.2.val (q 0).2.val with hy_0 | hy_0 | hy_0
      · rcases le_or_gt (2 * ((q 1).2.val - p.2.val)) s with hle | hgt
        · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 0) (hqS 1)
            (hq_fst 0).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
            (cycDist_between_le hy_0.le hy01.le hle)
        · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 2) (hqS 1)
            (hq_fst 2).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
            (cycDist_between_wrap_right (hy_0.le.trans hy01.le) hgt.le hy12.le)
      · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 0) (hqS 1)
          (hq_fst 0).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
          (by have : p.2 = (q 0).2 := Fin.ext hy_0; rw [this, cycDist_self, zero_add])
      · rcases lt_trichotomy p.2.val (q 1).2.val with hy_1 | hy_1 | hy_1
        · rcases le_or_gt (2 * ((q 2).2.val - p.2.val)) s with hle | hgt
          · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 1) (hqS 2)
              (hq_fst 1).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
              (cycDist_between_le hy_1.le hy12.le hle)
          · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 0) (hqS 2)
              (hq_fst 0).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
              (cycDist_between_wrap_left (hy_1.le.trans hy12.le) hgt.le hy_0.le)
        · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 1) (hqS 0)
            (hq_fst 1).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
            (by have : p.2 = (q 1).2 := Fin.ext hy_1; rw [this, cycDist_self, zero_add])
        · rcases lt_trichotomy p.2.val (q 2).2.val with hy_2 | hy_2 | hy_2
          · rcases le_or_gt (2 * (p.2.val - (q 0).2.val)) s with hle | hgt
            · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 1) (hqS 0)
                (hq_fst 1).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
                (cycDist_between_ge hy01.le hy_1.le hle)
            · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 2) (hqS 0)
                (hq_fst 2).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
                (cycDist_between_wrap_right' (hy01.le.trans hy_1.le) hgt.le hy_2.le)
          · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 2) (hqS 0)
              (hq_fst 2).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
              (by have : p.2 = (q 2).2 := Fin.ext hy_2; rw [this, cycDist_self, zero_add])
          · rcases le_or_gt (2 * (p.2.val - (q 1).2.val)) s with hle | hgt
            · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 2) (hqS 1)
                (hq_fst 2).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
                (cycDist_between_ge hy12.le hy_2.le hle)
            · exact torus_not_gp_of_cycDist (by decide) hspos hS hp (hqS 0) (hqS 1)
                (hq_fst 0).symm (ne_snd (by omega)) (by rw [h_3p, h_3p, h_3q])
                (cycDist_between_wrap_left' (hy12.le.trans hy_2.le) hgt.le hy01.le)
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have h2 : ∀ i : Fin 3, (L i).ncard ≤ 2 := fun i ↦ by
      have hle := hL_le i; have hne : (L i).ncard ≠ 3 := fun h ↦ h3 ⟨i, h⟩; omega
    have hsub : S ⊆ L 0 ∪ L 1 ∪ L 2 := by
      rintro ⟨a, b⟩ hp; fin_cases a
      · exact Or.inl (Or.inl ⟨hp, rfl⟩)
      · exact Or.inl (Or.inr ⟨hp, rfl⟩)
      · exact Or.inr ⟨hp, rfl⟩
    calc S.ncard ≤ (L 0 ∪ L 1 ∪ L 2).ncard := Set.ncard_le_ncard hsub
      _ ≤ (L 0 ∪ L 1).ncard + (L 2).ncard := Set.ncard_union_le _ _
      _ ≤ (L 0).ncard + (L 1).ncard + (L 2).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
      _ ≤ 6 := by have := h2 0; have := h2 1; have := h2 2; omega

/-- Exact value `(cycleGraph 3 □ cycleGraph s).generalPositionNumber = 6` for `s ≥ 6`
(`main.tex:103`). -/
theorem cycleGraph_three_boxProd_generalPositionNumber {s : ℕ} (hs : 6 ≤ s) :
    (cycleGraph 3 □ cycleGraph s).generalPositionNumber = 6 := by
  have hle := cycleGraph_three_boxProd_generalPositionNumber_le_six (by omega : 3 ≤ s)
  have hge : 6 ≤ (cycleGraph 3 □ cycleGraph s).generalPositionNumber := by
    rw [(boxProdComm (G := cycleGraph 3) (H := cycleGraph s)).generalPositionNumber_eq,
      ← torusSixSet_ncard hs (by decide : 3 ≤ 3)]
    exact (torusSixSet_isGeneralPositionSet hs (by decide : 3 ≤ 3)
      (by decide)).ncard_le_generalPositionNumber
  exact le_antisymm hle hge

/-- Exact value `(cycleGraph 6 □ cycleGraph 3).generalPositionNumber = 6` (`fig:C6-times-C3`). -/
theorem cycleGraph_six_boxProd_three_generalPositionNumber :
    (cycleGraph 6 □ cycleGraph 3).generalPositionNumber = 6 := by
  rw [(boxProdComm (G := cycleGraph 6) (H := cycleGraph 3)).generalPositionNumber_eq]
  exact cycleGraph_three_boxProd_generalPositionNumber (by decide)

/-- Open problem from `main.tex:1110-1114`: for `r ≥ 3`, `r ≠ 4`, `s ≥ 6` (with `thm:torus`
constraining `gp(C_r □ C_s) ∈ {6, 7}` up to swapping `r, s`), determine whether
`(cycleGraph r □ cycleGraph s).generalPositionNumber = 6` (note the source typo at `main.tex:1113`
writing `"= 6 or whether gp(C_r □ C_s) = 6"` for `= 6` or `= 7`). -/
@[expose] def torusSixProblem (r s : ℕ) : Prop :=
  (cycleGraph r □ cycleGraph s).generalPositionNumber = 6

lemma torusSixProblem_def (r s : ℕ) :
    torusSixProblem r s ↔ (cycleGraph r □ cycleGraph s).generalPositionNumber = 6 := Iff.rfl

@[simp, grind =] theorem torusSixProblem_iff {r s : ℕ} :
    torusSixProblem r s ↔ (cycleGraph r □ cycleGraph s).generalPositionNumber = 6 := Iff.rfl

end MainTorusTheorem

end Papers.arxiv_1907_04535
