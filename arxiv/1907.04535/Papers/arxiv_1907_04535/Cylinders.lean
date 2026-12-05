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

public import Papers.arxiv_1907_04535.CylindersUpper

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# General Position Number of Cylinder Graphs and Erratum 2 Witness

This module establishes the main theorem `thm:cylinders` of Section 3 (,
`main.tex:260-297`) of `arXiv:1907.04535` on cylinder graphs `pathGraph r □ cycleGraph s`
(`2 ≤ r`, `3 ≤ s`), together with the Erratum 2 counterexample (`main.tex:938-944`), under standard
Lean axioms (re-exporting `lem:general` and the universal upper bounds from
`Papers.arxiv_1907_04535.CylindersGeneral` and `Papers.arxiv_1907_04535.CylindersUpper`):

1. **Exact values (`thm:cylinders`)**: exact general position numbers for `P_2 □ C_3` (`3`),
   `2 ≤ r ≤ 4` (`4` outside `(2, 3)`), `P_r □ C_8` (`4` for `5 ≤ r`), and `s = 7` or `9 ≤ s`
   (`5` for `5 ≤ r`), packaged into the unified theorem `thm_cylinders`.
2. **Erratum 2 (`main.tex:938-944`)**: explicit refutation of the Case 3 partition claim
   `B_1 ∪ B_2 ∪ B_3 ∪ B_4 = A_2 - F(S_1)` on `P_5 □ C_9` using `S_1 = {(0, 1), (2, 0), (3, 2)}`
   and `(1, 6) ∈ (A_2 \ F(S_1)) \ (B_1 ∪ B_2 ∪ B_3 ∪ B_4)`.

## Main declarations

- **Cylinder theorem (`thm:cylinders`)**: `Papers.arxiv_1907_04535.thm_cylinders_two_three`,
  `Papers.arxiv_1907_04535.thm_cylinders_small_r`,
  `Papers.arxiv_1907_04535.thm_cylinders_eight`,
  `Papers.arxiv_1907_04535.thm_cylinders_large`, `Papers.arxiv_1907_04535.thm_cylinders`.
- **Erratum 2 definitions & counterexample**: `Papers.arxiv_1907_04535.case3A1`,
  `Papers.arxiv_1907_04535.case3A1_def`, `Papers.arxiv_1907_04535.mem_case3A1_iff`,
  `Papers.arxiv_1907_04535.case3A2`, `Papers.arxiv_1907_04535.case3A2_def`,
  `Papers.arxiv_1907_04535.mem_case3A2_iff`, `Papers.arxiv_1907_04535.case3B1`,
  `Papers.arxiv_1907_04535.case3B1_def`, `Papers.arxiv_1907_04535.mem_case3B1_iff`,
  `Papers.arxiv_1907_04535.case3B2`, `Papers.arxiv_1907_04535.case3B2_def`,
  `Papers.arxiv_1907_04535.mem_case3B2_iff`, `Papers.arxiv_1907_04535.case3B3`,
  `Papers.arxiv_1907_04535.case3B3_def`, `Papers.arxiv_1907_04535.mem_case3B3_iff`,
  `Papers.arxiv_1907_04535.case3B4`, `Papers.arxiv_1907_04535.case3B4_def`,
  `Papers.arxiv_1907_04535.mem_case3B4_iff`,
  `Papers.arxiv_1907_04535.erratum_case3_B_counterexample`.

## Source correspondence

-  (`main.tex:260-954`): `thm_cylinders_two_three`,
  `thm_cylinders_small_r`, `thm_cylinders_eight`, `thm_cylinders_large`, `thm_cylinders`.
- Case 3 `B_1 ∪ B_2 ∪ B_3 ∪ B_4` claim (`main.tex:938-944`): `case3A1`, `case3A2`, `case3B1`,
  `case3B2`, `case3B3`, `case3B4`, `erratum_case3_B_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for Erratum 2 (`B_1 ∪ B_2 ∪ B_3 ∪ B_4 ≠ A_2 \ F(S_1)`).
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Local Distance and Witness Helpers -/

section WitnessHelpers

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

private def cylSevenVec : Fin 5 → Fin 5 × Fin 7
  | 0 => (0, 0)
  | 1 => (1, 2)
  | 2 => (2, 4)
  | 3 => (3, 6)
  | 4 => (4, 1)

private def cylDistSeven (a b : Fin 5 × Fin 7) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) + min (a.2 - b.2).val (b.2 - a.2).val

private lemma cylSeven_gp_dec :
    ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      cylDistSeven (cylSevenVec i) (cylSevenVec j) <
        cylDistSeven (cylSevenVec i) (cylSevenVec k) +
          cylDistSeven (cylSevenVec k) (cylSevenVec j) := by
  decide

private def cylNineVec (r s : ℕ) (hr : 5 ≤ r) (hs : 9 ≤ s) (i : Fin 5) : Fin r × Fin s :=
  if i.val = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩)
  else if i.val = 1 then (⟨1, by omega⟩, ⟨4, by omega⟩)
  else if i.val = 2 then (⟨2, by omega⟩, ⟨s / 2 + 2, by omega⟩)
  else if i.val = 3 then (⟨3, by omega⟩, ⟨0, by omega⟩)
  else (⟨4, by omega⟩, ⟨3, by omega⟩)

private def cylNineDist (s : ℕ) (i j : Fin 5) : ℕ :=
  let a := i.val
  let b := j.val
  if a = b then 0
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 4
  else if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 6
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then s - s / 2 + 1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then s / 2 - 1
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then s - s / 2 - 1
  else s / 2 + 1

private lemma cylNineDist_comm (s : ℕ) (i j : Fin 5) :
    cylNineDist s i j = cylNineDist s j i := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp [cylNineDist]

private lemma cylNineDist_lt {s : ℕ} (hs : 9 ≤ s) {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cylNineDist s i j < cylNineDist s i k + cylNineDist s k j := by
  have h_not2 : ∀ a b : Fin 5, a ≠ b → a ≠ 2 → b ≠ 2 →
      4 ≤ cylNineDist s a b ∧ cylNineDist s a b ≤ 6 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab ha2 hb2
    interval_cases a <;> interval_cases b
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl ha2
      | exact absurd rfl hb2
      | simp [cylNineDist]
  have h_two : ∀ a : Fin 5, a ≠ 2 →
      s / 2 - 1 ≤ cylNineDist s 2 a ∧ cylNineDist s 2 a ≤ s - s / 2 + 1 := by
    rintro ⟨a, ha⟩ ha2
    interval_cases a
    all_goals first
      | exact absurd rfl ha2
      | (simp [cylNineDist]; omega)
  by_cases hi2 : i = 2
  · subst hi2
    have h1 := h_two j hij.symm
    have h2 := h_two k hik.symm
    have h3 := h_not2 k j hjk.symm hik.symm hij.symm
    omega
  · by_cases hj2 : j = 2
    · subst hj2
      rw [cylNineDist_comm s i 2, cylNineDist_comm s k 2]
      have h1 := h_two i hij
      have h2 := h_two k hjk.symm
      have h3 := h_not2 i k hik hij hjk.symm
      omega
    · by_cases hk2 : k = 2
      · subst hk2
        rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        interval_cases i <;> interval_cases j
        all_goals first
          | exact absurd rfl hij
          | exact absurd rfl hi2
          | exact absurd rfl hj2
          | (simp [cylNineDist]; omega)
      · have h1 := h_not2 i j hij hi2 hj2
        have h2 := h_not2 i k hik hi2 hk2
        have h3 := h_not2 k j hjk.symm hk2 hj2
        omega

private def cylErratumVec : Fin 4 → Fin 5 × Fin 9
  | 0 => (1, 6)
  | 1 => (0, 1)
  | 2 => (2, 0)
  | 3 => (3, 2)

private def cylDistErratum (a b : Fin 5 × Fin 9) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) + min (a.2 - b.2).val (b.2 - a.2).val

private lemma cylErratum_gp_dec :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      cylDistErratum (cylErratumVec i) (cylErratumVec j) <
        cylDistErratum (cylErratumVec i) (cylErratumVec k) +
          cylDistErratum (cylErratumVec k) (cylErratumVec j) := by
  decide

end WitnessHelpers

/-! ### 2. General Position Number of Cylinders (`thm:cylinders`) -/

section TheoremCylinders

private lemma four_le_generalPositionNumber_of_four_le {r s : ℕ} (hr : 2 ≤ r) (hs : 4 ≤ s) :
    4 ≤ (pathGraph r □ cycleGraph s).generalPositionNumber := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  let u₀ : Fin r × Fin s := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let u₁ : Fin r × Fin s := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let u₂ : Fin r × Fin s := (⟨0, by omega⟩, ⟨s / 2, by omega⟩)
  let u₃ : Fin r × Fin s := (⟨1, by omega⟩, ⟨s / 2 + 1, by omega⟩)
  let S : Set (Fin r × Fin s) := {u₀, u₁, u₂, u₃}
  have hne01 : u₀ ≠ u₁ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; dsimp [u₀, u₁] at this; omega
  have hne02 : u₀ ≠ u₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; dsimp [u₀, u₂] at this; omega
  have hne03 : u₀ ≠ u₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; dsimp [u₀, u₃] at this; omega
  have hne12 : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; dsimp [u₁, u₂] at this; omega
  have hne13 : u₁ ≠ u₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.2.val) h; dsimp [u₁, u₃] at this; omega
  have hne23 : u₂ ≠ u₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin s ↦ p.1.val) h; dsimp [u₂, u₃] at this; omega
  have hcard : S.ncard = 4 := by
    dsimp [S]
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02, hne03]),
      Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
      Set.ncard_pair hne23]
  have hgp : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S := by
    have hconn := connected_pathGraph_boxProd_cycleGraph hr0 hs0
    rw [hconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    intro a b c ha hb hc hab hac hbc
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | (rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0,
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0];
          dsimp [u₀, u₁, u₂, u₃]; omega)
  exact calc 4 = S.ncard := hcard.symm
    _ ≤ (pathGraph r □ cycleGraph s).generalPositionNumber := hgp.ncard_le_generalPositionNumber

private lemma four_le_generalPositionNumber_of_s_eq_three {r : ℕ} (hr : 3 ≤ r) :
    4 ≤ (pathGraph r □ cycleGraph 3).generalPositionNumber := by
  have hr0 : 0 < r := by omega
  let u₀ : Fin r × Fin 3 := (⟨0, by omega⟩, 1)
  let u₁ : Fin r × Fin 3 := (⟨1, by omega⟩, 0)
  let u₂ : Fin r × Fin 3 := (⟨1, by omega⟩, 2)
  let u₃ : Fin r × Fin 3 := (⟨2, by omega⟩, 1)
  let S : Set (Fin r × Fin 3) := {u₀, u₁, u₂, u₃}
  have hne01 : u₀ ≠ u₁ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin 3 ↦ p.1.val) h; dsimp [u₀, u₁] at this; omega
  have hne02 : u₀ ≠ u₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin 3 ↦ p.1.val) h; dsimp [u₀, u₂] at this; omega
  have hne03 : u₀ ≠ u₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin 3 ↦ p.1.val) h; dsimp [u₀, u₃] at this; omega
  have hne12 : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin 3 ↦ p.2.val) h; dsimp [u₁, u₂] at this; omega
  have hne13 : u₁ ≠ u₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin 3 ↦ p.1.val) h; dsimp [u₁, u₃] at this; omega
  have hne23 : u₂ ≠ u₃ := fun h ↦ by
    have := congrArg (fun p : Fin r × Fin 3 ↦ p.1.val) h; dsimp [u₂, u₃] at this; omega
  have hcard : S.ncard = 4 := by
    dsimp [S]
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02, hne03]),
      Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
      Set.ncard_pair hne23]
  have hgp : (pathGraph r □ cycleGraph 3).IsGeneralPositionSet S := by
    have hconn := connected_pathGraph_boxProd_cycleGraph hr0 (by decide : 0 < 3)
    rw [hconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    intro a b c ha hb hc hab hac hbc
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | (rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 (by decide),
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 (by decide),
          dist_pathGraph_boxProd_cycleGraph_natAbs hr0 (by decide)];
          dsimp [u₀, u₁, u₂, u₃]; omega)
  exact calc 4 = S.ncard := hcard.symm
    _ ≤ (pathGraph r □ cycleGraph 3).generalPositionNumber := hgp.ncard_le_generalPositionNumber

/-- **Theorem `thm:cylinders`, base case `(2, 3)`** (`main.tex:266, 275`):
`gp(P_2 □ C_3) = 3`. -/
theorem thm_cylinders_two_three :
    (pathGraph 2 □ cycleGraph 3).generalPositionNumber = 3 := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ :=
      (pathGraph 2 □ cycleGraph 3).exists_isGeneralPositionSet_ncard_eq
    rw [← hcard]
    by_contra hgt
    have h4 : 4 ≤ S.ncard := by omega
    have hrow := lem_general_ii (by decide : 2 ≤ 2) (by decide : 3 ≤ 3) hS h4
    let S0 : Set (Fin 2 × Fin 3) := S ∩ {p | p.1 = 0}
    let S1 : Set (Fin 2 × Fin 3) := S ∩ {p | p.1 = 1}
    have hsum : S.ncard ≤ S0.ncard + S1.ncard := by
      have hsub : S ⊆ S0 ∪ S1 := fun p hp ↦ by
        rcases p with ⟨i, j⟩
        fin_cases i
        · exact Or.inl ⟨hp, rfl⟩
        · exact Or.inr ⟨hp, rfl⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h0_eq : S0.ncard = 2 := by
      have h0 := hrow 0; have h1 := hrow 1; change S0.ncard ≤ 2 at h0; change S1.ncard ≤ 2 at h1
      omega
    have h1_eq : S1.ncard = 2 := by
      have h0 := hrow 0; have h1 := hrow 1; change S0.ncard ≤ 2 at h0; change S1.ncard ≤ 2 at h1
      omega
    obtain ⟨g0, hg0inj, hg0mem⟩ :=
      exists_inj_fin_of_le_ncard (Set.toFinite S0) (le_of_eq h0_eq.symm)
    obtain ⟨g1, hg1inj, hg1mem⟩ :=
      exists_inj_fin_of_le_ncard (Set.toFinite S1) (le_of_eq h1_eq.symm)
    let A : Finset (Fin 3) := {(g0 0).2, (g0 1).2}
    let B : Finset (Fin 3) := {(g1 0).2, (g1 1).2}
    have h0ne : (g0 0).2 ≠ (g0 1).2 := fun h ↦ by
      have hfst : (g0 0).1 = (g0 1).1 := (hg0mem 0).2.trans (hg0mem 1).2.symm
      exact absurd (hg0inj (Prod.ext hfst h)) (by decide)
    have h1ne : (g1 0).2 ≠ (g1 1).2 := fun h ↦ by
      have hfst : (g1 0).1 = (g1 1).1 := (hg1mem 0).2.trans (hg1mem 1).2.symm
      exact absurd (hg1inj (Prod.ext hfst h)) (by decide)
    have hA_card : A.card = 2 := Finset.card_pair h0ne
    have hB_card : B.card = 2 := Finset.card_pair h1ne
    have hAB_pos : 0 < (A ∩ B).card := by
      have h1 := Finset.card_inter_add_card_union A B
      have h2 : (A ∪ B).card ≤ 3 := by simpa using Finset.card_le_univ (A ∪ B)
      omega
    obtain ⟨y, hyAB⟩ := Finset.card_pos.mp hAB_pos
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hyAB
    have hx_ex : ∃ x ∈ A, x ≠ y := by
      by_cases h : (g0 0).2 = y
      · exact ⟨(g0 1).2, by simp [A], fun h' ↦ h0ne (h.trans h'.symm)⟩
      · exact ⟨(g0 0).2, by simp [A], h⟩
    obtain ⟨x, hxA, hxy⟩ := hx_ex
    have h0_mem : ∀ k : Fin 2, ((0 : Fin 2), (g0 k).2) ∈ S := fun k ↦ by
      have hk := hg0mem k
      rw [← hk.2]
      exact hk.1
    have h1_mem : ∀ k : Fin 2, ((1 : Fin 2), (g1 k).2) ∈ S := fun k ↦ by
      have hk := hg1mem k
      rw [← hk.2]
      exact hk.1
    have h0x_mem : ((0 : Fin 2), x) ∈ S := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl <;> exact h0_mem _
    have h0y_mem : ((0 : Fin 2), y) ∈ S := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hyA
      rcases hyA with rfl | rfl <;> exact h0_mem _
    have h1y_mem : ((1 : Fin 2), y) ∈ S := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hyB
      rcases hyB with rfl | rfl <;> exact h1_mem _
    apply not_gp_of_dist_eq (by decide) (by decide) hS h0x_mem h0y_mem h1y_mem
      (fun h ↦ hxy (congrArg Prod.snd h).symm)
      (fun h ↦ by have h1 := congrArg Prod.fst h; simp at h1)
    rw [dist_pathGraph_boxProd_cycleGraph (by decide) (by decide),
      dist_pathGraph_boxProd_cycleGraph (by decide) (by decide),
      dist_pathGraph_boxProd_cycleGraph (by decide) (by decide)]
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
  · let S : Set (Fin 2 × Fin 3) := {((0 : Fin 2), (0 : Fin 3)), (1, 1), (1, 2)}
    have hcard : S.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    have hgp : (pathGraph 2 □ cycleGraph 3).IsGeneralPositionSet S := by
      have hconn := connected_pathGraph_boxProd_cycleGraph (by decide : 0 < 2) (by decide : 0 < 3)
      rw [hconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
      intro a b c ha hb hc hab hac hbc
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (rw [dist_pathGraph_boxProd_cycleGraph (by decide) (by decide),
            dist_pathGraph_boxProd_cycleGraph (by decide) (by decide),
            dist_pathGraph_boxProd_cycleGraph (by decide) (by decide)]; decide)
    exact calc 3 = S.ncard := hcard.symm
      _ ≤ (pathGraph 2 □ cycleGraph 3).generalPositionNumber := hgp.ncard_le_generalPositionNumber

/-- **Theorem `thm:cylinders`, short cylinders** (`main.tex:268, 277-278`):
for `2 ≤ r ≤ 4` and `3 ≤ s` with `(r, s) ≠ (2, 3)`, `gp(P_r □ C_s) = 4`. -/
theorem thm_cylinders_small_r {r s : ℕ} (hr : 2 ≤ r) (hr4 : r ≤ 4) (hs : 3 ≤ s)
    (hne : ¬(r = 2 ∧ s = 3)) : (pathGraph r □ cycleGraph s).generalPositionNumber = 4 := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ :=
      (pathGraph r □ cycleGraph s).exists_isGeneralPositionSet_ncard_eq
    rw [← hcard]
    by_contra hgt
    have h5 : 5 ≤ S.ncard := by omega
    have hle2 := lem_general_ii hr hs hS (by omega : 4 ≤ S.ncard)
    have hle1 : ∀ i : Fin r, (S ∩ {p : Fin r × Fin s | p.1 = i}).ncard ≤ 1 := fun i ↦ by
      have h2 := hle2 i
      by_contra hgt1
      have h2eq : (S ∩ {p : Fin r × Fin s | p.1 = i}).ncard = 2 := by omega
      have h4 := lem_general_iii hr hs hS ⟨i, h2eq⟩
      omega
    let Sf : Finset (Fin r × Fin s) := (Set.toFinite S).toFinset
    have hSf_sub : Sf ⊆ Finset.univ.biUnion fun i : Fin r ↦ Sf.filter fun p ↦ p.1 = i :=
      fun p hp ↦ Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hfib_le : ∀ i : Fin r, (Sf.filter fun p ↦ p.1 = i).card ≤ 1 := fun i ↦ by
      have hcoe : ((Sf.filter fun p ↦ p.1 = i : Finset (Fin r × Fin s)) :
          Set (Fin r × Fin s)) = S ∩ {p | p.1 = i} := by
        ext p; simp [Sf]
      rw [← Set.ncard_coe_finset, hcoe]
      exact hle1 i
    have hsum_le : S.ncard ≤ r := by
      rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)]
      calc Sf.card ≤ (Finset.univ.biUnion fun i : Fin r ↦ Sf.filter fun p ↦ p.1 = i).card :=
            Finset.card_le_card hSf_sub
        _ ≤ ∑ i : Fin r, (Sf.filter fun p ↦ p.1 = i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hfib_le i
        _ = r := by simp
    omega
  · rcases eq_or_lt_of_le hs with rfl | hs4
    · exact four_le_generalPositionNumber_of_s_eq_three (by omega)
    · exact four_le_generalPositionNumber_of_four_le hr hs4

/-- **Theorem `thm:cylinders`, octagonal cylinders** (`main.tex:268, 282`):
for `r ≥ 5`, `gp(P_r □ C_8) = 4`. -/
theorem thm_cylinders_eight {r : ℕ} (hr : 5 ≤ r) :
    (pathGraph r □ cycleGraph 8).generalPositionNumber = 4 := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ :=
      (pathGraph r □ cycleGraph 8).exists_isGeneralPositionSet_ncard_eq
    rw [← hcard]
    exact ncard_le_four_of_s_in_three_four_six_eight (by omega) (Or.inr (Or.inr (Or.inr rfl))) hS
  · exact four_le_generalPositionNumber_of_four_le (by omega) (by decide)

private lemma five_le_generalPositionNumber_of_seven {r : ℕ} (hr : 5 ≤ r) :
    5 ≤ (pathGraph r □ cycleGraph 7).generalPositionNumber := by
  have hr0 : 0 < r := by omega
  let u : Fin 5 → Fin r × Fin 7 := fun i ↦
    (⟨(cylSevenVec i).1.val, by omega⟩, (cylSevenVec i).2)
  have hfst : ∀ i : Fin 5, (u i).1.val = i.val := by
    rintro ⟨i, hi⟩
    interval_cases i <;> rfl
  have huinj : Function.Injective u := fun a b h ↦ by
    apply Fin.ext
    rw [← hfst a, ← hfst b]
    exact congrArg (fun p : Fin r × Fin 7 ↦ p.1.val) h
  let S : Set (Fin r × Fin 7) := Set.range u
  have hcard : S.ncard = 5 := by
    dsimp only [S]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ huinj, Set.ncard_univ, Nat.card_fin]
  have hdist_eq : ∀ i j : Fin 5,
      (pathGraph r □ cycleGraph 7).dist (u i) (u j) =
        cylDistSeven (cylSevenVec i) (cylSevenVec j) := fun i j ↦ by
    rw [dist_pathGraph_boxProd_cycleGraph hr0 (by decide)]
    rfl
  have hgp : (pathGraph r □ cycleGraph 7).IsGeneralPositionSet S := by
    have hconn := connected_pathGraph_boxProd_cycleGraph hr0 (by decide : 0 < 7)
    rw [hconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ hij hik hjk
    have hij' : i ≠ j := fun h ↦ hij (congrArg u h)
    have hik' : i ≠ k := fun h ↦ hik (congrArg u h)
    have hjk' : j ≠ k := fun h ↦ hjk (congrArg u h)
    rw [hdist_eq i j, hdist_eq i k, hdist_eq k j]
    exact cylSeven_gp_dec i j k hij' hik' hjk'
  exact calc 5 = S.ncard := hcard.symm
    _ ≤ (pathGraph r □ cycleGraph 7).generalPositionNumber := hgp.ncard_le_generalPositionNumber

private lemma five_le_generalPositionNumber_of_nine_le {r s : ℕ} (hr : 5 ≤ r) (hs : 9 ≤ s) :
    5 ≤ (pathGraph r □ cycleGraph s).generalPositionNumber := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  let u := cylNineVec r s hr hs
  have hfst : ∀ i : Fin 5, (u i).1.val = i.val := by
    rintro ⟨i, hi⟩
    interval_cases i <;> simp [u, cylNineVec]
  have huinj : Function.Injective u := fun a b h ↦ by
    apply Fin.ext
    rw [← hfst a, ← hfst b]
    exact congrArg (fun p : Fin r × Fin s ↦ p.1.val) h
  let S : Set (Fin r × Fin s) := Set.range u
  have hcard : S.ncard = 5 := by
    dsimp only [S]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ huinj, Set.ncard_univ, Nat.card_fin]
  have hdist_eq : ∀ i j : Fin 5,
      (pathGraph r □ cycleGraph s).dist (u i) (u j) = cylNineDist s i j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [dist_pathGraph_boxProd_cycleGraph_natAbs hr0 hs0]
    interval_cases i <;> interval_cases j <;> simp [u, cylNineVec, cylNineDist] <;> omega
  have hgp : (pathGraph r □ cycleGraph s).IsGeneralPositionSet S := by
    have hconn := connected_pathGraph_boxProd_cycleGraph hr0 hs0
    rw [hconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ hij hik hjk
    have hij' : i ≠ j := fun h ↦ hij (congrArg u h)
    have hik' : i ≠ k := fun h ↦ hik (congrArg u h)
    have hjk' : j ≠ k := fun h ↦ hjk (congrArg u h)
    rw [hdist_eq i j, hdist_eq i k, hdist_eq k j]
    exact cylNineDist_lt hs hij' hik' hjk'
  exact calc 5 = S.ncard := hcard.symm
    _ ≤ (pathGraph r □ cycleGraph s).generalPositionNumber := hgp.ncard_le_generalPositionNumber

/-- **Theorem `thm:cylinders`, large cylinders** (`main.tex:267, 280, 284-954`):
for `r ≥ 5` and `s = 7` or `s ≥ 9`, `gp(P_r □ C_s) = 5`. -/
theorem thm_cylinders_large {r s : ℕ} (hr : 5 ≤ r) (hs : s = 7 ∨ 9 ≤ s) :
    (pathGraph r □ cycleGraph s).generalPositionNumber = 5 := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ :=
      (pathGraph r □ cycleGraph s).exists_isGeneralPositionSet_ncard_eq
    rw [← hcard]
    exact ncard_le_five_of_isGeneralPositionSet_pathGraph_boxProd_cycleGraph
      (by omega) (by omega) hS
  · rcases hs with rfl | hs9
    · exact five_le_generalPositionNumber_of_seven hr
    · exact five_le_generalPositionNumber_of_nine_le hr hs9

/-- **Theorem `thm:cylinders`** (`main.tex:260-272`):
for all `r ≥ 2` and `s ≥ 3`,
`gp(P_r □ C_s) = 3` if `(r, s) = (2, 3)`, `5` if `r ≥ 5` and `(s = 7 ∨ s ≥ 9)`, and `4`
otherwise. -/
theorem thm_cylinders {r s : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ s) :
    (pathGraph r □ cycleGraph s).generalPositionNumber =
      if r = 2 ∧ s = 3 then 3
      else if 5 ≤ r ∧ (s = 7 ∨ 9 ≤ s) then 5
      else 4 := by
  by_cases h23 : r = 2 ∧ s = 3
  · rcases h23 with ⟨rfl, rfl⟩
    simpa using thm_cylinders_two_three
  · simp only [h23, ↓reduceIte]
    by_cases h5L : 5 ≤ r ∧ (s = 7 ∨ 9 ≤ s)
    · simp only [h5L]
      exact thm_cylinders_large h5L.1 h5L.2
    · simp only [h5L, ↓reduceIte]
      rcases le_or_gt r 4 with hr4 | hr5
      · exact thm_cylinders_small_r hr hr4 hs h23
      · have hs_cases : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 8 := by omega
        apply le_antisymm
        · obtain ⟨S, hS, hcard⟩ :=
            (pathGraph r □ cycleGraph s).exists_isGeneralPositionSet_ncard_eq
          rw [← hcard]
          rcases hs_cases with rfl | rfl | rfl | rfl | rfl
          · exact ncard_le_four_of_s_in_three_four_six_eight (by omega) (Or.inl rfl) hS
          · exact ncard_le_four_of_s_in_three_four_six_eight (by omega) (Or.inr (Or.inl rfl)) hS
          · exact ncard_le_four_of_s_eq_five (by omega) hS
          · exact ncard_le_four_of_s_in_three_four_six_eight (by omega)
              (Or.inr (Or.inr (Or.inl rfl))) hS
          · exact ncard_le_four_of_s_in_three_four_six_eight (by omega)
              (Or.inr (Or.inr (Or.inr rfl))) hS
        · rcases hs_cases with rfl | rfl | rfl | rfl | rfl
          · exact four_le_generalPositionNumber_of_s_eq_three (by omega)
          · exact four_le_generalPositionNumber_of_four_le (by omega) (by decide)
          · exact four_le_generalPositionNumber_of_four_le (by omega) (by decide)
          · exact four_le_generalPositionNumber_of_four_le (by omega) (by decide)
          · exact four_le_generalPositionNumber_of_four_le (by omega) (by decide)

end TheoremCylinders

/-! ### 3. Erratum 2: Case 3 `B_1 ∪ B_2 ∪ B_3 ∪ B_4` Counterexample (`main.tex:938-944`) -/

section ErratumTwo

/-- First isometric grid half `A_1 = V(P_r) × [⌈s/2⌉]_0` of `P_r □ C_s` (`main.tex:298`). -/
@[expose] def case3A1 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | p.2.val < (s + 1) / 2}

/-- Definitional expansion of `case3A1`. -/
lemma case3A1_def (r s : ℕ) :
    case3A1 r s = {p : Fin r × Fin s | p.2.val < (s + 1) / 2} :=
  rfl

/-- Membership characterization for `case3A1`. -/
@[simp, grind =]
theorem mem_case3A1_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ case3A1 r s ↔ p.2.val < (s + 1) / 2 :=
  Iff.rfl

/-- Complementary grid half `A_2 = V(P_r) × ([s]_0 - [⌈s/2⌉]_0)` of `P_r □ C_s` (`main.tex:298`). -/
@[expose] def case3A2 (r s : ℕ) : Set (Fin r × Fin s) :=
  {p | (s + 1) / 2 ≤ p.2.val}

/-- Definitional expansion of `case3A2`. -/
lemma case3A2_def (r s : ℕ) :
    case3A2 r s = {p : Fin r × Fin s | (s + 1) / 2 ≤ p.2.val} :=
  rfl

/-- Membership characterization for `case3A2`. -/
@[simp, grind =]
theorem mem_case3A2_iff {r s : ℕ} {p : Fin r × Fin s} :
    p ∈ case3A2 r s ↔ (s + 1) / 2 ≤ p.2.val :=
  Iff.rfl

/-- Case 3 region `B_1 = {a'+1, ..., c'-1} × {s_d + 1, ..., b + s_d}` (`main.tex:940`). -/
@[expose] def case3B1 (r s a' c' b : ℕ) : Set (Fin r × Fin s) :=
  {p | a' + 1 ≤ p.1.val ∧ p.1.val + 1 ≤ c' ∧ s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ b + s / 2}

/-- Definitional expansion of `case3B1`. -/
lemma case3B1_def (r s a' c' b : ℕ) :
    case3B1 r s a' c' b =
      {p : Fin r × Fin s |
        a' + 1 ≤ p.1.val ∧ p.1.val + 1 ≤ c' ∧ s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ b + s / 2} :=
  rfl

/-- Membership characterization for `case3B1`. -/
@[simp, grind =]
theorem mem_case3B1_iff {r s a' c' b : ℕ} {p : Fin r × Fin s} :
    p ∈ case3B1 r s a' c' b ↔
      a' + 1 ≤ p.1.val ∧ p.1.val + 1 ≤ c' ∧ s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ b + s / 2 :=
  Iff.rfl

/-- Case 3 region `B_2 = {a'+1, ..., c'-1} × {b + s_d + 1, ..., a + s_d}` (`main.tex:941`). -/
@[expose] def case3B2 (r s a' c' a b : ℕ) : Set (Fin r × Fin s) :=
  {p | a' + 1 ≤ p.1.val ∧ p.1.val + 1 ≤ c' ∧ b + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ a + s / 2}

/-- Definitional expansion of `case3B2`. -/
lemma case3B2_def (r s a' c' a b : ℕ) :
    case3B2 r s a' c' a b =
      {p : Fin r × Fin s |
        a' + 1 ≤ p.1.val ∧ p.1.val + 1 ≤ c' ∧ b + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ a + s / 2} :=
  rfl

/-- Membership characterization for `case3B2`. -/
@[simp, grind =]
theorem mem_case3B2_iff {r s a' c' a b : ℕ} {p : Fin r × Fin s} :
    p ∈ case3B2 r s a' c' a b ↔
      a' + 1 ≤ p.1.val ∧ p.1.val + 1 ≤ c' ∧ b + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ a + s / 2 :=
  Iff.rfl

/-- Case 3 region `B_3 = {0, ..., a'} × {b + s_d + 1, ..., a + s_d}` (`main.tex:942`). -/
@[expose] def case3B3 (r s a' a b : ℕ) : Set (Fin r × Fin s) :=
  {p | p.1.val ≤ a' ∧ b + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ a + s / 2}

/-- Definitional expansion of `case3B3`. -/
lemma case3B3_def (r s a' a b : ℕ) :
    case3B3 r s a' a b =
      {p : Fin r × Fin s | p.1.val ≤ a' ∧ b + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ a + s / 2} :=
  rfl

/-- Membership characterization for `case3B3`. -/
@[simp, grind =]
theorem mem_case3B3_iff {r s a' a b : ℕ} {p : Fin r × Fin s} :
    p ∈ case3B3 r s a' a b ↔ p.1.val ≤ a' ∧ b + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ a + s / 2 :=
  Iff.rfl

/-- Case 3 region `B_4 = {0, ..., a'} × {a + s_d + 1, ..., c + s_d}` (`main.tex:943`). -/
@[expose] def case3B4 (r s a' a c : ℕ) : Set (Fin r × Fin s) :=
  {p | p.1.val ≤ a' ∧ a + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ c + s / 2}

/-- Definitional expansion of `case3B4`. -/
lemma case3B4_def (r s a' a c : ℕ) :
    case3B4 r s a' a c =
      {p : Fin r × Fin s | p.1.val ≤ a' ∧ a + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ c + s / 2} :=
  rfl

/-- Membership characterization for `case3B4`. -/
@[simp, grind =]
theorem mem_case3B4_iff {r s a' a c : ℕ} {p : Fin r × Fin s} :
    p ∈ case3B4 r s a' a c ↔ p.1.val ≤ a' ∧ a + s / 2 + 1 ≤ p.2.val ∧ p.2.val ≤ c + s / 2 :=
  Iff.rfl

/-- **Erratum 2** (`main.tex:938-944`): in Case 3 (`|S_1| = 3`) on `P_5 □ C_9` with
`S_1 = {(0, 1), (2, 0), (3, 2)} ⊆ A_1` (`a' = 0, b' = 2, c' = 3, a = 1, b = 0, c = 2, s_d = 4`),
the vertex `(1, 6)` belongs to `A_2 \ F(S_1)` (indeed `S_1 ∪ {(1, 6)}` is in general position),
yet lies outside `B_1 ∪ B_2 ∪ B_3 ∪ B_4`, refuting `B_1 ∪ B_2 ∪ B_3 ∪ B_4 = A_2 - F(S_1)`. -/
theorem erratum_case3_B_counterexample :
    let S₁ : Set (Fin 5 × Fin 9) := {((0 : Fin 5), (1 : Fin 9)), (2, 0), (3, 2)}
    let x : Fin 5 × Fin 9 := (1, 6)
    S₁ ⊆ case3A1 5 9 ∧
      (pathGraph 5 □ cycleGraph 9).IsGeneralPositionSet S₁ ∧
      x ∈ case3A2 5 9 ∧
      x ∉ forbiddenArea (pathGraph 5 □ cycleGraph 9) S₁ ∧
      x ∉ case3B1 5 9 0 3 0 ∪ case3B2 5 9 0 3 1 0 ∪
        case3B3 5 9 0 1 0 ∪ case3B4 5 9 0 1 2 ∧
      case3B1 5 9 0 3 0 ∪ case3B2 5 9 0 3 1 0 ∪
        case3B3 5 9 0 1 0 ∪ case3B4 5 9 0 1 2 ≠
        case3A2 5 9 \ forbiddenArea (pathGraph 5 □ cycleGraph 9) S₁ := by
  dsimp only
  let S₁ : Set (Fin 5 × Fin 9) := {((0 : Fin 5), (1 : Fin 9)), (2, 0), (3, 2)}
  let x : Fin 5 × Fin 9 := (1, 6)
  have hgp_ins : (pathGraph 5 □ cycleGraph 9).IsGeneralPositionSet (insert x S₁) := by
    have hconn := connected_pathGraph_boxProd_cycleGraph (by decide : 0 < 5) (by decide : 0 < 9)
    rw [hconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    have hmem : ∀ p ∈ insert x S₁, ∃ i : Fin 4, cylErratumVec i = p := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    intro a b c ha hb hc hab hac hbc
    obtain ⟨i, rfl⟩ := hmem a ha
    obtain ⟨j, rfl⟩ := hmem b hb
    obtain ⟨k, rfl⟩ := hmem c hc
    have hij : i ≠ j := fun h ↦ hab (congrArg cylErratumVec h)
    have hik : i ≠ k := fun h ↦ hac (congrArg cylErratumVec h)
    have hjk : j ≠ k := fun h ↦ hbc (congrArg cylErratumVec h)
    rw [dist_pathGraph_boxProd_cycleGraph (by decide) (by decide),
      dist_pathGraph_boxProd_cycleGraph (by decide) (by decide),
      dist_pathGraph_boxProd_cycleGraph (by decide) (by decide)]
    exact cylErratum_gp_dec i j k hij hik hjk
  have hS₁_sub : S₁ ⊆ case3A1 5 9 := by
    rintro p (rfl | rfl | rfl) <;> simp
  have hS₁_gp : (pathGraph 5 □ cycleGraph 9).IsGeneralPositionSet S₁ :=
    hgp_ins.subset (Set.subset_insert x S₁)
  have hx_A2 : x ∈ case3A2 5 9 := by simp [x]
  have hx_nF : x ∉ forbiddenArea (pathGraph 5 □ cycleGraph 9) S₁ := by
    rw [mem_forbiddenArea_iff, not_and]
    intro _
    exact not_not.mpr hgp_ins
  have hx_nB : x ∉ case3B1 5 9 0 3 0 ∪ case3B2 5 9 0 3 1 0 ∪
      case3B3 5 9 0 1 0 ∪ case3B4 5 9 0 1 2 := by
    simp [x]
  refine ⟨hS₁_sub, hS₁_gp, hx_A2, hx_nF, hx_nB, fun heq ↦ ?_⟩
  have hx_rhs : x ∈ case3A2 5 9 \ forbiddenArea (pathGraph 5 □ cycleGraph 9) S₁ :=
    ⟨hx_A2, hx_nF⟩
  rw [← heq] at hx_rhs
  exact hx_nB hx_rhs

end ErratumTwo

end Papers.arxiv_1907_04535
