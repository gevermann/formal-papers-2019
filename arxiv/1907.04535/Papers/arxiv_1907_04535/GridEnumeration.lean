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

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Section 2: Enumeration of General Position Sets in Grids

This module formalizes Section 2 (`main.tex:139-196`) of `arXiv:1907.04535`, defining the
`gp`-set count `gpSetCount`, establishing the exact enumeration theorem `thm:grids-enumerate` for
finite grid graphs `P_r □ P_s` (`r, s ≥ 2`), and exhibiting the Erratum 1 counterexample to the
paper's `r, s ≥ 3` formula at `r = 4, s = 4` together with an omitted Case-3 witness.

## Main declarations

- **Definition and basic API**: `Papers.arxiv_1907_04535.gpSetCount`,
  `Papers.arxiv_1907_04535.gpSetCount_def`,
  `Papers.arxiv_1907_04535.gpSetCount_eq_card_filter`,
  `Papers.arxiv_1907_04535.Iso.gpSetCount_eq`.
- **Divisibility lemmas**: `Papers.arxiv_1907_04535.three_dvd_mul_sub_one_mul_sub_two`,
  `Papers.arxiv_1907_04535.twelve_dvd_mul_sub_one_sq_mul_sub_two`,
  `Papers.arxiv_1907_04535.dvd_144_grid_enumeration_num`.
- **Grid enumeration (`thm:grids-enumerate`)**:
  `Papers.arxiv_1907_04535.thm_grids_enumerate_two_two`,
  `Papers.arxiv_1907_04535.thm_grids_enumerate_two`,
  `Papers.arxiv_1907_04535.thm_grids_enumerate`,
  `Papers.arxiv_1907_04535.thm_grids_enumerate_three`.
- **Erratum 1 disproof (`main.tex:155`)**:
  `Papers.arxiv_1907_04535.paperGridFormula`,
  `Papers.arxiv_1907_04535.paperGridFormula_def`,
  `Papers.arxiv_1907_04535.erratum_grid_four_four_count`,
  `Papers.arxiv_1907_04535.erratum_paper_formula_four_four`,
  `Papers.arxiv_1907_04535.erratum_paper_formula_ne_four_four`,
  `Papers.arxiv_1907_04535.omittedCaseThreeSet`,
  `Papers.arxiv_1907_04535.omittedCaseThreeSet_def`,
  `Papers.arxiv_1907_04535.omittedCaseThreeSet_isGeneralPositionSet`,
  `Papers.arxiv_1907_04535.omittedCaseThreeSet_ncard`,
  `Papers.arxiv_1907_04535.omittedCaseThreeSet_image_snd_card`,
  `Papers.arxiv_1907_04535.omittedCaseThreeSet_image_fst_card`.

## Source correspondence

-  (`main.tex:145-195`): `thm_grids_enumerate_two_two`,
  `thm_grids_enumerate_two`, `thm_grids_enumerate` (repaired formula), `thm_grids_enumerate_three`.

## Formalization Notes

- Erratum 1 (`main.tex:155, 166-189`): the proof of  omitted
  Case 3 (`|p_{P_r}(X)| = 4`, `|p_{P_s}(X)| = 3`), yielding `28` instead of `36` at `r = 4, s = 4`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Definition and Basic API for `gpSetCount` -/

section Definition

/-- The number of `gp`-sets (general position sets of maximum cardinality
`G.generalPositionNumber`) in a graph `G`, denoted `#gp(G)` in `arXiv:1907.04535`. -/
@[expose] noncomputable def gpSetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  ({S : Set V | G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber}).ncard

/-- Definitional expansion of `gpSetCount`. -/
lemma gpSetCount_def {V : Type*} (G : SimpleGraph V) :
    gpSetCount G =
      ({S : Set V | G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber}).ncard :=
  rfl

/-- On a finite vertex type, `gpSetCount G` equals the number of `Finset` subsets of `V` that are
general position sets of cardinality `G.generalPositionNumber`. -/
theorem gpSetCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦
      G.IsGeneralPositionSet (S : Set V) ∧ S.card = G.generalPositionNumber] :
    gpSetCount G =
      ((Finset.univ : Finset (Finset V)).filter fun S : Finset V ↦
        G.IsGeneralPositionSet (S : Set V) ∧ S.card = G.generalPositionNumber).card := by
  classical
  rw [gpSetCount_def]
  let F : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun S : Finset V ↦
      G.IsGeneralPositionSet (S : Set V) ∧ S.card = G.generalPositionNumber
  have himg :
      (fun S : Finset V ↦ (S : Set V)) '' (F : Set (Finset V)) =
        {S : Set V | G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber} := by
    ext S
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨T, ⟨hgp, hcard⟩, rfl⟩
      exact ⟨hgp, by rw [Set.ncard_coe_finset, hcard]⟩
    · rintro ⟨hgp, hcard⟩
      refine ⟨(Set.toFinite S).toFinset, ⟨by simpa using hgp, ?_⟩, (Set.toFinite S).coe_toFinset⟩
      rw [← Set.ncard_eq_toFinset_card S (Set.toFinite S), hcard]
  rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- Graph isomorphisms preserve `gpSetCount`. -/
theorem Iso.gpSetCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : gpSetCount G = gpSetCount H := by
  rw [gpSetCount_def, gpSetCount_def]
  let f : Set V → Set W := fun S ↦ e '' S
  have hfinj : Function.Injective f := fun S₁ S₂ h ↦ by
    ext v
    have hv := congrArg (e v ∈ ·) h
    simpa [f, e.injective.mem_set_image] using hv
  have himg :
      f '' {S : Set V | G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber} =
        {T : Set W | H.IsGeneralPositionSet T ∧ T.ncard = H.generalPositionNumber} := by
    ext T
    simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨S, ⟨hS, hcard⟩, rfl⟩
      exact ⟨e.isGeneralPositionSet_image_iff.mpr hS,
        by rw [Set.ncard_image_of_injective _ e.injective, hcard, e.generalPositionNumber_eq]⟩
    · rintro ⟨hT, hcard⟩
      refine ⟨e.symm '' T, ⟨e.symm.isGeneralPositionSet_image_iff.mpr hT, ?_⟩, ?_⟩
      · rw [Set.ncard_image_of_injective _ e.symm.injective, hcard, e.generalPositionNumber_eq]
      · ext w
        simp [e.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ hfinj]

end Definition

/-! ### 2. Grid Distance, Order-Embedding, and Arithmetic Helpers -/

section Helpers

private lemma connected_pathGraph_boxProd {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (pathGraph r □ pathGraph s).Connected :=
  (connected_pathGraph.mpr hr.ne').boxProd (connected_pathGraph.mpr hs.ne')

private lemma dist_pathGraph_boxProd {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x y : Fin r × Fin s) :
    (pathGraph r □ pathGraph s).dist x y =
      Int.natAbs ((x.1.val : ℤ) - y.1.val) + Int.natAbs ((x.2.val : ℤ) - y.2.val) := by
  rw [(connected_pathGraph.mpr hr.ne').dist_boxProd_eq (connected_pathGraph.mpr hs.ne') x y,
    dist_pathGraph, dist_pathGraph]

private lemma not_mem_middle_of_between {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Fin r × Fin s)} (hS : (pathGraph r □ pathGraph s).IsGeneralPositionSet S)
    {u x v : Fin r × Fin s} (hu : u ∈ S) (hx : x ∈ S) (hv : v ∈ S)
    (hxu : x ≠ u) (hxv : x ≠ v)
    (h1 : (u.1.val ≤ x.1.val ∧ x.1.val ≤ v.1.val) ∨
      (v.1.val ≤ x.1.val ∧ x.1.val ≤ u.1.val))
    (h2 : (u.2.val ≤ x.2.val ∧ x.2.val ≤ v.2.val) ∨
      (v.2.val ≤ x.2.val ∧ x.2.val ≤ u.2.val)) : False := by
  have hgp :=
    (connected_pathGraph_boxProd hr hs).preconnected.isGeneralPositionSet_iff_dist_ne.mp hS
      hu hv hx hxu hxv
  rw [dist_pathGraph_boxProd hr hs u v, dist_pathGraph_boxProd hr hs u x,
    dist_pathGraph_boxProd hr hs x v] at hgp
  apply hgp
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega

private lemma strictMono_eq_of_range_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  ext i
  suffices h : ∀ n (hn : n < k), f ⟨n, hn⟩ = g ⟨n, hn⟩ from h i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases lt_trichotomy (f ⟨n, hn⟩) (g ⟨n, hn⟩) with hlt | heq | hgt
    · obtain ⟨j, hj⟩ := hrange ▸ Set.mem_range_self (⟨n, hn⟩ : Fin k)
      have hjlt : j < ⟨n, hn⟩ := hg.lt_iff_lt.mp (hj ▸ hlt)
      have heq_j : f j = g j := ih j.val hjlt j.isLt
      exact absurd (hf.injective (hj.symm.trans heq_j.symm)) (ne_of_lt hjlt).symm
    · exact heq
    · obtain ⟨j, hj⟩ := hrange.symm ▸ Set.mem_range_self (⟨n, hn⟩ : Fin k)
      have hjlt : j < ⟨n, hn⟩ := hf.lt_iff_lt.mp (hj ▸ hgt)
      have heq_j : f j = g j := ih j.val hjlt j.isLt
      exact absurd (hg.injective (hj.symm.trans heq_j)) (ne_of_lt hjlt).symm

private lemma orderEmbOfFin_eq_of_strictMono {α : Type*} [LinearOrder α] {k : ℕ}
    (T : Finset α) (hT : T.card = k) {g : Fin k → α} (hg : StrictMono g)
    (hmem : ∀ i, g i ∈ T) : (T.orderEmbOfFin hT : Fin k → α) = g := by
  have himg : Finset.univ.image g = T := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hmem i
    · rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin, hT]
  have hrange : Set.range (T.orderEmbOfFin hT) = Set.range g := by
    rw [Finset.range_orderEmbOfFin, ← himg]
    ext y
    simp
  exact strictMono_eq_of_range_eq (T.orderEmbOfFin hT).strictMono hg hrange

private lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]
    cases n with
    | zero => decide
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_three_mul_six (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, add_mul, ih, show 6 = 2 * 3 by rfl, ← mul_assoc, choose_two_mul_two]
    rcases Nat.lt_or_ge n 2 with hlt | h2
    · rcases n with _ | _ | _ <;> first | decide | omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [show 2 + k + 1 - 1 = k + 2 by omega, show 2 + k + 1 - 2 = k + 1 by omega,
        show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega]
      ring

private lemma choose_four_mul_24 (n : ℕ) :
    n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, add_mul, ih, show 24 = 6 * 4 by rfl, ← mul_assoc,
      choose_three_mul_six]
    rcases Nat.lt_or_ge n 3 with hlt | h3
    · rcases n with _ | _ | _ | _ <;> first | decide | omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [show 3 + k + 1 - 1 = k + 3 by omega, show 3 + k + 1 - 2 = k + 2 by omega,
        show 3 + k + 1 - 3 = k + 1 by omega, show 3 + k - 1 = k + 2 by omega,
        show 3 + k - 2 = k + 1 by omega, show 3 + k - 3 = k by omega]
      ring

private lemma twelve_mul_choose_three_add_two_choose_four (n : ℕ) :
    12 * (n.choose 3 + 2 * n.choose 4) = n * (n - 1) ^ 2 * (n - 2) := by
  have h1 : 12 * (n.choose 3 + 2 * n.choose 4) = 2 * (n.choose 3 * 6) + n.choose 4 * 24 := by
    ring
  rw [h1, choose_three_mul_six, choose_four_mul_24]
  rcases Nat.lt_or_ge n 3 with hlt | h3
  · rcases n with _ | _ | _ | _ <;> first | rfl | omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega,
      show 3 + k - 3 = k by omega]
    ring

end Helpers

/-! ### 3. Divisibility Lemmas for Grid Enumeration Formulas -/

section Divisibility

/-- For every `s : ℕ`, `3` divides `s * (s - 1) * (s - 2)`. -/
theorem three_dvd_mul_sub_one_mul_sub_two (s : ℕ) : 3 ∣ s * (s - 1) * (s - 2) := by
  refine ⟨2 * s.choose 3, ?_⟩
  rw [← choose_three_mul_six]
  ring

/-- For every `n : ℕ`, `12` divides `n * (n - 1) ^ 2 * (n - 2)`. -/
theorem twelve_dvd_mul_sub_one_sq_mul_sub_two (n : ℕ) : 12 ∣ n * (n - 1) ^ 2 * (n - 2) :=
  ⟨n.choose 3 + 2 * n.choose 4, (twelve_mul_choose_three_add_two_choose_four n).symm⟩

/-- For all `r s : ℕ`, `144` divides `r * (r - 1) ^ 2 * (r - 2) * s * (s - 1) ^ 2 * (s - 2)`. -/
theorem dvd_144_grid_enumeration_num (r s : ℕ) :
    144 ∣ r * (r - 1) ^ 2 * (r - 2) * s * (s - 1) ^ 2 * (s - 2) := by
  obtain ⟨a, ha⟩ := twelve_dvd_mul_sub_one_sq_mul_sub_two r
  obtain ⟨b, hb⟩ := twelve_dvd_mul_sub_one_sq_mul_sub_two s
  refine ⟨a * b, ?_⟩
  calc r * (r - 1) ^ 2 * (r - 2) * s * (s - 1) ^ 2 * (s - 2)
      = (r * (r - 1) ^ 2 * (r - 2)) * (s * (s - 1) ^ 2 * (s - 2)) := by ring
    _ = (12 * a) * (12 * b) := by rw [ha, hb]
    _ = 144 * (a * b) := by ring

end Divisibility

/-! ### 4. The `r = 2` Cases of `thm:grids-enumerate` -/

section CaseR2

/-- For `r = s = 2`, `gpSetCount (pathGraph 2 □ pathGraph 2) = 6`. -/
theorem thm_grids_enumerate_two_two : gpSetCount (pathGraph 2 □ pathGraph 2) = 6 := by
  classical
  have hgp : (pathGraph 2 □ pathGraph 2).generalPositionNumber = 2 :=
    generalPositionNumber_pathGraph_two_boxProd_two
  rw [gpSetCount_eq_card_filter, hgp]
  have hfilter :
      ((Finset.univ : Finset (Finset (Fin 2 × Fin 2))).filter fun S : Finset (Fin 2 × Fin 2) ↦
        (pathGraph 2 □ pathGraph 2).IsGeneralPositionSet (S : Set (Fin 2 × Fin 2)) ∧
          S.card = 2) =
        (Finset.univ : Finset (Fin 2 × Fin 2)).powersetCard 2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    refine ⟨fun ⟨_, hcard⟩ ↦ hcard, fun hcard ↦ ⟨?_, hcard⟩⟩
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hcard
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      (pathGraph 2 □ pathGraph 2).isGeneralPositionSet_pair u v
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  decide

private lemma isGeneralPositionSet_two_boxProd_of_lt {s : ℕ} (hs : 3 ≤ s) (b : Fin 2)
    {j i k : Fin s} (hji : j < i) (hik : i < k) :
    (pathGraph 2 □ pathGraph s).IsGeneralPositionSet
      ({(b, j), (1 - b, i), (b, k)} : Set (Fin 2 × Fin s)) := by
  have hs0 : 0 < s := by omega
  rw [(connected_pathGraph_boxProd (by decide) hs0).preconnected.isGeneralPositionSet_iff_dist_ne]
  intro u v x hu hv hx hxu hxv heq
  rw [dist_pathGraph_boxProd (by decide) hs0, dist_pathGraph_boxProd (by decide) hs0,
    dist_pathGraph_boxProd (by decide) hs0] at heq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hx
  have hjv : j.val < i.val := hji
  have hiv : i.val < k.val := hik
  fin_cases b <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;> simp_all <;> omega

private lemma isGeneralPositionSet_two_boxProd_iff {s : ℕ} (hs : 3 ≤ s)
    (S : Finset (Fin 2 × Fin s)) :
    ((pathGraph 2 □ pathGraph s).IsGeneralPositionSet (S : Set (Fin 2 × Fin s)) ∧ S.card = 3) ↔
      ∃ (b : Fin 2) (j i k : Fin s),
        j < i ∧ i < k ∧ S = {(b, j), (1 - b, i), (b, k)} := by
  have hs0 : 0 < s := by omega
  refine ⟨fun ⟨hgp, hcard⟩ ↦ ?_, ?_⟩
  · let S₀ := S.filter fun p : Fin 2 × Fin s ↦ p.1 = 0
    let S₁ := S.filter fun p : Fin 2 × Fin s ↦ p.1 = 1
    have hsplit : S = S₀ ∪ S₁ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁]
      refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases h0 : p.1 = 0
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr ⟨hp, Fin.ext (by have := p.1.isLt; omega)⟩
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro p hp₀ hp₁
      have h0 := (Finset.mem_filter.mp hp₀).2
      have h1 := (Finset.mem_filter.mp hp₁).2
      simp [h0] at h1
    have hsum : S₀.card + S₁.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hcard]
    have hrow_le : ∀ r : Fin 2, (S.filter fun p ↦ p.1 = r).card ≤ 2 := by
      intro r
      by_contra hlt
      have h3 : 3 ≤ (S.filter fun p ↦ p.1 = r).card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
      have hTimg : (T.image toLex).card = 3 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hTcard]
      let f := (T.image toLex).orderEmbOfFin hTimg
      let p : Fin 3 → Fin 2 × Fin s := fun t ↦ ofLex (f t)
      have hpmem : ∀ t, p t ∈ S := fun t ↦ by
        have hm := Finset.orderEmbOfFin_mem (T.image toLex) hTimg t
        rcases Finset.mem_image.mp hm with ⟨q, hqT, hq⟩
        have hqp : q = p t := by
          dsimp [p]
          rw [← hq, ofLex_toLex]
        exact hqp ▸ (Finset.mem_filter.mp (hTsub hqT)).1
      have hp1 : ∀ t, (p t).1 = r := fun t ↦ by
        have hm := Finset.orderEmbOfFin_mem (T.image toLex) hTimg t
        rcases Finset.mem_image.mp hm with ⟨q, hqT, hq⟩
        have hqp : q = p t := by
          dsimp [p]
          rw [← hq, ofLex_toLex]
        exact hqp ▸ (Finset.mem_filter.mp (hTsub hqT)).2
      have h01 : toLex (p 0) < toLex (p 1) := by
        simp [p, f.strictMono (by decide : (0 : Fin 3) < 1)]
      have h12 : toLex (p 1) < toLex (p 2) := by
        simp [p, f.strictMono (by decide : (1 : Fin 3) < 2)]
      rw [Prod.Lex.lt_iff] at h01 h12
      simp only [ofLex_toLex, hp1, lt_self_iff_false, true_and, false_or] at h01 h12
      have hne10 : p 1 ≠ p 0 := fun h ↦ by
        have := congrArg (fun q : Fin 2 × Fin s ↦ q.2) h
        omega
      have hne12 : p 1 ≠ p 2 := fun h ↦ by
        have := congrArg (fun q : Fin 2 × Fin s ↦ q.2) h
        omega
      exact not_mem_middle_of_between (by decide) hs0 hgp (hpmem 0) (hpmem 1) (hpmem 2)
        hne10 hne12 (Or.inl ⟨by simp [hp1], by simp [hp1]⟩)
        (Or.inl ⟨le_of_lt h01, le_of_lt h12⟩)
    have hS0_le : S₀.card ≤ 2 := hrow_le 0
    have hS1_le : S₁.card ≤ 2 := hrow_le 1
    have hpair_case :
        ∀ (b : Fin 2) (A B : Finset (Fin 2 × Fin s)),
          S = A ∪ B → (∀ p ∈ A, p.1 = b) → (∀ p ∈ B, p.1 = 1 - b) →
          A.card = 2 → B.card = 1 →
          ∃ (b' : Fin 2) (j i k : Fin s),
            j < i ∧ i < k ∧ S = {(b', j), (1 - b', i), (b', k)} := by
      intro b A B hAB hAb hBb hAcard hBcard
      obtain ⟨u, v, huv, hA⟩ := Finset.card_eq_two.mp hAcard
      obtain ⟨w, hB⟩ := Finset.card_eq_one.mp hBcard
      have huA : u ∈ A := hA ▸ Finset.mem_insert_self u {v}
      have hvA : v ∈ A := hA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hwB : w ∈ B := hB ▸ Finset.mem_singleton_self w
      have hu1 : u.1 = b := hAb u huA
      have hv1 : v.1 = b := hAb v hvA
      have hw1 : w.1 = 1 - b := hBb w hwB
      have hS_eq : S = {u, w, v} := by
        rw [hAB, hA, hB]
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have huS : u ∈ (S : Set (Fin 2 × Fin s)) := by simp [hS_eq]
      have hvS : v ∈ (S : Set (Fin 2 × Fin s)) := by simp [hS_eq]
      have hwS : w ∈ (S : Set (Fin 2 × Fin s)) := by simp [hS_eq]
      have huw : u ≠ w := fun h ↦ by
        have h' := congrArg Prod.fst h
        rw [hu1, hw1] at h'
        fin_cases b <;> exact absurd h' (by decide)
      have hvw : v ≠ w := fun h ↦ by
        have h' := congrArg Prod.fst h
        rw [hv1, hw1] at h'
        fin_cases b <;> exact absurd h' (by decide)
      have huv2 : u.2 ≠ v.2 := fun h ↦ huv (Prod.ext (hu1.trans hv1.symm) h)
      wlog hlt : u.2 < v.2 generalizing u v
      · have hlt' : v.2 < u.2 := lt_of_le_of_ne (not_lt.mp hlt) huv2.symm
        have hS_eq' : S = {v, w, u} := by
          rw [hS_eq]
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact this v u huv.symm (by rw [hA, Finset.pair_comm]) hvA huA hv1 hu1 hS_eq' hvS huS
          hvw huw huv2.symm hlt'
      have hu1_eq_v1 : u.1.val = v.1.val := by rw [hu1, hv1]
      have hwi : u.2 < w.2 ∧ w.2 < v.2 := by
        refine ⟨?_, ?_⟩
        · by_contra hle
          have hle' : w.2.val ≤ u.2.val := not_lt.mp hle
          have h1 : (w.1.val ≤ u.1.val ∧ u.1.val ≤ v.1.val) ∨
              (v.1.val ≤ u.1.val ∧ u.1.val ≤ w.1.val) := by
            rcases le_total w.1.val u.1.val with h | h
            · exact Or.inl ⟨h, le_of_eq hu1_eq_v1⟩
            · exact Or.inr ⟨le_of_eq hu1_eq_v1.symm, h⟩
          exact not_mem_middle_of_between (by decide) hs0 hgp hwS huS hvS huw huv h1
            (Or.inl ⟨hle', le_of_lt hlt⟩)
        · by_contra hle
          have hle' : v.2.val ≤ w.2.val := not_lt.mp hle
          have h1 : (u.1.val ≤ v.1.val ∧ v.1.val ≤ w.1.val) ∨
              (w.1.val ≤ v.1.val ∧ v.1.val ≤ u.1.val) := by
            rcases le_total v.1.val w.1.val with h | h
            · exact Or.inl ⟨le_of_eq hu1_eq_v1, h⟩
            · exact Or.inr ⟨h, le_of_eq hu1_eq_v1.symm⟩
          exact not_mem_middle_of_between (by decide) hs0 hgp huS hvS hwS huv.symm hvw h1
            (Or.inl ⟨le_of_lt hlt, hle'⟩)
      refine ⟨b, u.2, w.2, v.2, hwi.1, hwi.2, ?_⟩
      rw [hS_eq, show u = (b, u.2) from Prod.ext hu1 rfl,
        show w = (1 - b, w.2) from Prod.ext hw1 rfl,
        show v = (b, v.2) from Prod.ext hv1 rfl]
    rcases (by omega : (S₀.card = 2 ∧ S₁.card = 1) ∨ (S₀.card = 1 ∧ S₁.card = 2)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hpair_case 0 S₀ S₁ hsplit (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        (fun _ hp ↦ (Finset.mem_filter.mp hp).2) h0 h1
    · rw [Finset.union_comm] at hsplit
      exact hpair_case 1 S₁ S₀ hsplit (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        (fun _ hp ↦ by simpa using (Finset.mem_filter.mp hp).2) h1 h0
  · rintro ⟨b, j, i, k, hji, hik, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using
        isGeneralPositionSet_two_boxProd_of_lt hs b hji hik
    · have hb : b ≠ 1 - b := by fin_cases b <;> decide
      have h1 : ((b, j) : Fin 2 × Fin s) ≠ (1 - b, i) := fun h ↦ hb (congrArg Prod.fst h)
      have h2 : ((b, j) : Fin 2 × Fin s) ≠ (b, k) := fun h ↦
        (ne_of_lt (lt_trans hji hik)) (congrArg Prod.snd h)
      have h3 : ((1 - b, i) : Fin 2 × Fin s) ≠ (b, k) := fun h ↦
        hb.symm (congrArg Prod.fst h)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

/-- For `r = 2` and `3 ≤ s`, `gpSetCount (pathGraph 2 □ pathGraph s) = s * (s - 1) * (s - 2) /
3`. -/
theorem thm_grids_enumerate_two {s : ℕ} (hs : 3 ≤ s) :
    gpSetCount (pathGraph 2 □ pathGraph s) = s * (s - 1) * (s - 2) / 3 := by
  classical
  have hgp : (pathGraph 2 □ pathGraph s).generalPositionNumber = 3 :=
    generalPositionNumber_pathGraph_two_boxProd hs
  rw [gpSetCount_eq_card_filter, hgp]
  let src : Finset (Fin 2 × Finset (Fin s)) :=
    (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin s)).powersetCard 3
  let dst : Finset (Finset (Fin 2 × Fin s)) :=
    (Finset.univ : Finset (Finset (Fin 2 × Fin s))).filter fun S : Finset (Fin 2 × Fin s) ↦
      (pathGraph 2 □ pathGraph s).IsGeneralPositionSet (S : Set (Fin 2 × Fin s)) ∧ S.card = 3
  have hbij : src.card = dst.card := by
    refine Finset.card_bij
      (fun x hx ↦
        let T := x.2
        let hT : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).2).2
        let f := T.orderEmbOfFin hT
        {(x.1, f 0), (1 - x.1, f 1), (x.1, f 2)})
      ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dst]
      rw [isGeneralPositionSet_two_boxProd_iff hs]
      let hT : x.2.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).2).2
      let f := x.2.orderEmbOfFin hT
      exact ⟨x.1, f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), rfl⟩
    · rintro ⟨b₁, T₁⟩ hx₁ ⟨b₂, T₂⟩ hx₂ heq
      have hT₁ : T₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx₁).2).2
      have hT₂ : T₂.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx₂).2).2
      let f₁ := T₁.orderEmbOfFin hT₁
      let f₂ := T₂.orderEmbOfFin hT₂
      have heq' : ({(b₁, f₁ 0), (1 - b₁, f₁ 1), (b₁, f₁ 2)} : Finset (Fin 2 × Fin s)) =
          {(b₂, f₂ 0), (1 - b₂, f₂ 1), (b₂, f₂ 2)} := heq
      have himg : ({(b₁, f₁ 0), (1 - b₁, f₁ 1), (b₁, f₁ 2)} : Finset (Fin 2 × Fin s)).image
            Prod.snd =
          ({(b₂, f₂ 0), (1 - b₂, f₂ 1), (b₂, f₂ 2)} : Finset (Fin 2 × Fin s)).image
            Prod.snd :=
        congrArg (Finset.image Prod.snd) heq'
      have hT_eq_img : ∀ (b : Fin 2) (T : Finset (Fin s)) (hT : T.card = 3),
          let f := T.orderEmbOfFin hT
          ({(b, f 0), (1 - b, f 1), (b, f 2)} : Finset (Fin 2 × Fin s)).image Prod.snd = T := by
        intro b T hT f
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with ⟨p, rfl | rfl | rfl, rfl⟩
          · exact Finset.orderEmbOfFin_mem T hT 0
          · exact Finset.orderEmbOfFin_mem T hT 1
          · exact Finset.orderEmbOfFin_mem T hT 2
        · have h01 : f 0 ≠ f 1 := ne_of_lt (f.strictMono (by decide))
          have h02 : f 0 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
          have h12 : f 1 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
          have hsub : ({f 0, f 1, f 2} : Finset (Fin s)) ⊆
              ({(b, f 0), (1 - b, f 1), (b, f 2)} : Finset (Fin 2 × Fin s)).image Prod.snd := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          have hcard3 : ({f 0, f 1, f 2} : Finset (Fin s)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
          calc T.card = 3 := hT
            _ = ({f 0, f 1, f 2} : Finset (Fin s)).card := hcard3.symm
            _ ≤ _ := Finset.card_le_card hsub
      have hT_eq : T₁ = T₂ := by
        rw [hT_eq_img b₁ T₁ hT₁, hT_eq_img b₂ T₂ hT₂] at himg
        exact himg
      subst hT_eq
      have hmem1 : (1 - b₁, f₁ 1) ∈
          ({(b₁, f₁ 0), (1 - b₁, f₁ 1), (b₁, f₁ 2)} : Finset (Fin 2 × Fin s)) := by simp
      have hmem2 : (1 - b₁, f₁ 1) ∈
          ({(b₂, f₁ 0), (1 - b₂, f₁ 1), (b₂, f₁ 2)} : Finset (Fin 2 × Fin s)) := by
        change _ ∈ _ at hmem1
        rw [heq'] at hmem1
        simpa [f₁, f₂] using hmem1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hmem2
      have h01 : f₁ 0 ≠ f₁ 1 := ne_of_lt (f₁.strictMono (by decide))
      have h12 : f₁ 1 ≠ f₁ 2 := ne_of_lt (f₁.strictMono (by decide))
      rcases hmem2 with ⟨_, h⟩ | ⟨hb, _⟩ | ⟨_, h⟩
      · exact absurd h.symm h01
      · have : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
        subst this
        rfl
      · exact absurd h h12
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dst] at hS
      obtain ⟨b, j, i, k, hji, hik, rfl⟩ := (isGeneralPositionSet_two_boxProd_iff hs S).mp hS
      let T : Finset (Fin s) := {j, i, k}
      have hjk : j ≠ k := ne_of_lt (lt_trans hji hik)
      have hTcard : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hji, hjk]),
          Finset.card_pair (ne_of_lt hik)]
      refine ⟨(b, T), Finset.mem_product.mpr ⟨Finset.mem_univ b,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩, ?_⟩
      let g : Fin 3 → Fin s := ![j, i, k]
      have hg : StrictMono g := by
        intro a b' hab
        fin_cases a <;> fin_cases b' <;> first
          | exact absurd hab (by decide)
          | exact hji
          | exact hik
          | exact lt_trans hji hik
      have hmem : ∀ t, g t ∈ T := fun t ↦ by fin_cases t <;> simp [g, T]
      have hfeq := orderEmbOfFin_eq_of_strictMono T hTcard hg hmem
      simp [hfeq, g]
  change dst.card = _
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  have hmul : 3 * (2 * s.choose 3) = s * (s - 1) * (s - 2) := by
    rw [← choose_three_mul_six]
    ring
  exact Nat.eq_div_of_mul_eq_right (by decide) hmul

end CaseR2

/-! ### 5. The `3 ≤ r, 3 ≤ s` Case of `thm:grids-enumerate` -/

section CaseR3S3

private lemma lex_coords_of_isGP_four {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {X : Set (Fin r × Fin s)} (hgp : (pathGraph r □ pathGraph s).IsGeneralPositionSet X)
    {p : Fin 4 → Fin r × Fin s} (hmem : ∀ i, p i ∈ X)
    (hlex : ∀ ⦃i j : Fin 4⦄, i < j → toLex (p i) < toLex (p j)) :
    (p 0).1.val < (p 1).1.val ∧ (p 1).1.val ≤ (p 2).1.val ∧ (p 2).1.val < (p 3).1.val ∧
      (p 1).2 ≠ (p 2).2 ∧
      (min (p 1).2.val (p 2).2.val < (p 0).2.val ∧
        (p 0).2.val < max (p 1).2.val (p 2).2.val) ∧
      (min (p 1).2.val (p 2).2.val < (p 3).2.val ∧
        (p 3).2.val < max (p 1).2.val (p 2).2.val) := by
  have hlt : ∀ ⦃i j : Fin 4⦄, i < j →
      (p i).1.val < (p j).1.val ∨
        ((p i).1.val = (p j).1.val ∧ (p i).2.val < (p j).2.val) := by
    intro i j hij
    rcases (Prod.Lex.lt_iff).mp (hlex hij) with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
  have hne : ∀ ⦃i j : Fin 4⦄, i ≠ j → p i ≠ p j := by
    intro i j hij heq
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne_of_lt (hlex h) (congrArg toLex heq)
    · exact ne_of_lt (hlex h) (congrArg toLex heq.symm)
  have h01 := hlt (by decide : (0 : Fin 4) < 1)
  have h12 := hlt (by decide : (1 : Fin 4) < 2)
  have h23 := hlt (by decide : (2 : Fin 4) < 3)
  have between : ∀ (i j k : Fin 4), i ≠ j → k ≠ j →
      ((p i).1.val ≤ (p j).1.val ∧ (p j).1.val ≤ (p k).1.val) ∨
        ((p k).1.val ≤ (p j).1.val ∧ (p j).1.val ≤ (p i).1.val) →
      ((p i).2.val ≤ (p j).2.val ∧ (p j).2.val ≤ (p k).2.val) ∨
        ((p k).2.val ≤ (p j).2.val ∧ (p j).2.val ≤ (p i).2.val) → False :=
    fun i j k hij hkj h1 h2 ↦
      not_mem_middle_of_between hr hs hgp (hmem i) (hmem j) (hmem k)
        (hne hij.symm) (hne hkj.symm) h1 h2
  have ha01 : (p 0).1.val < (p 1).1.val := by
    by_contra hge
    have heq01 : (p 0).1.val = (p 1).1.val := by omega
    have hb01 : (p 0).2.val < (p 1).2.val := by omega
    have hb2_lo : (p 0).2.val < (p 2).2.val := by
      by_contra hle
      exact between 2 0 1 (by decide) (by decide)
        (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hb2_hi : (p 2).2.val < (p 1).2.val := by
      by_contra hle
      exact between 0 1 2 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hb3_lo : (p 0).2.val < (p 3).2.val := by
      by_contra hle
      exact between 3 0 1 (by decide) (by decide)
        (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hb3_hi : (p 3).2.val < (p 1).2.val := by
      by_contra hle
      exact between 0 1 3 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    rcases le_total (p 2).2.val (p 3).2.val with h23_2 | h32_2
    · exact between 0 2 3 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, h23_2⟩)
    · exact between 3 2 1 (by decide) (by decide)
        (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨h32_2, by omega⟩)
  have ha12 : (p 1).1.val ≤ (p 2).1.val := by omega
  have ha23 : (p 2).1.val < (p 3).1.val := by
    by_contra hge
    have heq23 : (p 2).1.val = (p 3).1.val := by omega
    have hb23 : (p 2).2.val < (p 3).2.val := by omega
    have hb1_lo : (p 2).2.val < (p 1).2.val := by
      by_contra hle
      exact between 1 2 3 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hb1_hi : (p 1).2.val < (p 3).2.val := by
      by_contra hle
      exact between 1 3 2 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    have hb0_lo : (p 2).2.val < (p 0).2.val := by
      by_contra hle
      exact between 0 2 3 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    have hb0_hi : (p 0).2.val < (p 3).2.val := by
      by_contra hle
      exact between 0 3 2 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    rcases le_total (p 0).2.val (p 1).2.val with h01_2 | h10_2
    · exact between 0 1 3 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨h01_2, by omega⟩)
    · exact between 0 1 2 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, h10_2⟩)
  have hb12 : (p 1).2 ≠ (p 2).2 := by
    intro heq
    have heqv : (p 1).2.val = (p 2).2.val := congrArg Fin.val heq
    rcases le_total (p 0).2.val (p 1).2.val with h01_2 | h10_2
    · exact between 0 1 2 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨h01_2, by omega⟩)
    · exact between 0 1 2 (by decide) (by decide)
        (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, h10_2⟩)
  have hb12_ne : (p 1).2.val ≠ (p 2).2.val := fun h ↦ hb12 (Fin.ext h)
  have h0_mid : min (p 1).2.val (p 2).2.val < (p 0).2.val ∧
      (p 0).2.val < max (p 1).2.val (p 2).2.val := by
    rcases lt_or_gt_of_ne hb12_ne with h12_2 | h21_2
    · rw [min_eq_left (le_of_lt h12_2), max_eq_right (le_of_lt h12_2)]
      refine ⟨?_, ?_⟩
      · by_contra hle
        exact between 0 1 2 (by decide) (by decide)
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      · by_contra hle
        rcases le_total (p 2).2.val (p 3).2.val with h23_2 | h32_2
        · exact between 1 2 3 (by decide) (by decide)
            (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, h23_2⟩)
        · exact between 0 2 3 (by decide) (by decide)
            (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨h32_2, by omega⟩)
    · rw [min_eq_right (le_of_lt h21_2), max_eq_left (le_of_lt h21_2)]
      refine ⟨?_, ?_⟩
      · by_contra hle
        rcases le_total (p 2).2.val (p 3).2.val with h23_2 | h32_2
        · exact between 0 2 3 (by decide) (by decide)
            (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, h23_2⟩)
        · exact between 3 2 1 (by decide) (by decide)
            (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨h32_2, by omega⟩)
      · by_contra hle
        exact between 0 1 2 (by decide) (by decide)
          (Or.inl ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
  have h3_mid : min (p 1).2.val (p 2).2.val < (p 3).2.val ∧
      (p 3).2.val < max (p 1).2.val (p 2).2.val := by
    rcases lt_or_gt_of_ne hb12_ne with h12_2 | h21_2
    · rw [min_eq_left (le_of_lt h12_2), max_eq_right (le_of_lt h12_2)]
      refine ⟨?_, ?_⟩
      · by_contra hle
        rcases le_total (p 0).2.val (p 1).2.val with h01_2 | h10_2
        · exact between 0 1 2 (by decide) (by decide)
            (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨h01_2, by omega⟩)
        · exact between 3 1 0 (by decide) (by decide)
            (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨by omega, h10_2⟩)
      · by_contra hle
        exact between 1 2 3 (by decide) (by decide)
          (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
    · rw [min_eq_right (le_of_lt h21_2), max_eq_left (le_of_lt h21_2)]
      refine ⟨?_, ?_⟩
      · by_contra hle
        exact between 3 2 1 (by decide) (by decide)
          (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      · by_contra hle
        rcases le_total (p 0).2.val (p 1).2.val with h01_2 | h10_2
        · exact between 0 1 3 (by decide) (by decide)
            (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨h01_2, by omega⟩)
        · exact between 2 1 0 (by decide) (by decide)
            (Or.inr ⟨by omega, by omega⟩) (Or.inl ⟨by omega, h10_2⟩)
  exact ⟨ha01, ha12, ha23, hb12, h0_mid, h3_mid⟩

private lemma isGP_of_coords_four {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {p₀ p₁ p₂ p₃ : Fin r × Fin s}
    (ha01 : p₀.1.val < p₁.1.val) (ha12 : p₁.1.val ≤ p₂.1.val) (ha23 : p₂.1.val < p₃.1.val)
    (hy0 : min p₁.2.val p₂.2.val < p₀.2.val ∧ p₀.2.val < max p₁.2.val p₂.2.val)
    (hy3 : min p₁.2.val p₂.2.val < p₃.2.val ∧ p₃.2.val < max p₁.2.val p₂.2.val) :
    (pathGraph r □ pathGraph s).IsGeneralPositionSet
      ({p₀, p₁, p₂, p₃} : Set (Fin r × Fin s)) := by
  rw [(connected_pathGraph_boxProd hr hs).preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
  intro u v x hu hv hx huv hux hvx
  rw [dist_pathGraph_boxProd hr hs, dist_pathGraph_boxProd hr hs, dist_pathGraph_boxProd hr hs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hx
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl huv
    | exact absurd rfl hux
    | exact absurd rfl hvx
    | omega

private def horizSet (r : ℕ) : Finset (Fin r × Fin r × Fin r × Fin r × Bool) :=
  Finset.univ.filter fun t ↦
    t.1 < t.2.1 ∧ (if t.2.2.2.2 then t.2.1 < t.2.2.1 else t.2.1 ≤ t.2.2.1) ∧ t.2.2.1 < t.2.2.2.1

private def vertSet (s : ℕ) : Finset (Fin s × Fin s × Fin s × Fin s) :=
  Finset.univ.filter fun t ↦
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.2 ∧ t.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2

private lemma horizSet_card_eq_vertSet_card (n : ℕ) : (horizSet n).card = (vertSet n).card := by
  refine Finset.card_nbij'
    (fun t ↦ if t.2.2.2.2 then (t.1, t.2.2.1, t.2.1, t.2.2.2.1)
      else (t.1, t.2.1, t.2.2.1, t.2.2.2.1))
    (fun u ↦ if u.2.2.1 < u.2.1 then (u.1, u.2.2.1, u.2.1, u.2.2.2, true)
      else (u.1, u.2.1, u.2.2.1, u.2.2.2, false))
    ?_ ?_ ?_ ?_
  · intro t ht
    rcases t with ⟨x₀, x₁, x₂, x₃, b⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, horizSet,
      vertSet] at ht ⊢
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    · exact ⟨ht.1, lt_of_le_of_lt ht.2.1 ht.2.2, lt_of_lt_of_le ht.1 ht.2.1, ht.2.2⟩
    · exact ⟨lt_trans ht.1 ht.2.1, ht.2.2, ht.1, lt_trans ht.2.1 ht.2.2⟩
  · intro u hu
    rcases u with ⟨y_lo, y₀, y₃, y_hi⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, horizSet,
      vertSet] at hu ⊢
    by_cases hlt : y₃ < y₀
    · have heq :
          (if y₃ < y₀ then (y_lo, y₃, y₀, y_hi, true) else (y_lo, y₀, y₃, y_hi, false)) =
            (y_lo, y₃, y₀, y_hi, true) := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [heq]
      simp only [↓reduceIte]
      exact ⟨hu.2.2.1, hlt, hu.2.1⟩
    · have heq :
          (if y₃ < y₀ then (y_lo, y₃, y₀, y_hi, true) else (y_lo, y₀, y₃, y_hi, false)) =
            (y_lo, y₀, y₃, y_hi, false) := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
      rw [heq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hu.1, not_lt.mp hlt, hu.2.2.2⟩
  · intro t ht
    rcases t with ⟨x₀, x₁, x₂, x₃, b⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, horizSet] at ht
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    · have hnot : ¬ (x₂ < x₁) := not_lt.mpr ht.2.1
      simp [hnot]
    · simp [ht.2.1]
  · intro u hu
    rcases u with ⟨y_lo, y₀, y₃, y_hi⟩
    by_cases hlt : y₃ < y₀ <;> simp [hlt]

private lemma card_strict_quads (n : ℕ) :
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n ↦
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2).card = n.choose 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · decide
  have : NeZero n := ⟨hn0.ne'⟩
  let ps := (Finset.univ : Finset (Fin n)).powersetCard 4
  let qs : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2
  have hbij : ps.card = qs.card := by
    refine Finset.card_nbij'
      (fun T ↦ if hT : T.card = 4 then
        let f := T.orderEmbOfFin hT
        (f 0, f 1, f 2, f 3)
        else (0, 0, 0, 0))
      (fun t ↦ {t.1, t.2.1, t.2.2.1, t.2.2.2}) ?_ ?_ ?_ ?_
    · intro T hT
      have hTc : T.card = 4 := (Finset.mem_powersetCard.mp hT).2
      let f := T.orderEmbOfFin hTc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hTc, ↓reduceDIte,
        qs]
      exact ⟨f.strictMono (by decide), f.strictMono (by decide), f.strictMono (by decide)⟩
    · rintro ⟨a, b, c, d⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, qs] at ht
      rcases ht with ⟨hab, hbc, hcd⟩
      have hac : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have had : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hbd : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and, ps]
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [ne_of_lt hbc, hbd]),
        Finset.card_pair (ne_of_lt hcd)]
    · intro T hT
      have hTc : T.card = 4 := (Finset.mem_powersetCard.mp hT).2
      let f := T.orderEmbOfFin hTc
      simp only [hTc, ↓reduceDIte]
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem T hTc _
      · have h01 : f 0 ≠ f 1 := ne_of_lt (f.strictMono (by decide))
        have h02 : f 0 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
        have h03 : f 0 ≠ f 3 := ne_of_lt (f.strictMono (by decide))
        have h12 : f 1 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
        have h13 : f 1 ≠ f 3 := ne_of_lt (f.strictMono (by decide))
        have h23 : f 2 ≠ f 3 := ne_of_lt (f.strictMono (by decide))
        refine le_of_eq ?_
        calc T.card = 4 := hTc
          _ = ({f 0, f 1, f 2, f 3} : Finset (Fin n)).card := by
              rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
                Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    · rintro ⟨a, b, c, d⟩ ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, qs] at ht
      rcases ht with ⟨hab, hbc, hcd⟩
      let T : Finset (Fin n) := {a, b, c, d}
      have hac : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have had : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have hbd : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have hTc : T.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hbc, hbd]),
          Finset.card_pair (ne_of_lt hcd)]
      let g : Fin 4 → Fin n := ![a, b, c, d]
      have hg : StrictMono g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | exact hab
          | exact hbc
          | exact hcd
          | exact lt_trans hab hbc
          | exact lt_trans hbc hcd
          | exact lt_trans (lt_trans hab hbc) hcd
      have hfeq := orderEmbOfFin_eq_of_strictMono T hTc hg (fun i ↦ by fin_cases i <;> simp [g, T])
      change (if h : T.card = 4 then
        let f := T.orderEmbOfFin h
        (f 0, f 1, f 2, f 3) else (0, 0, 0, 0)) = (a, b, c, d)
      simp only [hTc, ↓reduceDIte]
      simp [hfeq, g]
  rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma vertSet_card (n : ℕ) :
    (vertSet n).card = n * (n - 1) ^ 2 * (n - 2) / 12 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · decide
  have : NeZero n := ⟨hn0.ne'⟩
  let vEq := (vertSet n).filter fun t ↦ t.2.1 = t.2.2.1
  let vLt := (vertSet n).filter fun t ↦ t.2.1 < t.2.2.1
  let vGt := (vertSet n).filter fun t ↦ t.2.2.1 < t.2.1
  have hpart : vertSet n = vEq ∪ (vLt ∪ vGt) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, vEq, vLt, vGt]
    constructor
    · intro ht
      rcases lt_trichotomy t.2.1 t.2.2.1 with h | h | h
      · exact Or.inr (Or.inl ⟨ht, h⟩)
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (Or.inr ⟨ht, h⟩)
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hd1 : Disjoint vEq (vLt ∪ vGt) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_union, Finset.mem_filter, vEq, vLt, vGt] at ht1 ht2
    rcases ht2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd2 : Disjoint vLt vGt := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, vLt, vGt] at ht1 ht2
    omega
  have hsum : (vertSet n).card = vEq.card + vLt.card + vGt.card := by
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    ring
  have hvEq_card : vEq.card = n.choose 3 := by
    let ps := (Finset.univ : Finset (Fin n)).powersetCard 3
    have hbij : ps.card = vEq.card := by
      refine Finset.card_nbij'
        (fun T ↦ if hT : T.card = 3 then
          let f := T.orderEmbOfFin hT
          (f 0, f 1, f 1, f 2)
          else (0, 0, 0, 0))
        (fun t ↦ {t.1, t.2.1, t.2.2.2}) ?_ ?_ ?_ ?_
      · intro T hT
        have hTc : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
        let f := T.orderEmbOfFin hTc
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hTc, ↓reduceDIte,
          vertSet, vEq]
        exact ⟨⟨f.strictMono (by decide), f.strictMono (by decide), f.strictMono (by decide),
          f.strictMono (by decide)⟩, trivial⟩
      · rintro ⟨a, b, c, d⟩ ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, vertSet,
          vEq] at ht
        rcases ht with ⟨⟨hab, _, _, hbd⟩, rfl⟩
        have had : a ≠ d := ne_of_lt (lt_trans hab hbd)
        simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and, ps]
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, had]),
          Finset.card_pair (ne_of_lt hbd)]
      · intro T hT
        have hTc : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
        let f := T.orderEmbOfFin hTc
        simp only [hTc, ↓reduceDIte]
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem T hTc _
        · have h01 : f 0 ≠ f 1 := ne_of_lt (f.strictMono (by decide))
          have h02 : f 0 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
          have h12 : f 1 ≠ f 2 := ne_of_lt (f.strictMono (by decide))
          refine le_of_eq ?_
          calc T.card = 3 := hTc
            _ = ({f 0, f 1, f 2} : Finset (Fin n)).card := by
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      · rintro ⟨a, b, c, d⟩ ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, vertSet,
          vEq] at ht
        rcases ht with ⟨⟨hab, _, _, hbd⟩, rfl⟩
        let T : Finset (Fin n) := {a, b, d}
        have had : a ≠ d := ne_of_lt (lt_trans hab hbd)
        have hTc : T.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, had]),
            Finset.card_pair (ne_of_lt hbd)]
        let g : Fin 3 → Fin n := ![a, b, d]
        have hg : StrictMono g := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first
            | exact absurd hij (by decide)
            | exact hab
            | exact hbd
            | exact lt_trans hab hbd
        have hfeq := orderEmbOfFin_eq_of_strictMono T hTc hg
          (fun i ↦ by fin_cases i <;> simp [g, T])
        change (if h : T.card = 3 then
          let f := T.orderEmbOfFin h
          (f 0, f 1, f 1, f 2) else (0, 0, 0, 0)) = (a, b, b, d)
        simp only [hTc, ↓reduceDIte]
        simp [hfeq, g]
    rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hvLt_card : vLt.card = n.choose 4 := by
    have heq : vLt = Finset.univ.filter (fun t : Fin n × Fin n × Fin n × Fin n ↦
        t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertSet, vLt]
      exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2.2⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, lt_trans h2 h3, lt_trans h1 h2, h3⟩, h2⟩⟩
    rw [heq, card_strict_quads]
  have hvGt_card : vGt.card = n.choose 4 := by
    let swap23 : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2
    have hswap : vGt.card = swap23.card := by
      refine Finset.card_nbij'
        (fun t ↦ (t.1, t.2.2.1, t.2.1, t.2.2.2))
        (fun t ↦ (t.1, t.2.2.1, t.2.1, t.2.2.2)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, vertSet,
          vGt, swap23] at ht ⊢
        exact ⟨ht.1.2.2.1, ht.2, ht.1.2.1⟩
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, vertSet,
          vGt, swap23] at ht ⊢
        exact ⟨⟨lt_trans ht.1 ht.2.1, ht.2.2, ht.1, lt_trans ht.2.1 ht.2.2⟩, ht.2.1⟩
      · rintro ⟨a, b, c, d⟩ _; rfl
      · rintro ⟨a, b, c, d⟩ _; rfl
    rw [hswap, card_strict_quads]
  rw [hsum, hvEq_card, hvLt_card, hvGt_card]
  have h12 : 12 * (n.choose 3 + n.choose 4 + n.choose 4) = n * (n - 1) ^ 2 * (n - 2) := by
    rw [show n.choose 3 + n.choose 4 + n.choose 4 = n.choose 3 + 2 * n.choose 4 by ring]
    exact twelve_mul_choose_three_add_two_choose_four n
  exact Nat.eq_div_of_mul_eq_right (by decide) h12

private lemma card_four_of_coords {r s : ℕ} {x₀ x₁ x₂ x₃ : Fin r} {y₀ y₁ y₂ y₃ : Fin s}
    (hx01 : x₀ < x₁) (hx12 : x₁ ≤ x₂) (hx23 : x₂ < x₃) (hy12 : y₁ ≠ y₂) :
    ({(x₀, y₀), (x₁, y₁), (x₂, y₂), (x₃, y₃)} : Finset (Fin r × Fin s)).card = 4 := by
  have h01 : (x₀, y₀) ≠ (x₁, y₁) := fun h ↦ ne_of_lt hx01 (congrArg Prod.fst h)
  have h02 : (x₀, y₀) ≠ (x₂, y₂) :=
    fun h ↦ ne_of_lt (lt_of_lt_of_le hx01 hx12) (congrArg Prod.fst h)
  have h03 : (x₀, y₀) ≠ (x₃, y₃) :=
    fun h ↦ ne_of_lt (lt_trans (lt_of_lt_of_le hx01 hx12) hx23) (congrArg Prod.fst h)
  have h12 : (x₁, y₁) ≠ (x₂, y₂) := fun h ↦ hy12 (congrArg Prod.snd h)
  have h13 : (x₁, y₁) ≠ (x₃, y₃) :=
    fun h ↦ ne_of_lt (lt_of_le_of_lt hx12 hx23) (congrArg Prod.fst h)
  have h23 : (x₂, y₂) ≠ (x₃, y₃) := fun h ↦ ne_of_lt hx23 (congrArg Prod.fst h)
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- **Repaired `thm:grids-enumerate`** (`main.tex:145-190`): for `3 ≤ r` and `3 ≤ s`, the exact
number of `gp`-sets in `P_r □ P_s` is
`r * (r - 1) ^ 2 * (r - 2) * s * (s - 1) ^ 2 * (s - 2) / 144`. -/
theorem thm_grids_enumerate {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    gpSetCount (pathGraph r □ pathGraph s) =
      r * (r - 1) ^ 2 * (r - 2) * s * (s - 1) ^ 2 * (s - 2) / 144 := by
  classical
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have : NeZero r := ⟨hr0.ne'⟩
  have : NeZero s := ⟨hs0.ne'⟩
  have hgp : (pathGraph r □ pathGraph s).generalPositionNumber = 4 :=
    thm_grids hr hs
  rw [gpSetCount_eq_card_filter, hgp]
  let src := horizSet r ×ˢ vertSet s
  let dst : Finset (Finset (Fin r × Fin s)) :=
    (Finset.univ : Finset (Finset (Fin r × Fin s))).filter fun X : Finset (Fin r × Fin s) ↦
      (pathGraph r □ pathGraph s).IsGeneralPositionSet (X : Set (Fin r × Fin s)) ∧ X.card = 4
  let fwd : (Fin r × Fin r × Fin r × Fin r × Bool) × (Fin s × Fin s × Fin s × Fin s) →
      Finset (Fin r × Fin s) :=
    fun t ↦
      let y₁ := if t.1.2.2.2.2 then t.2.2.2.2 else t.2.1
      let y₂ := if t.1.2.2.2.2 then t.2.1 else t.2.2.2.2
      {(t.1.1, t.2.2.1), (t.1.2.1, y₁), (t.1.2.2.1, y₂), (t.1.2.2.2.1, t.2.2.2.1)}
  let bwd : Finset (Fin r × Fin s) →
      (Fin r × Fin r × Fin r × Fin r × Bool) × (Fin s × Fin s × Fin s × Fin s) :=
    fun X ↦
      let Xl := X.image toLex
      if hcard : Xl.card = 4 then
        let v := Xl.orderEmbOfFin hcard
        let p0 := ofLex (v 0)
        let p1 := ofLex (v 1)
        let p2 := ofLex (v 2)
        let p3 := ofLex (v 3)
        ((p0.1, p1.1, p2.1, p3.1, decide (p2.2 < p1.2)),
          (min p1.2 p2.2, p0.2, p3.2, max p1.2 p2.2))
      else
        ((0, 0, 0, 0, false), (0, 0, 0, 0))
  have hbij : src.card = dst.card := by
    refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
    · intro t ht
      rcases t with ⟨⟨x₀, x₁, x₂, x₃, b⟩, ⟨y_lo, y₀, y₃, y_hi⟩⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, src, horizSet, vertSet] at ht
      rcases ht with ⟨⟨hx01, hx12, hx23⟩, ⟨hy_lo0, hy0_hi, hy_lo3, hy3_hi⟩⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dst, fwd]
      let y₁ : Fin s := if b then y_hi else y_lo
      let y₂ : Fin s := if b then y_lo else y_hi
      have hy_lohi : y_lo < y_hi := lt_trans hy_lo0 hy0_hi
      have hy12_ne : y₁ ≠ y₂ := by
        cases b
        · simp [y₁, y₂, ne_of_lt hy_lohi]
        · simp [y₁, y₂, ne_of_gt hy_lohi]
      have hmin : min y₁.val y₂.val = y_lo.val := by
        cases b <;> simp [y₁, y₂, le_of_lt hy_lohi]
      have hmax : max y₁.val y₂.val = y_hi.val := by
        cases b <;> simp [y₁, y₂, le_of_lt hy_lohi]
      have hx12_le : x₁ ≤ x₂ := by cases b <;> [exact hx12; exact le_of_lt hx12]
      refine ⟨?_, card_four_of_coords hx01 hx12_le hx23 hy12_ne⟩
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        isGP_of_coords_four hr0 hs0 hx01 hx12_le hx23
          ⟨hmin ▸ hy_lo0, hmax ▸ hy0_hi⟩ ⟨hmin ▸ hy_lo3, hmax ▸ hy3_hi⟩
    · intro X hX
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dst] at hX
      rcases hX with ⟨hgp, hcard⟩
      have hcardl : (X.image toLex).card = 4 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hcard]
      let v := (X.image toLex).orderEmbOfFin hcardl
      let p : Fin 4 → Fin r × Fin s := fun i ↦ ofLex (v i)
      have hpmem : ∀ i, p i ∈ (X : Set (Fin r × Fin s)) := fun i ↦ by
        have hm := Finset.orderEmbOfFin_mem (X.image toLex) hcardl i
        rcases Finset.mem_image.mp hm with ⟨q, hqX, hq⟩
        have hqp : q = p i := by
          dsimp [p]
          rw [← hq, ofLex_toLex]
        exact hqp ▸ hqX
      have hplex : ∀ ⦃i j : Fin 4⦄, i < j → toLex (p i) < toLex (p j) := fun i j hij ↦ by
        simp [p, v.strictMono hij]
      obtain ⟨ha01, ha12, ha23, _, hb0, hb3⟩ :=
        lex_coords_of_isGP_four hr0 hs0 hgp hpmem hplex
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, src, horizSet, vertSet, bwd, hcardl, ↓reduceDIte]
      refine ⟨⟨ha01, ?_, ha23⟩, ⟨hb0.1, hb0.2, hb3.1, hb3.2⟩⟩
      change if decide ((p 2).2 < (p 1).2) = true then (p 1).1 < (p 2).1 else (p 1).1 ≤ (p 2).1
      split_ifs with hdec
      · have h21 : (p 2).2 < (p 1).2 := of_decide_eq_true hdec
        rcases (Prod.Lex.lt_iff).mp (hplex (by decide : (1 : Fin 4) < 2)) with
          hlt1 | ⟨_, hlt2⟩
        · exact hlt1
        · exact absurd hlt2 (not_lt.mpr (le_of_lt h21))
      · exact ha12
    · intro t ht
      rcases t with ⟨⟨x₀, x₁, x₂, x₃, b⟩, ⟨y_lo, y₀, y₃, y_hi⟩⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, src, horizSet, vertSet] at ht
      rcases ht with ⟨⟨hx01, hx12, hx23⟩, ⟨hy_lo0, hy0_hi, _, _⟩⟩
      let y₁ : Fin s := if b then y_hi else y_lo
      let y₂ : Fin s := if b then y_lo else y_hi
      have hy_lohi : y_lo < y_hi := lt_trans hy_lo0 hy0_hi
      have hx12_le : x₁ ≤ x₂ := by cases b <;> [exact hx12; exact le_of_lt hx12]
      have hy12_ne : y₁ ≠ y₂ := by
        cases b
        · simp [y₁, y₂, ne_of_lt hy_lohi]
        · simp [y₁, y₂, ne_of_gt hy_lohi]
      let X := fwd ((x₀, x₁, x₂, x₃, b), (y_lo, y₀, y₃, y_hi))
      have hXcard : X.card = 4 := card_four_of_coords hx01 hx12_le hx23 hy12_ne
      have hcardl : (X.image toLex).card = 4 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hXcard]
      let g : Fin 4 → Lex (Fin r × Fin s) :=
        ![toLex (x₀, y₀), toLex (x₁, y₁), toLex (x₂, y₂), toLex (x₃, y₃)]
      have hg01 : g 0 < g 1 := (Prod.Lex.lt_iff).mpr (Or.inl hx01)
      have hg12 : g 1 < g 2 := by
        rw [Prod.Lex.lt_iff]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx12
        · rcases lt_or_eq_of_le hx12 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, by simpa [g, y₁, y₂] using hy_lohi⟩
        · exact Or.inl hx12
      have hg23 : g 2 < g 3 := (Prod.Lex.lt_iff).mpr (Or.inl hx23)
      have hg : StrictMono g := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | exact hg01
          | exact hg12
          | exact hg23
          | exact lt_trans hg01 hg12
          | exact lt_trans hg12 hg23
          | exact lt_trans (lt_trans hg01 hg12) hg23
      have hmemg : ∀ i, g i ∈ X.image toLex := fun i ↦ by
        fin_cases i <;> simp [g, X, fwd, y₁, y₂]
      have hfeq := orderEmbOfFin_eq_of_strictMono (X.image toLex) hcardl hg hmemg
      have hp0 : ofLex ((X.image toLex).orderEmbOfFin hcardl 0) = (x₀, y₀) := by
        simpa [g] using congrArg ofLex (congrFun hfeq 0)
      have hp1 : ofLex ((X.image toLex).orderEmbOfFin hcardl 1) = (x₁, y₁) := by
        simpa [g] using congrArg ofLex (congrFun hfeq 1)
      have hp2 : ofLex ((X.image toLex).orderEmbOfFin hcardl 2) = (x₂, y₂) := by
        simpa [g] using congrArg ofLex (congrFun hfeq 2)
      have hp3 : ofLex ((X.image toLex).orderEmbOfFin hcardl 3) = (x₃, y₃) := by
        simpa [g] using congrArg ofLex (congrFun hfeq 3)
      change bwd X = _
      dsimp only [bwd]
      simp only [hcardl, ↓reduceDIte]
      simp only [hp0, hp1, hp2, hp3]
      cases b <;> simp [y₁, y₂, hy_lohi, not_lt.mpr (le_of_lt hy_lohi), le_of_lt hy_lohi]
    · intro X hX
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dst] at hX
      rcases hX with ⟨hgp, hcard⟩
      have hcardl : (X.image toLex).card = 4 := by
        rw [Finset.card_image_of_injective _ toLex.injective, hcard]
      let v := (X.image toLex).orderEmbOfFin hcardl
      let p : Fin 4 → Fin r × Fin s := fun i ↦ ofLex (v i)
      have hpmem : ∀ i, p i ∈ (X : Set (Fin r × Fin s)) := fun i ↦ by
        have hm := Finset.orderEmbOfFin_mem (X.image toLex) hcardl i
        rcases Finset.mem_image.mp hm with ⟨q, hqX, hq⟩
        have hqp : q = p i := by
          dsimp [p]
          rw [← hq, ofLex_toLex]
        exact hqp ▸ hqX
      have hplex : ∀ ⦃i j : Fin 4⦄, i < j → toLex (p i) < toLex (p j) := fun i j hij ↦ by
        simp [p, v.strictMono hij]
      have hb12 : (p 1).2 ≠ (p 2).2 :=
        (lex_coords_of_isGP_four hr0 hs0 hgp hpmem hplex).2.2.2.1
      have hXp : X = {p 0, p 1, p 2, p 3} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact hpmem _
        · have hne : ∀ ⦃i j : Fin 4⦄, i ≠ j → p i ≠ p j := fun i j hij heq ↦ by
            rcases lt_or_gt_of_ne hij with h | h
            · exact ne_of_lt (hplex h) (congrArg toLex heq)
            · exact ne_of_lt (hplex h) (congrArg toLex heq.symm)
          rw [hcard, Finset.card_insert_of_notMem (by simp [hne (by decide : (0 : Fin 4) ≠ 1),
            hne (by decide : (0 : Fin 4) ≠ 2), hne (by decide : (0 : Fin 4) ≠ 3)]),
            Finset.card_insert_of_notMem (by simp [hne (by decide : (1 : Fin 4) ≠ 2),
              hne (by decide : (1 : Fin 4) ≠ 3)]),
            Finset.card_pair (hne (by decide : (2 : Fin 4) ≠ 3))]
      dsimp only [bwd]
      simp only [hcardl, ↓reduceDIte]
      change fwd (((p 0).1, (p 1).1, (p 2).1, (p 3).1, decide ((p 2).2 < (p 1).2)),
        (min (p 1).2 (p 2).2, (p 0).2, (p 3).2, max (p 1).2 (p 2).2)) = X
      dsimp only [fwd]
      by_cases h21 : (p 2).2 < (p 1).2
      · have hmin : min (p 1).2 (p 2).2 = (p 2).2 := min_eq_right (le_of_lt h21)
        have hmax : max (p 1).2 (p 2).2 = (p 1).2 := max_eq_left (le_of_lt h21)
        simp only [h21, decide_eq_true_eq, ↓reduceIte, hmin, hmax]
        exact hXp.symm
      · have h12 : (p 1).2 < (p 2).2 := lt_of_le_of_ne (not_lt.mp h21) hb12
        have hmin : min (p 1).2 (p 2).2 = (p 1).2 := min_eq_left (le_of_lt h12)
        have hmax : max (p 1).2 (p 2).2 = (p 2).2 := max_eq_right (le_of_lt h12)
        simp only [h21, hmin, hmax]
        exact hXp.symm
  change dst.card = _
  rw [← hbij, Finset.card_product, horizSet_card_eq_vertSet_card, vertSet_card r, vertSet_card s]
  obtain ⟨a, ha⟩ := twelve_dvd_mul_sub_one_sq_mul_sub_two r
  obtain ⟨b, hb⟩ := twelve_dvd_mul_sub_one_sq_mul_sub_two s
  have hnum :
      r * (r - 1) ^ 2 * (r - 2) * s * (s - 1) ^ 2 * (s - 2) =
        (r * (r - 1) ^ 2 * (r - 2)) * (s * (s - 1) ^ 2 * (s - 2)) := by
    ring
  rw [hnum, ha, hb, Nat.mul_div_cancel_left a (by decide), Nat.mul_div_cancel_left b (by decide),
    show (12 * a) * (12 * b) = 144 * (a * b) by ring, Nat.mul_div_cancel_left _ (by decide)]

/-- Special case `r = 3, 3 ≤ s` (`main.tex:194`):
`gpSetCount (pathGraph 3 □ pathGraph s) = s * (s - 2) * (s - 1) ^ 2 / 12`. -/
theorem thm_grids_enumerate_three {s : ℕ} (hs : 3 ≤ s) :
    gpSetCount (pathGraph 3 □ pathGraph s) = s * (s - 2) * (s - 1) ^ 2 / 12 := by
  rw [thm_grids_enumerate (by decide : 3 ≤ 3) hs]
  have hnum :
      3 * (3 - 1) ^ 2 * (3 - 2) * s * (s - 1) ^ 2 * (s - 2) =
        12 * (s * (s - 2) * (s - 1) ^ 2) := by
    norm_num
    ring
  rw [hnum, show 144 = 12 * 12 by rfl, Nat.mul_div_mul_left _ _ (by decide)]

end CaseR3S3

/-! ### 6. Erratum 1 Disproof and Omitted Case-3 Witness (`main.tex:155`) -/

section ErratumOne

/-- The grid `gp`-set count formula claimed in `arXiv:1907.04535` (`main.tex:155`) for
`r, s ≥ 3`, which omitted Case 3 (`|p_{P_r}(X)| = 4`, `|p_{P_s}(X)| = 3`). -/
@[expose] def paperGridFormula (r s : ℕ) : ℕ :=
  r * s * (r - 1) * (r - 2) * (s - 1) * (s - 2) * (r * (s - 3) + 7 - s) / 144

/-- Definitional expansion of `paperGridFormula`. -/
lemma paperGridFormula_def (r s : ℕ) :
    paperGridFormula r s =
      r * s * (r - 1) * (r - 2) * (s - 1) * (s - 2) * (r * (s - 3) + 7 - s) / 144 :=
  rfl

/-- Exact `gp`-set count for `P_4 □ P_4`: `gpSetCount (pathGraph 4 □ pathGraph 4) = 36`. -/
theorem erratum_grid_four_four_count :
    gpSetCount (pathGraph 4 □ pathGraph 4) = 36 := by
  rw [thm_grids_enumerate (by decide) (by decide)]
  norm_num

/-- At `r = 4, s = 4`, the paper's formula (`main.tex:155`) evaluates to `28`. -/
theorem erratum_paper_formula_four_four : paperGridFormula 4 4 = 28 := by
  rw [paperGridFormula_def]

/-- Erratum 1 disproof (`main.tex:155`): at `r = 4, s = 4`, `gpSetCount (pathGraph 4 □ pathGraph 4)`
equals `36`, contradicting the paper's formula value `28`. -/
theorem erratum_paper_formula_ne_four_four :
    gpSetCount (pathGraph 4 □ pathGraph 4) ≠
      4 * 4 * (4 - 1) * (4 - 2) * (4 - 1) * (4 - 2) * (4 * (4 - 3) + 7 - 4) / 144 := by
  rw [erratum_grid_four_four_count, ← paperGridFormula_def, erratum_paper_formula_four_four]
  decide

/-- An explicit Case-3 general position set `{(0, 1), (3, 1), (1, 0), (2, 3)}` in
`pathGraph 4 □ pathGraph 4` omitted by the proof of  (`main.tex:155,
166-189`). -/
@[expose] def omittedCaseThreeSet : Finset (Fin 4 × Fin 4) :=
  {((0 : Fin 4), (1 : Fin 4)), (3, 1), (1, 0), (2, 3)}

/-- Definitional expansion of `omittedCaseThreeSet`. -/
lemma omittedCaseThreeSet_def :
    omittedCaseThreeSet =
      ({((0 : Fin 4), (1 : Fin 4)), (3, 1), (1, 0), (2, 3)} : Finset (Fin 4 × Fin 4)) :=
  rfl

/-- `omittedCaseThreeSet` is a general position set in `pathGraph 4 □ pathGraph 4`. -/
theorem omittedCaseThreeSet_isGeneralPositionSet :
    (pathGraph 4 □ pathGraph 4).IsGeneralPositionSet
      (omittedCaseThreeSet : Set (Fin 4 × Fin 4)) := by
  have hset :
      (omittedCaseThreeSet : Set (Fin 4 × Fin 4)) =
        ({((0 : Fin 4), (1 : Fin 4)), (1, 0), (2, 3), (3, 1)} : Set (Fin 4 × Fin 4)) := by
    ext p
    simp only [omittedCaseThreeSet_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  exact isGP_of_coords_four (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `omittedCaseThreeSet` has cardinality `4` (equal to `gp(P_4 □ P_4)`). -/
theorem omittedCaseThreeSet_ncard :
    (omittedCaseThreeSet : Set (Fin 4 × Fin 4)).ncard = 4 := by
  rw [Set.ncard_coe_finset, omittedCaseThreeSet_def]
  decide

/-- The second-coordinate projection `p_{P_4}(omittedCaseThreeSet)` has cardinality `3`. -/
theorem omittedCaseThreeSet_image_snd_card :
    (omittedCaseThreeSet.image Prod.snd).card = 3 := by
  rw [omittedCaseThreeSet_def]
  decide

/-- The first-coordinate projection `p_{P_4}(omittedCaseThreeSet)` has cardinality `4`. -/
theorem omittedCaseThreeSet_image_fst_card :
    (omittedCaseThreeSet.image Prod.fst).card = 4 := by
  rw [omittedCaseThreeSet_def]
  decide

end ErratumOne

end Papers.arxiv_1907_04535
