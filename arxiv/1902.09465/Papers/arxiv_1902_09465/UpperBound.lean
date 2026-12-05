module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09465.Concentration
public import Papers.arxiv_1902_09465.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness, Sample Complexity, and Subspace Analysis (Theorem 1)

This module proves Lemma 4 (`lem:oneisbad`, Appendix A.1), Fact 5 (`fact:uneedy`, Appendix A.2),
Fact 6 (`fact:bound-T`, Appendix A.3), Theorem 1 (`thm:$k$-NN`, Section 6), the Section 4.1
partition-restoration bound (at most 4 swaps per iteration), and the Section 4.2 low-dimensional
incoherent subspace analysis from LeJeune, Baraniuk, and Heckel (`arXiv:1902.09465`).

## Main definitions

* `Papers.arxiv_1902_09465.explicitComplexityTerm`: per-arm explicit non-asymptotic sample
  complexity term `min(c log(n/δ) log(2 log(2/Δ)) / Δ^2, m)` (equal to `m` when `Δ = 0`).
* `Papers.arxiv_1902_09465.explicitSampleComplexity`: three-sum upper bound matching
  `N(x, X, h)` (`eq:sampcsimple`, `main.tex:458-470`).

## Main results

* `Papers.arxiv_1902_09465.lemma_oneisbad`: Lemma 4 (`lem:oneisbad`, all 9 rank regimes).
* `Papers.arxiv_1902_09465.fact_uneedy_general`, `Papers.arxiv_1902_09465.fact_uneedy_small`:
  Fact 5 (`fact:uneedy`) for both confidence bounds.
* `Papers.arxiv_1902_09465.fact_bound_T_general`,
  `Papers.arxiv_1902_09465.fact_bound_T_small`: Fact 6 (`fact:bound-T`).
* `Papers.arxiv_1902_09465.theorem_knn_general`,
  `Papers.arxiv_1902_09465.theorem_knn_small_delta`: Theorem 1 (`thm:$k$-NN`).
* `Papers.arxiv_1902_09465.subspace_inf_norm_le_half`,
  `Papers.arxiv_1902_09465.subspace_normalizedSqDist_eq`,
  `Papers.arxiv_1902_09465.subspace_gap_inv_sq_eq`: Section 4.2 incoherent subspace example.
-/

public section

namespace Papers.arxiv_1902_09465

open Finset MeasureTheory Real
open scoped BigOperators ENNReal

/-! ### 1. Pigeonhole Helpers and Lemma 4 (`lem:oneisbad`, Appendix A.1) -/

private theorem card_filter_lt_rank {n : ℕ} (d : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < r).card = r := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < r) =
      (Finset.univ.filter fun a : Fin n ↦ a.1 < r).image (Tuple.sort d) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi; exact ⟨(Tuple.sort d).symm i, hi, by simp⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  rw [heq, Finset.card_image_of_injective _ (Tuple.sort d).injective]
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin r)))
    (fun a ha ↦ ⟨a.1, (mem_filter.mp ha).2⟩) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
    (Fintype.card_fin r)
  · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro b _; exact ⟨⟨b.1, b.2.trans_le hr⟩, mem_filter.mpr ⟨mem_univ _, b.2⟩, rfl⟩

/-- At most `k + h` indices satisfy `d i < sortedDist d ⟨k + h, hkhn⟩`. -/
private theorem card_filter_lt_sortedDist_le {n k h : ℕ} (d : Fin n → ℝ) (hkhn : k + h < n) :
    (Finset.univ.filter fun i : Fin n ↦ d i < sortedDist d ⟨k + h, hkhn⟩).card ≤ k + h := by
  have hsub : (Finset.univ.filter fun i : Fin n ↦ d i < sortedDist d ⟨k + h, hkhn⟩) ⊆
      Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k + h := by
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ i, ?_⟩
    by_contra hge
    push Not at hge
    have hle : (⟨k + h, hkhn⟩ : Fin n) ≤ (Tuple.sort d).symm i := Fin.le_def.mpr (by dsimp; omega)
    have hmono := monotone_sortedDist d hle
    rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hmono
    linarith [hi.2]
  exact (Finset.card_le_card hsub).trans_eq (card_filter_lt_rank d hkhn.le)

/-- At most `n - k` indices satisfy `sortedDist d ⟨k - 1, _⟩ < d i`. -/
private theorem card_filter_gt_sortedDist_le {n k : ℕ} (d : Fin n → ℝ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k - 1, by omega⟩ < d i).card ≤ n - k := by
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k - 1, by omega⟩ < d i)
      (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_filter] at hi1 hi2
    have hle : (Tuple.sort d).symm i ≤ ⟨k - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hmono := monotone_sortedDist d hle
    rw [sortedDist_apply, Equiv.apply_symm_apply] at hmono
    linarith [hi1.2]
  have hsum : (Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k - 1, by omega⟩ < d i).card +
      (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [card_filter_lt_rank d hkn] at hsum
  omega

/-- Because `hatSFar` has size `n - (k + h)`, some `i ∈ hatSFar` satisfies
`d i ≤ sortedDist d ⟨k + h, hkhn⟩` (`main.tex:1033`). -/
private theorem exists_le_sortedDist_of_hatSFar {n k h : ℕ} (d dhat : Fin n → ℝ)
    (hkhn : k + h < n) :
    ∃ i ∈ hatSFar dhat k h, d i ≤ sortedDist d ⟨k + h, hkhn⟩ := by
  by_contra hall
  push Not at hall
  have hsub : hatSFar dhat k h ⊆
      Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k + h, hkhn⟩ < d i := by
    intro i hi; exact mem_filter.mpr ⟨mem_univ i, hall i hi⟩
  have hle := Finset.card_le_card hsub
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k + h, hkhn⟩ < d i)
      (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k + h + 1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [mem_filter] at hi1 hi2
    have h1 : (Tuple.sort d).symm i ≤ ⟨k + h, hkhn⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hmono := monotone_sortedDist d h1
    rw [sortedDist_apply, Equiv.apply_symm_apply] at hmono
    linarith [hi1.2]
  have hsum : (Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k + h, hkhn⟩ < d i).card +
      (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k + h + 1).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [card_filter_lt_rank d (by omega)] at hsum
  rw [hatSFar_card dhat hkhn.le] at hle
  omega

/-- If `b_2` has rank `< k`, then `hatSClose` (size `k`, not containing `b_2`) must contain some
item `r` with rank `≥ k`, hence `sortedDist d ⟨k - 1, _⟩ ≤ d r`. -/
private theorem exists_ge_sortedDist_of_not_mem_hatSClose {n k : ℕ} (d dhat : Fin n → ℝ)
    (hk : 1 ≤ k) (hkn : k ≤ n) {b : Fin n} (hb_rank : ((Tuple.sort d).symm b).1 < k)
    (hb_not : b ∉ hatSClose dhat k) :
    ∃ r ∈ hatSClose dhat k, sortedDist d ⟨k - 1, by omega⟩ ≤ d r := by
  by_contra hall
  push Not at hall
  have hsub : hatSClose dhat k ⊆
      (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort d).symm i).1 < k).erase b := by
    intro r hr
    rw [mem_erase, mem_filter]
    refine ⟨fun hrb ↦ hb_not (hrb ▸ hr), mem_univ r, ?_⟩
    by_contra hge
    push Not at hge
    have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ (Tuple.sort d).symm r :=
      Fin.le_def.mpr (by dsimp; omega)
    have hmono := monotone_sortedDist d hle
    rw [sortedDist_apply (a := (Tuple.sort d).symm r), Equiv.apply_symm_apply] at hmono
    linarith [hall r hr]
  have hle := Finset.card_le_card hsub
  rw [hatSClose_card dhat hkn, Finset.card_erase_of_mem
    (mem_filter.mpr ⟨mem_univ b, hb_rank⟩), card_filter_lt_rank d hkn] at hle
  omega

/-- Auxiliary contradiction (Case 4 of Appendix A.1, `main.tex:1040-1067`): if `α q_1 ≤ Δ / 4` and
`α b_2 ≤ Δ / 4` under `E_α`, then `termCond` must hold. -/
private theorem termCond_of_both_alpha_le {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n)
    (hconf : ∀ i : Fin n, |dhat i - d i| ≤ α i)
    (hq1_le : α (indexQ1 dhat α hk (by omega)) ≤
      (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) / 4)
    (hb2_le : α (indexB2 dhat α hkhn) ≤
      (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) / 4) :
    termCond dhat α hk hkhn := by
  classical
  by_contra hnot
  rw [termCond_iff] at hnot
  push Not at hnot
  set q1 := indexQ1 dhat α hk (by omega)
  set q2 := indexQ2 dhat α hkhn
  set b2 := indexB2 dhat α hkhn
  set γ := gammaMid d hk hkhn
  set Δ := sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩
  have hγ : γ = (sortedDist d ⟨k - 1, by omega⟩ + sortedDist d ⟨k + h, hkhn⟩) / 2 :=
    gammaMid_eq d hk hkhn
  have hα_mid : ∀ i ∈ insert q2 (hatSMid dhat k h), α i ≤ Δ / 4 := fun i hi ↦
    (le_indexB2 dhat α hkhn hi).trans hb2_le
  have hα_q2 : α q2 ≤ Δ / 4 := hα_mid q2 (Finset.mem_insert_self _ _)
  rcases lt_or_ge γ (dhat q1 + α q1) with hlt1 | hge1
  · -- Subcase 4a: `γ < dhat q1 + α q1` → `n - k + 1` arms have `d i > d_(k)`.
    have hgt : ∀ i ∈ insert q1 (hatSMid dhat k h ∪ hatSFar dhat k h),
        sortedDist d ⟨k - 1, by omega⟩ < d i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hmf
      · have hc := (abs_le.mp (hconf q1)).2
        linarith [hγ, hlt1, hq1_le]
      · rcases Finset.mem_union.mp hmf with hm | hf
        · have hd_le := dhat_le_of_mem_hatSClose_hatSMid
            (indexQ1_mem_hatSClose dhat α hk (by omega)) hm
          have hc := (abs_le.mp (hconf i)).2
          have hαi := hα_mid i (Finset.mem_insert_of_mem hm)
          linarith [hγ, hlt1, hq1_le]
        · have hd_le := dhat_le_of_mem_hatSClose_hatSFar
            (indexQ1_mem_hatSClose dhat α hk (by omega)) (indexQ2_mem_hatSFar dhat α hkhn)
          have hq2_le := indexQ2_le dhat α hkhn hf
          have hc := (abs_le.mp (hconf i)).2
          linarith [hγ, hlt1, hq1_le, hα_q2]
    have hq1_not : q1 ∉ hatSMid dhat k h ∪ hatSFar dhat k h := by
      intro hmem
      have hq1C := indexQ1_mem_hatSClose dhat α hk (by omega)
      rcases Finset.mem_union.mp hmem with hm | hf
      · exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSMid dhat k h) hq1C hm
      · exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSFar dhat k h) hq1C hf
    have hcard : (insert q1 (hatSMid dhat k h ∪ hatSFar dhat k h)).card = n - k + 1 := by
      rw [Finset.card_insert_of_notMem hq1_not,
        Finset.card_union_of_disjoint (disjoint_hatSMid_hatSFar dhat k h),
        hatSMid_card dhat hkhn.le, hatSFar_card dhat hkhn.le]
      omega
    have hsub : insert q1 (hatSMid dhat k h ∪ hatSFar dhat k h) ⊆
        Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k - 1, by omega⟩ < d i :=
      fun i hi ↦ mem_filter.mpr ⟨mem_univ i, hgt i hi⟩
    have hle := (Finset.card_le_card hsub).trans (card_filter_gt_sortedDist_le d hk (by omega))
    omega
  · -- Subcase 4b: `γ > dhat q2 - α q2` → `k + h + 1` arms have `d i < d_(k+1+h)`.
    have hgt2 : dhat q2 - α q2 < γ := lt_of_lt_of_le hnot hge1
    have hlt : ∀ i ∈ insert q2 (hatS dhat k h), d i < sortedDist d ⟨k + h, hkhn⟩ := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hS
      · have hc := (abs_le.mp (hconf q2)).1
        linarith [hγ, hgt2, hα_q2]
      · rw [hatS_eq_union] at hS
        rcases Finset.mem_union.mp hS with hc_mem | hm
        · have hd_le := dhat_le_of_mem_hatSClose_hatSFar
            (indexQ1_mem_hatSClose dhat α hk (by omega)) (indexQ2_mem_hatSFar dhat α hkhn)
          have hq1_ge := le_indexQ1 dhat α hk (by omega) hc_mem
          have hc := (abs_le.mp (hconf i)).1
          linarith [hγ, hgt2, hq1_le, hα_q2]
        · have hd_le := dhat_le_of_mem_hatSMid_hatSFar hm (indexQ2_mem_hatSFar dhat α hkhn)
          have hc := (abs_le.mp (hconf i)).1
          have hαi := hα_mid i (Finset.mem_insert_of_mem hm)
          linarith [hγ, hgt2, hα_q2]
    have hq2_not : q2 ∉ hatS dhat k h := by
      rw [hatS_eq_sdiff_hatSFar, mem_sdiff]
      exact fun hmem ↦ hmem.2 (indexQ2_mem_hatSFar dhat α hkhn)
    have hcard : (insert q2 (hatS dhat k h)).card = k + h + 1 := by
      rw [Finset.card_insert_of_notMem hq2_not, hatS_card dhat hkhn.le]
    have hsub : insert q2 (hatS dhat k h) ⊆
        Finset.univ.filter fun i : Fin n ↦ d i < sortedDist d ⟨k + h, hkhn⟩ :=
      fun i hi ↦ mem_filter.mpr ⟨mem_univ i, hlt i hi⟩
    have hle := (Finset.card_le_card hsub).trans (card_filter_lt_sortedDist_le d hkhn)
    omega

/-- Key bound for `b_2`: whenever `rank b_2 ≥ k` and `¬ IsBadArm ... b_2`, we have `α b_2 ≤ Δ / 4`
(combining Cases 2 and 3 of Appendix A.1, `main.tex:1014, 1027-1038`). -/
private theorem alpha_b2_le_of_rank_ge_k {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n)
    (hconf : ∀ i : Fin n, |dhat i - d i| ≤ α i)
    (hrank : k ≤ ((Tuple.sort d).symm (indexB2 dhat α hkhn)).1)
    (hgood : ¬ IsBadArm d dhat α hk hkhn (indexB2 dhat α hkhn)) :
    α (indexB2 dhat α hkhn) ≤
      (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) / 4 := by
  set b2 := indexB2 dhat α hkhn
  by_cases hfar : k + h ≤ ((Tuple.sort d).symm b2).1
  · rw [isBadArm_of_rank_ge hk hkhn hfar] at hgood
    push Not at hgood
    obtain ⟨i, hiF, hi_le⟩ := exists_le_sortedDist_of_hatSFar d dhat hkhn
    have hd_b2 := dhat_indexB2_le_indexQ2 dhat α hkhn
    have hα_q2 := alpha_indexQ2_le_indexB2 dhat α hkhn
    have hq2_le := indexQ2_le dhat α hkhn hiF
    have hci := (abs_le.mp (hconf i)).2
    have hγ := gammaMid_eq d hk hkhn
    linarith
  · rw [isBadArm_of_rank_mid hk hkhn hrank (by omega)] at hgood
    push Not at hgood
    exact hgood

/-- **Lemma 4 (`lem:oneisbad`, `main.tex:605-609`, Appendix A.1 `main.tex:986-1071`)**:
if `|d̂_i - d_i| ≤ α_i` and `0 ≤ α_i` for all `i`, and the termination condition fails, then
either `q_1` or `b_2` is bad. Covers all 9 rank regimes without assuming `α_i > 0` or `Δ > 0`. -/
theorem lemma_oneisbad {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n)
    (hconf : ∀ i : Fin n, |dhat i - d i| ≤ α i)
    (hα : ∀ i : Fin n, 0 ≤ α i)
    (hnot : ¬ termCond dhat α hk hkhn) :
    IsBadArm d dhat α hk hkhn (indexQ1 dhat α hk (by omega)) ∨
      IsBadArm d dhat α hk hkhn (indexB2 dhat α hkhn) := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨hgood_q1, hgood_b2⟩ := hboth
  set q1 := indexQ1 dhat α hk (by omega)
  set q2 := indexQ2 dhat α hkhn
  set b2 := indexB2 dhat α hkhn
  set γ := gammaMid d hk hkhn
  set Δ := sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩
  have hγ : γ = (sortedDist d ⟨k - 1, by omega⟩ + sortedDist d ⟨k + h, hkhn⟩) / 2 :=
    gammaMid_eq d hk hkhn
  have hΔ_nonneg : 0 ≤ Δ := by
    have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k + h, hkhn⟩ := Fin.le_def.mpr (by dsimp; omega)
    linarith [monotone_sortedDist d hle]
  have hnot' : dhat q2 - α q2 < dhat q1 + α q1 := by
    rw [termCond_iff] at hnot; linarith
  have hb2_not_close : b2 ∉ hatSClose dhat k := by
    intro hmem
    rcases Finset.mem_insert.mp (indexB2_mem dhat α hkhn) with heq | hm
    · dsimp only [b2] at hmem
      rw [heq] at hmem
      exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSFar dhat k h) hmem
        (indexQ2_mem_hatSFar dhat α hkhn)
    · exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSMid dhat k h) hmem hm
  by_cases hq1_close : ((Tuple.sort d).symm q1).1 < k
  · -- Regime 1: `rank q1 < k`.
    rw [isBadArm_of_rank_lt hk hkhn hq1_close] at hgood_q1
    push Not at hgood_q1
    by_cases hb2_close : ((Tuple.sort d).symm b2).1 < k
    · -- Subcase (close, close): deduce `α q1 ≤ Δ/4` and `α b2 ≤ Δ/4`, then invoke Case 4!
      rw [isBadArm_of_rank_lt hk hkhn hb2_close] at hgood_b2
      push Not at hgood_b2
      obtain ⟨r, hrC, hr_ge⟩ :=
        exists_ge_sortedDist_of_not_mem_hatSClose d dhat hk (by omega) hb2_close hb2_not_close
      have hcr := (abs_le.mp (hconf r)).1
      have hq1_ge := le_indexQ1 dhat α hk (by omega) hrC
      have hd_le := dhat_indexQ1_le_indexB2 dhat α hk hkhn
      have hα_q1 : α q1 ≤ Δ / 4 := by linarith [hγ, hgood_q1, hq1_ge, hcr, hr_ge]
      have hα_b2 : α b2 ≤ Δ / 4 := by linarith [hγ, hgood_q1, hgood_b2, hq1_ge, hcr, hr_ge, hd_le]
      exact hnot (termCond_of_both_alpha_le hk hkhn hconf hα_q1 hα_b2)
    · -- Subcase (close, rank ≥ k): `α b2 ≤ Δ/4`, then Case 2 (`main.tex:1006-1025`).
      have hα_b2 := alpha_b2_le_of_rank_ge_k hk hkhn hconf (not_lt.mp hb2_close) hgood_b2
      have hα_mid : ∀ j ∈ insert q2 (hatSMid dhat k h), α j ≤ Δ / 4 := fun j hj ↦
        (le_indexB2 dhat α hkhn hj).trans hα_b2
      have hα_q2 : α q2 ≤ Δ / 4 := hα_mid q2 (Finset.mem_insert_self _ _)
      by_cases hzero : Δ = 0 ∧ α q1 = 0
      · have hα_q2_zero : α q2 = 0 := le_antisymm (by linarith [hα_q2, hzero.1]) (hα q2)
        have hd_le := dhat_le_of_mem_hatSClose_hatSFar
          (indexQ1_mem_hatSClose dhat α hk (by omega)) (indexQ2_mem_hatSFar dhat α hkhn)
        linarith [hnot', hzero.2, hα_q2_zero]
      · have hpos_or : 0 < Δ ∨ 0 < α q1 := by
          rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔp
          · rcases eq_or_lt_of_le (hα q1) with hq0 | hqp
            · exact absurd ⟨hΔ0.symm, hq0.symm⟩ hzero
            · exact Or.inr hqp
          · exact Or.inl hΔp
        have hlt : ∀ i ∈ insert q2 (hatS dhat k h), d i < sortedDist d ⟨k + h, hkhn⟩ := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hS
          · have hci := (abs_le.mp (hconf q2)).1
            linarith [hγ, hgood_q1, hnot', hα_q2, hα q1]
          · rw [hatS_eq_union] at hS
            rcases Finset.mem_union.mp hS with hc_mem | hm
            · have hq1_ge := le_indexQ1 dhat α hk (by omega) hc_mem
              have hci := (abs_le.mp (hconf i)).1
              rcases hpos_or with hΔp | hqp <;> linarith [hγ, hgood_q1, hα q1, hΔ_nonneg]
            · have hd_le := dhat_le_of_mem_hatSMid_hatSFar hm (indexQ2_mem_hatSFar dhat α hkhn)
              have hci := (abs_le.mp (hconf i)).1
              have hαi := hα_mid i (Finset.mem_insert_of_mem hm)
              linarith [hγ, hgood_q1, hnot', hα_q2, hα q1]
        have hq2_not : q2 ∉ hatS dhat k h := by
          rw [hatS_eq_sdiff_hatSFar, mem_sdiff]
          exact fun hmem ↦ hmem.2 (indexQ2_mem_hatSFar dhat α hkhn)
        have hcard : (insert q2 (hatS dhat k h)).card = k + h + 1 := by
          rw [Finset.card_insert_of_notMem hq2_not, hatS_card dhat hkhn.le]
        have hsub : insert q2 (hatS dhat k h) ⊆
            Finset.univ.filter fun i : Fin n ↦ d i < sortedDist d ⟨k + h, hkhn⟩ :=
          fun i hi ↦ mem_filter.mpr ⟨mem_univ i, hlt i hi⟩
        have hle := (Finset.card_le_card hsub).trans (card_filter_lt_sortedDist_le d hkhn)
        omega
  · by_cases hq1_far : k + h ≤ ((Tuple.sort d).symm q1).1
    · -- Regime 2: `k + h ≤ rank q1`.
      rw [isBadArm_of_rank_ge hk hkhn hq1_far] at hgood_q1
      push Not at hgood_q1
      by_cases hb2_close : ((Tuple.sort d).symm b2).1 < k
      · -- Subcase (far, close): `γ + 3α q1 ≤ dhat q1 ≤ dhat b2 ≤ γ - 3α b2` → `α q1 = α b2 = 0`.
        rw [isBadArm_of_rank_lt hk hkhn hb2_close] at hgood_b2
        push Not at hgood_b2
        have hd_le := dhat_indexQ1_le_indexB2 dhat α hk hkhn
        have hq1_z : α q1 = 0 := by linarith [hα q1, hα b2, hgood_q1, hgood_b2, hd_le]
        have hb2_z : α b2 = 0 := by linarith [hα q1, hα b2, hgood_q1, hgood_b2, hd_le]
        exact hnot (termCond_of_alpha_zero hk hkhn hα hq1_z hb2_z)
      · -- Subcase (far, rank ≥ k): `α b2 ≤ Δ/4`, and `n - k + 1` arms have `d i > d_(k)`.
        have hα_b2 := alpha_b2_le_of_rank_ge_k hk hkhn hconf (not_lt.mp hb2_close) hgood_b2
        have hα_mid : ∀ j ∈ insert q2 (hatSMid dhat k h), α j ≤ Δ / 4 := fun j hj ↦
          (le_indexB2 dhat α hkhn hj).trans hα_b2
        have hα_q2 : α q2 ≤ Δ / 4 := hα_mid q2 (Finset.mem_insert_self _ _)
        by_cases hzero : Δ = 0 ∧ α q1 = 0
        · have hα_q2_zero : α q2 = 0 := le_antisymm (by linarith [hα_q2, hzero.1]) (hα q2)
          have hd_le := dhat_le_of_mem_hatSClose_hatSFar
            (indexQ1_mem_hatSClose dhat α hk (by omega)) (indexQ2_mem_hatSFar dhat α hkhn)
          linarith [hnot', hzero.2, hα_q2_zero]
        · have hpos_or : 0 < Δ ∨ 0 < α q1 := by
            rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔp
            · rcases eq_or_lt_of_le (hα q1) with hq0 | hqp
              · exact absurd ⟨hΔ0.symm, hq0.symm⟩ hzero
              · exact Or.inr hqp
            · exact Or.inl hΔp
          have hgt : ∀ i ∈ insert q1 (hatSMid dhat k h ∪ hatSFar dhat k h),
              sortedDist d ⟨k - 1, by omega⟩ < d i := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hmf
            · have hci := (abs_le.mp (hconf q1)).2
              rcases hpos_or with hΔp | hqp <;> linarith [hγ, hgood_q1, hα q1, hΔ_nonneg]
            · rcases Finset.mem_union.mp hmf with hm | hf
              · have hd_le := dhat_le_of_mem_hatSClose_hatSMid
                  (indexQ1_mem_hatSClose dhat α hk (by omega)) hm
                have hci := (abs_le.mp (hconf i)).2
                have hαi := hα_mid i (Finset.mem_insert_of_mem hm)
                rcases hpos_or with hΔp | hqp <;> linarith [hγ, hgood_q1, hα q1, hΔ_nonneg]
              · have hd_le := dhat_le_of_mem_hatSClose_hatSFar
                  (indexQ1_mem_hatSClose dhat α hk (by omega)) (indexQ2_mem_hatSFar dhat α hkhn)
                have hq2_le := indexQ2_le dhat α hkhn hf
                have hci := (abs_le.mp (hconf i)).2
                rcases hpos_or with hΔp | hqp <;>
                  linarith [hγ, hgood_q1, hα q1, hα_q2, hΔ_nonneg]
          have hq1_not : q1 ∉ hatSMid dhat k h ∪ hatSFar dhat k h := by
            intro hmem
            have hq1C := indexQ1_mem_hatSClose dhat α hk (by omega)
            rcases Finset.mem_union.mp hmem with hm | hf
            · exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSMid dhat k h) hq1C hm
            · exact Finset.disjoint_left.mp (disjoint_hatSClose_hatSFar dhat k h) hq1C hf
          have hcard : (insert q1 (hatSMid dhat k h ∪ hatSFar dhat k h)).card = n - k + 1 := by
            rw [Finset.card_insert_of_notMem hq1_not,
              Finset.card_union_of_disjoint (disjoint_hatSMid_hatSFar dhat k h),
              hatSMid_card dhat hkhn.le, hatSFar_card dhat hkhn.le]
            omega
          have hsub : insert q1 (hatSMid dhat k h ∪ hatSFar dhat k h) ⊆
              Finset.univ.filter fun i : Fin n ↦ sortedDist d ⟨k - 1, by omega⟩ < d i :=
            fun i hi ↦ mem_filter.mpr ⟨mem_univ i, hgt i hi⟩
          have hle := (Finset.card_le_card hsub).trans
            (card_filter_gt_sortedDist_le d hk (by omega))
          omega
    · -- Regime 3: `k ≤ rank q1 < k + h` → `α q1 ≤ Δ/4`, and `α b2 ≤ Δ/4` in both subcases!
      rw [isBadArm_of_rank_mid hk hkhn (by omega) (by omega)] at hgood_q1
      push Not at hgood_q1
      by_cases hb2_close : ((Tuple.sort d).symm b2).1 < k
      · rw [isBadArm_of_rank_lt hk hkhn hb2_close] at hgood_b2
        push Not at hgood_b2
        obtain ⟨r, hrC, hr_ge⟩ :=
          exists_ge_sortedDist_of_not_mem_hatSClose d dhat hk (by omega) hb2_close hb2_not_close
        have hcr := (abs_le.mp (hconf r)).1
        have hq1_ge := le_indexQ1 dhat α hk (by omega) hrC
        have hd_le := dhat_indexQ1_le_indexB2 dhat α hk hkhn
        have hα_b2 : α b2 ≤ Δ / 4 := by
          linarith [hγ, hgood_q1, hgood_b2, hq1_ge, hcr, hr_ge, hd_le]
        exact hnot (termCond_of_both_alpha_le hk hkhn hconf hgood_q1 hα_b2)
      · have hα_b2 := alpha_b2_le_of_rank_ge_k hk hkhn hconf (not_lt.mp hb2_close) hgood_b2
        exact hnot (termCond_of_both_alpha_le hk hkhn hconf hgood_q1 hα_b2)

/-! ### 2. Monotonicity of Confidence Radii and Fact 5 (`fact:uneedy`, Appendix A.2) -/

/-- Core calculation of Fact 5 (`fact:uneedy`, `main.tex:1073-1083`): if `|d̂_i - d_i| ≤ α_i` and
`α_i ≤ Δ_i / 8`, then arm `i` is not bad. -/
theorem not_isBadArm_of_alpha_le_gap_div_eight {n : ℕ} {d dhat α : Fin n → ℝ} {k h : ℕ}
    (hk : 1 ≤ k) (hkhn : k + h < n) {i : Fin n}
    (hconf : |dhat i - d i| ≤ α i)
    (hα : α i ≤ armGap d hk hkhn i / 8) :
    ¬ IsBadArm d dhat α hk hkhn i := by
  have hc := abs_le.mp hconf
  have hγ := gammaMid_eq d hk hkhn
  by_cases h1 : ((Tuple.sort d).symm i).1 < k
  · rw [isBadArm_of_rank_lt hk hkhn h1]
    rw [armGap_of_rank_lt hk hkhn h1] at hα
    have hle : (Tuple.sort d).symm i ≤ ⟨k - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hdi : d i ≤ sortedDist d ⟨k - 1, by omega⟩ := by
      have hm := monotone_sortedDist d hle
      rwa [sortedDist_apply, Equiv.apply_symm_apply] at hm
    linarith [hc.2]
  · by_cases h2 : k + h ≤ ((Tuple.sort d).symm i).1
    · rw [isBadArm_of_rank_ge hk hkhn h2]
      rw [armGap_of_rank_ge hk hkhn h2] at hα
      have hle : (⟨k + h, hkhn⟩ : Fin n) ≤ (Tuple.sort d).symm i :=
        Fin.le_def.mpr (by dsimp; omega)
      have hdi : sortedDist d ⟨k + h, hkhn⟩ ≤ d i := by
        have hm := monotone_sortedDist d hle
        rwa [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm
      linarith [hc.1]
    · rw [isBadArm_of_rank_mid hk hkhn (by omega) (by omega)]
      rw [armGap_of_rank_mid hk hkhn (by omega) (by omega)] at hα
      have hgap := armGap_nonneg d hk hkhn i
      rw [armGap_of_rank_mid hk hkhn (by omega) (by omega)] at hgap
      linarith

/-- Elementary numeric bound `2 ≤ log 20` (since `e^2 < 9 < 20`). -/
private theorem two_le_log_twenty : (2 : ℝ) ≤ Real.log 20 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [he2]; nlinarith [Real.exp_pos 1]

/-- Monotonicity of `alphaRadius betaGeneral δ'` on `1 ≤ u ≤ v` (`δ' ∈ (0, 1]`). -/
theorem alphaRadius_betaGeneral_antitone {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    alphaRadius betaGeneral δ' v ≤ alphaRadius betaGeneral δ' u := by
  suffices hstep : ∀ w : ℕ, 1 ≤ w →
      betaGeneral (w + 1) δ' / ((w + 1 : ℕ) : ℝ) ≤ betaGeneral w δ' / (w : ℝ) by
    have hdiv : betaGeneral v δ' / (v : ℝ) ≤ betaGeneral u δ' / (u : ℝ) := by
      induction huv with
      | refl => exact le_rfl
      | @step w hw ih => exact (hstep w (hu.trans hw)).trans ih
    rw [alphaRadius_eq, alphaRadius_eq]
    refine Real.sqrt_le_sqrt ?_
    have : 2 * betaGeneral v δ' / (v : ℝ) = 2 * (betaGeneral v δ' / (v : ℝ)) := by ring
    have : 2 * betaGeneral u δ' / (u : ℝ) = 2 * (betaGeneral u δ' / (u : ℝ)) := by ring
    linarith
  intro w hw
  rw [betaGeneral_eq, betaGeneral_eq]
  have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hw1R : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hw1R hwR]
  have hlog112 : (1 : ℝ) / 10 ≤ Real.log ((28 : ℝ) / 25) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (28 : ℝ) / 25)]
  rcases Nat.eq_or_lt_of_le hw with rfl | hw2
  · -- Base step `w = 1 → 2`: `125 * log(2.24) / δ' ≤ (125 * log(1.12) / δ') ^ 2`.
    push_cast
    have h112_pos : 0 < Real.log ((28 : ℝ) / 25) := by linarith
    have h224_le : Real.log ((28 : ℝ) / 25 * 2) ≤ 31 / 25 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (28 : ℝ) / 25 * 2)
      linarith
    have h224_pos : 0 < Real.log ((28 : ℝ) / 25 * 2) := Real.log_pos (by norm_num)
    have hmain : 125 * Real.log ((28 : ℝ) / 25 * 2) / δ' ≤
        (125 * Real.log ((28 : ℝ) / 25) / δ') ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
      have hsq : (125 * Real.log ((28 : ℝ) / 25)) ^ 2 ≥ (125 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hmul : 125 * Real.log ((28 : ℝ) / 25 * 2) * δ' ≤ 125 * (31 / 25) * 1 := by
        nlinarith [hδ0, hδ1, h224_le, h224_pos]
      nlinarith [hδ0]
    have hlog := Real.log_le_log (by positivity) hmain
    rw [Real.log_pow] at hlog
    simp only [Nat.cast_ofNat, mul_one] at hlog ⊢
    linarith
  · -- Inductive step `w ≥ 2`: `w * log(log(1.12*(w+1)) / log(1.12*w)) ≤ log(125*log(1.12*w)/δ')`.
    have hw2R : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    have ha_pos : (0 : ℝ) < (28 : ℝ) / 25 * (w : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ) := by positivity
    have hlog_a_ge : (1 : ℝ) / 2 ≤ Real.log ((28 : ℝ) / 25 * (w : ℝ)) := by
      have h1 : (28 : ℝ) / 25 * (w : ℝ) ≥ 56 / 25 := by linarith
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (56 : ℝ) / 25)
      have h3 := Real.log_le_log (by norm_num) h1
      linarith
    have hlog_a_pos : 0 < Real.log ((28 : ℝ) / 25 * (w : ℝ)) := by linarith
    have hlog_b_pos : 0 < Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) :=
      lt_of_lt_of_le hlog_a_pos (Real.log_le_log ha_pos (by push_cast; linarith))
    have hdiff_log : Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) -
        Real.log ((28 : ℝ) / 25 * (w : ℝ)) ≤ 1 / (w : ℝ) := by
      rw [← Real.log_div hb_pos.ne' ha_pos.ne']
      have hratio : (28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ) / ((28 : ℝ) / 25 * (w : ℝ)) =
          1 + 1 / (w : ℝ) := by push_cast; field_simp
      rw [hratio]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (w : ℝ))]
    have hratio_log : Real.log (Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) /
        Real.log ((28 : ℝ) / 25 * (w : ℝ))) ≤
        1 / ((w : ℝ) * Real.log ((28 : ℝ) / 25 * (w : ℝ))) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hlog_b_pos hlog_a_pos)
      have hsub : Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) /
          Real.log ((28 : ℝ) / 25 * (w : ℝ)) - 1 ≤
          1 / ((w : ℝ) * Real.log ((28 : ℝ) / 25 * (w : ℝ))) := by
        rw [div_sub_one hlog_a_pos.ne', div_le_div_iff₀ hlog_a_pos (by positivity)]
        have hmul_w : (Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) -
            Real.log ((28 : ℝ) / 25 * (w : ℝ))) * (w : ℝ) ≤ 1 :=
          (le_div_iff₀ hwR).mp hdiff_log
        have := mul_le_mul_of_nonneg_right hmul_w hlog_a_pos.le
        linarith
      exact hle.trans hsub
    have hlhs : (w : ℝ) * (Real.log (125 * Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) / δ') -
        Real.log (125 * Real.log ((28 : ℝ) / 25 * (w : ℝ)) / δ')) ≤ 2 := by
      have hdiv_eq : 125 * Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) / δ' /
          (125 * Real.log ((28 : ℝ) / 25 * (w : ℝ)) / δ') =
          Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) /
            Real.log ((28 : ℝ) / 25 * (w : ℝ)) := by field_simp
      rw [← Real.log_div (by positivity) (by positivity), hdiv_eq]
      calc (w : ℝ) * Real.log (Real.log ((28 : ℝ) / 25 * ((w + 1 : ℕ) : ℝ)) /
              Real.log ((28 : ℝ) / 25 * (w : ℝ)))
          ≤ (w : ℝ) * (1 / ((w : ℝ) * Real.log ((28 : ℝ) / 25 * (w : ℝ)))) :=
            mul_le_mul_of_nonneg_left hratio_log hwR.le
        _ = 1 / Real.log ((28 : ℝ) / 25 * (w : ℝ)) := by field_simp
        _ ≤ 2 := by rw [div_le_iff₀ hlog_a_pos]; linarith
    have hrhs : (2 : ℝ) ≤ Real.log (125 * Real.log ((28 : ℝ) / 25 * (w : ℝ)) / δ') := by
      have harg : (20 : ℝ) ≤ 125 * Real.log ((28 : ℝ) / 25 * (w : ℝ)) / δ' := by
        rw [le_div_iff₀ hδ0]; nlinarith
      exact two_le_log_twenty.trans (Real.log_le_log (by norm_num) harg)
    push_cast at hlhs ⊢
    linarith

/-- Monotonicity of `alphaRadius betaSmall δ'` on `1 ≤ u ≤ v` (`δ' ∈ (0, 0.05]`). -/
theorem alphaRadius_betaSmall_antitone {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ (1 : ℝ) / 20)
    {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    alphaRadius betaSmall δ' v ≤ alphaRadius betaSmall δ' u := by
  suffices hstep : ∀ w : ℕ, 1 ≤ w →
      betaSmall (w + 1) δ' / ((w + 1 : ℕ) : ℝ) ≤ betaSmall w δ' / (w : ℝ) by
    have hdiv : betaSmall v δ' / (v : ℝ) ≤ betaSmall u δ' / (u : ℝ) := by
      induction huv with
      | refl => exact le_rfl
      | @step w hw ih => exact (hstep w (hu.trans hw)).trans ih
    rw [alphaRadius_eq, alphaRadius_eq]
    refine Real.sqrt_le_sqrt ?_
    have : 2 * betaSmall v δ' / (v : ℝ) = 2 * (betaSmall v δ' / (v : ℝ)) := by ring
    have : 2 * betaSmall u δ' / (u : ℝ) = 2 * (betaSmall u δ' / (u : ℝ)) := by ring
    linarith
  intro w hw
  have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hw1R : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hw1R hwR, betaSmall_eq, betaSmall_eq]
  have hL_ge : (2 : ℝ) ≤ Real.log (1 / δ') :=
    two_le_log_twenty.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).mpr (by linarith)))
  have hlogw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast hw)
  have hlogw1_nn : 0 ≤ Real.log ((w + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos w)
  have hdiff : Real.log (1 + Real.log ((w + 1 : ℕ) : ℝ)) - Real.log (1 + Real.log (w : ℝ)) ≤
      1 / (w : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : (0 : ℝ) < 1 + Real.log ((w + 1 : ℕ) : ℝ))
        (by linarith : (0 : ℝ) < 1 + Real.log (w : ℝ)))
    have hlog_step : Real.log ((w + 1 : ℕ) : ℝ) - Real.log (w : ℝ) ≤ 1 / (w : ℝ) := by
      rw [← Real.log_div hw1R.ne' hwR.ne', show ((w + 1 : ℕ) : ℝ) / (w : ℝ) = 1 + 1 / (w : ℝ) by
        push_cast; field_simp]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (w : ℝ))]
    have h2 : (1 + Real.log ((w + 1 : ℕ) : ℝ)) / (1 + Real.log (w : ℝ)) - 1 ≤ 1 / (w : ℝ) := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      have hpos1 : (0 : ℝ) ≤ 1 / (w : ℝ) := by positivity
      nlinarith
    exact h1.trans h2
  have hlogL_nn : 0 ≤ Real.log (Real.log (1 / δ')) := Real.log_nonneg (by linarith)
  have hlogU_nn : 0 ≤ Real.log (1 + Real.log (w : ℝ)) := Real.log_nonneg (by linarith)
  have hw_mul : (w : ℝ) * (Real.log (1 + Real.log ((w + 1 : ℕ) : ℝ)) -
      Real.log (1 + Real.log (w : ℝ))) ≤ 1 := by
    calc (w : ℝ) * (Real.log (1 + Real.log ((w + 1 : ℕ) : ℝ)) - Real.log (1 + Real.log (w : ℝ)))
        ≤ (w : ℝ) * (1 / (w : ℝ)) := mul_le_mul_of_nonneg_left hdiff hwR.le
      _ = 1 := mul_one_div_cancel hwR.ne'
  push_cast at hw_mul ⊢
  linarith

/-- **Fact 5 (`fact:uneedy`, `main.tex:632-635`, Appendix A.2 `main.tex:1073-1083`)**:
for any antitone confidence radius `α`, on `EventAlpha`, once
`T_i ≥ cappedTildeT m α (armGap i)`, arm `i` cannot be bad. -/
theorem fact_uneedy {n m : ℕ} (hm : 1 ≤ m) {d : Fin n → ℝ} {Y : Fin n → ℕ → ℝ}
    {α : ℕ → ℝ}
    (hα_anti : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → α v ≤ α u)
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (hE : EventAlpha d Y α) {T : Fin n → ℕ} (hT1 : ∀ j, 1 ≤ T j) {i : Fin n}
    (hTi : cappedTildeT m α (armGap d hk hkhn i) ≤ T i) :
    ¬ IsBadArm d (effEmpiricalDist m d Y T) (fun j ↦ effAlpha m α (T j)) hk hkhn i := by
  have hgap_nn := armGap_nonneg d hk hkhn i
  have ⟨hct1, hct_le⟩ := cappedTildeT_spec hm α hgap_nn
  have hα_le : effAlpha m α (T i) ≤ armGap d hk hkhn i / 8 := by
    by_cases hlt : T i < m
    · have hct_lt : cappedTildeT m α (armGap d hk hkhn i) < m := lt_of_le_of_lt hTi hlt
      rw [effAlpha_of_lt α hlt]
      rw [effAlpha_of_lt α hct_lt] at hct_le
      exact (hα_anti hct1 hTi).trans hct_le
    · rw [effAlpha_of_ge α (not_lt.mp hlt)]
      linarith
  exact not_isBadArm_of_alpha_le_gap_div_eight hk hkhn
    (abs_effEmpiricalDist_sub_le hE hT1 i) hα_le

/-! ### 3. Fact 6 (`fact:bound-T`, Appendix A.3 `main.tex:675-685, 1084-1128`) -/

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem quarter_le_log_two_log_two_div {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (1 : ℝ) / 4 ≤ Real.log (2 * Real.log (2 / Δ)) := by
  have h2Δ : (2 : ℝ) ≤ 2 / Δ := (le_div_iff₀ hΔ0).mpr (by linarith)
  have hD : (0.6931471803 : ℝ) < Real.log (2 / Δ) :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) h2Δ)
  have h2D : (4 : ℝ) / 3 ≤ 2 * Real.log (2 / Δ) := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 2 * Real.log (2 / Δ))
  have hinv : (2 * Real.log (2 / Δ))⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Existence witness for Fact 6 (`betaGeneral`): `u = ⌊B⌋` satisfies `1 ≤ u`,
`alphaRadius betaGeneral (δ / n) u ≤ Δ / 8`, and `u ≤ B`. -/
private theorem exists_alphaRadius_betaGeneral_le {n : ℕ} (hn : 2 ≤ n) {δ Δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    ∃ u : ℕ, 1 ≤ u ∧ alphaRadius betaGeneral (δ / (n : ℝ)) u ≤ Δ / 8 ∧
      (u : ℝ) ≤ 60000 * Real.log ((n : ℝ) / δ) * (Real.log (2 * Real.log (2 / Δ)) / Δ ^ 2) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L := Real.log ((n : ℝ) / δ)
  set D := Real.log (2 / Δ)
  set B := 60000 * L * (Real.log (2 * D) / Δ ^ 2)
  have hL_ge : (1 : ℝ) / 2 ≤ L := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  have hD_ge : (1 : ℝ) / 2 ≤ D := by
    have h1 : (2 : ℝ) ≤ 2 / Δ := (le_div_iff₀ hΔ0).mpr (by linarith)
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  have hlog2D_ge : (1 : ℝ) / 4 ≤ Real.log (2 * D) := quarter_le_log_two_log_two_div hΔ0 hΔ1
  have hΔsq_le : Δ ^ 2 ≤ 1 := by nlinarith
  have hB_ge : (7500 : ℝ) ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) / 4 ≤ Real.log (2 * D) / Δ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hΔ0)]
      nlinarith
    nlinarith
  set u := Nat.floor B
  have hu_ge_two : 2 ≤ u := by
    rw [Nat.le_floor_iff (by linarith)]
    norm_num; linarith
  have hu_le_B : (u : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_half_le_u : B / 2 ≤ (u : ℝ) := by
    have hlt := Nat.lt_floor_add_one B
    linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hα_le : alphaRadius betaGeneral (δ / (n : ℝ)) u ≤ Δ / 8 := by
    rw [alphaRadius_eq, Real.sqrt_le_left (by positivity), betaGeneral_eq, div_le_iff₀ hu_pos]
    have hgoal_iff :
        256 * Real.log (125 * Real.log ((28 : ℝ) / 25 * (u : ℝ)) / (δ / (n : ℝ))) ≤
          Δ ^ 2 * (u : ℝ) →
        2 * (2 * Real.log (125 * Real.log ((28 : ℝ) / 25 * (u : ℝ)) / (δ / (n : ℝ)))) ≤
          (Δ / 8) ^ 2 * (u : ℝ) := by intro h; linarith
    refine hgoal_iff ?_
    have hlog2D_le : Real.log (2 * D) ≤ 2 * D := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * D)]
    have harg1_le : (28 : ℝ) / 25 * (u : ℝ) ≤ 2 ^ 15 * L * (2 * D) * (2 / Δ) ^ 2 := by
      have h1 : (28 : ℝ) / 25 * (u : ℝ) ≤ 16800 * L * Real.log (2 * D) * (2 / Δ) ^ 2 := by
        have hrew : 16800 * L * Real.log (2 * D) * (2 / Δ) ^ 2 = (28 : ℝ) / 25 * B := by
          dsimp only [B]; ring
        rw [hrew]
        linarith
      have h2 : 16800 * L * Real.log (2 * D) ≤ 2 ^ 15 * L * (2 * D) := by
        nlinarith [hlog2D_le, hL_ge, hD_ge]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hlog_u_pos : 0 < Real.log ((28 : ℝ) / 25 * (u : ℝ)) := by
      have hu2R : (2 : ℝ) ≤ (u : ℝ) := Nat.ofNat_le_cast.mpr hu_ge_two
      exact Real.log_pos (by linarith)
    have hlog_u_le : Real.log ((28 : ℝ) / 25 * (u : ℝ)) ≤ 64 * L * (2 * D) := by
      have h1 := Real.log_le_log (by positivity) harg1_le
      have hrhs_log : Real.log (2 ^ 15 * L * (2 * D) * (2 / Δ) ^ 2) =
          15 * Real.log 2 + Real.log L + Real.log (2 * D) + 2 * D := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast; rfl
      rw [hrhs_log] at h1
      have hlogL : Real.log L ≤ L := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
      have h2D_ge1 : (1 : ℝ) ≤ 2 * D := by linarith
      have hLD : (1 : ℝ) / 2 ≤ L * (2 * D) := by nlinarith
      have hL_le : L ≤ L * (2 * D) := by nlinarith
      have h2D_le : 2 * D ≤ 2 * (L * (2 * D)) := by nlinarith
      linarith [h1, log_two_le_one, hlogL, hlog2D_le]
    have hlog_log_u : Real.log (Real.log ((28 : ℝ) / 25 * (u : ℝ))) ≤
        6 + L + Real.log (2 * D) := by
      have h1 := Real.log_le_log hlog_u_pos hlog_u_le
      have hrhs_log : Real.log (64 * L * (2 * D)) =
          6 * Real.log 2 + Real.log L + Real.log (2 * D) := by
        rw [show (64 : ℝ) * L * (2 * D) = (2 ^ 6 : ℝ) * L * (2 * D) by norm_num,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; rfl
      rw [hrhs_log] at h1
      have hlogL : Real.log L ≤ L := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
      linarith [h1, log_two_le_one, hlogL]
    have hlog125 : Real.log 125 ≤ 7 := by
      have h1 : Real.log 125 ≤ Real.log ((2 : ℝ) ^ 7) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [log_two_le_one]
    have hbig : Real.log (125 * Real.log ((28 : ℝ) / 25 * (u : ℝ)) / (δ / (n : ℝ))) ≤
        114 * L * Real.log (2 * D) := by
      have hrew : 125 * Real.log ((28 : ℝ) / 25 * (u : ℝ)) / (δ / (n : ℝ)) =
          125 * ((n : ℝ) / δ) * Real.log ((28 : ℝ) / 25 * (u : ℝ)) := by field_simp
      rw [hrew, Real.log_mul (by positivity) hlog_u_pos.ne',
        Real.log_mul (by norm_num) (by positivity)]
      have hLlog : (1 : ℝ) / 8 ≤ L * Real.log (2 * D) := by nlinarith
      have hL_le : L ≤ 4 * (L * Real.log (2 * D)) := by nlinarith
      have hlog_le : Real.log (2 * D) ≤ 2 * (L * Real.log (2 * D)) := by nlinarith
      linarith [hlog125, hlog_log_u]
    have hrhs : 30000 * L * Real.log (2 * D) ≤ Δ ^ 2 * (u : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB_half_le_u (sq_nonneg Δ)
      have h2 : Δ ^ 2 * (B / 2) = 30000 * L * Real.log (2 * D) := by
        dsimp only [B]; field_simp; ring
      linarith
    nlinarith [hbig, hrhs, hL_ge, hlog2D_ge]
  exact ⟨u, by omega, hα_le, hu_le_B⟩

/-- **Fact 6 (`fact:bound-T`, `betaGeneral`, `main.tex:675-685, 1084-1128`)**:
with explicit constant `c = 60000`, for all `n ≥ 2`, `δ ∈ (0, 1)`, and `Δ ∈ (0, 1]`,
`T̃ ≤ c * log(n/δ) * log(2 log(2/Δ)) / Δ^2`. -/
theorem fact_bound_T_general {n : ℕ} (hn : 2 ≤ n) {δ Δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (tildeT (alphaRadius betaGeneral (δ / (n : ℝ))) Δ : ℝ) ≤
      60000 * Real.log ((n : ℝ) / δ) * (Real.log (2 * Real.log (2 / Δ)) / Δ ^ 2) := by
  obtain ⟨u, hu1, hα_le, hu_le_B⟩ := exists_alphaRadius_betaGeneral_le hn hδ0 hδ1 hΔ0 hΔ1
  exact (Nat.cast_le.mpr (tildeT_le_of_le hu1 hα_le)).trans hu_le_B

/-- Existence witness for Fact 6 (`betaSmall`): `u = ⌊B⌋` satisfies `1 ≤ u`,
`alphaRadius betaSmall (δ / n) u ≤ Δ / 8`, and `u ≤ B`. -/
private theorem exists_alphaRadius_betaSmall_le {n : ℕ} (hn : 1 ≤ n) {δ Δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 20) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    ∃ u : ℕ, 1 ≤ u ∧ alphaRadius betaSmall (δ / (n : ℝ)) u ≤ Δ / 8 ∧
      (u : ℝ) ≤ 12000 * Real.log ((n : ℝ) / δ) * (Real.log (2 * Real.log (2 / Δ)) / Δ ^ 2) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L := Real.log ((n : ℝ) / δ)
  set D := Real.log (2 / Δ)
  set B := 12000 * L * (Real.log (2 * D) / Δ ^ 2)
  have hL_ge : (2 : ℝ) ≤ L := by
    have h1 : (20 : ℝ) ≤ (n : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    exact two_le_log_twenty.trans (Real.log_le_log (by norm_num) h1)
  have hD_ge : (1 : ℝ) / 2 ≤ D := by
    have h1 : (2 : ℝ) ≤ 2 / Δ := (le_div_iff₀ hΔ0).mpr (by linarith)
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  have hlog2D_ge : (1 : ℝ) / 4 ≤ Real.log (2 * D) := quarter_le_log_two_log_two_div hΔ0 hΔ1
  have hΔsq_le : Δ ^ 2 ≤ 1 := by nlinarith
  have hB_ge : (6000 : ℝ) ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) / 4 ≤ Real.log (2 * D) / Δ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hΔ0)]
      nlinarith
    nlinarith
  set u := Nat.floor B
  have hu_ge_one : 1 ≤ u := by
    rw [Nat.le_floor_iff (by linarith)]
    norm_num; linarith
  have hu_le_B : (u : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_half_le_u : B / 2 ≤ (u : ℝ) := by
    have hlt := Nat.lt_floor_add_one B
    linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hα_le : alphaRadius betaSmall (δ / (n : ℝ)) u ≤ Δ / 8 := by
    rw [alphaRadius_eq, Real.sqrt_le_left (by positivity), betaSmall_eq, div_le_iff₀ hu_pos]
    have hinv_eq : 1 / (δ / (n : ℝ)) = (n : ℝ) / δ := by field_simp
    rw [hinv_eq]
    have hlog2D_le : Real.log (2 * D) ≤ 2 * D := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * D)]
    have hu_bound : (u : ℝ) ≤ 2 ^ 12 * L * (2 * D) * (2 / Δ) ^ 2 := by
      have h1 : B = 3000 * L * Real.log (2 * D) * (2 / Δ) ^ 2 := by dsimp only [B]; ring
      have h2 : 3000 * L * Real.log (2 * D) ≤ 2 ^ 12 * L * (2 * D) := by
        nlinarith [hlog2D_le, hL_ge, hD_ge]
      exact hu_le_B.trans (h1 ▸ mul_le_mul_of_nonneg_right h2 (by positivity))
    have h1_log_u : 1 + Real.log (u : ℝ) ≤ 32 * L * (2 * D) := by
      have h1 := Real.log_le_log hu_pos hu_bound
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      have hlogL : Real.log L ≤ L := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
      have hLD : (2 : ℝ) ≤ L * (2 * D) := by nlinarith
      have hL_le : L ≤ L * (2 * D) := by nlinarith
      have h2D_le : 2 * D ≤ L * (2 * D) := by nlinarith
      push_cast at h1
      linarith [h1, log_two_le_one, hlogL, hlog2D_le]
    have hlog_1_log_u : Real.log (1 + Real.log (u : ℝ)) ≤ 5 + L + Real.log (2 * D) := by
      have h1 := Real.log_le_log
        (by linarith [Real.log_nonneg (by exact_mod_cast hu_ge_one : (1 : ℝ) ≤ u)]) h1_log_u
      rw [show (32 : ℝ) * L * (2 * D) = (2 ^ 5 : ℝ) * L * (2 * D) by norm_num,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      have hlogL : Real.log L ≤ L := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
      push_cast at h1
      linarith [h1, log_two_le_one, hlogL]
    have hlogL : Real.log L ≤ L := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
    have hbeta : L + 3 * Real.log L + 3 / 2 * Real.log (1 + Real.log (u : ℝ)) ≤
        42 * L * Real.log (2 * D) := by
      have hLlog : (1 : ℝ) / 2 ≤ L * Real.log (2 * D) := by nlinarith
      have hL_le : L ≤ 4 * (L * Real.log (2 * D)) := by nlinarith
      have hlog_le : Real.log (2 * D) ≤ L * Real.log (2 * D) := by nlinarith
      linarith [hlogL, hlog_1_log_u]
    have hrhs : 6000 * L * Real.log (2 * D) ≤ Δ ^ 2 * (u : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB_half_le_u (sq_nonneg Δ)
      have h2 : Δ ^ 2 * (B / 2) = 6000 * L * Real.log (2 * D) := by
        dsimp only [B]; field_simp; ring
      linarith
    nlinarith [hbeta, hrhs, hL_ge, hlog2D_ge]
  exact ⟨u, hu_ge_one, hα_le, hu_le_B⟩

/-- **Fact 6 (`fact:bound-T`, Footnote 2 `betaSmall`, `main.tex:675-685, 1084-1128`)**:
with explicit constant `c = 12000`, for all `n ≥ 1`, `δ ∈ (0, 0.05)`, and `Δ ∈ (0, 1]`,
`T̃ ≤ c * log(n/δ) * log(2 log(2/Δ)) / Δ^2`. -/
theorem fact_bound_T_small {n : ℕ} (hn : 1 ≤ n) {δ Δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 20) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (tildeT (alphaRadius betaSmall (δ / (n : ℝ))) Δ : ℝ) ≤
      12000 * Real.log ((n : ℝ) / δ) * (Real.log (2 * Real.log (2 / Δ)) / Δ ^ 2) := by
  obtain ⟨u, hu1, hα_le, hu_le_B⟩ := exists_alphaRadius_betaSmall_le hn hδ0 hδ1 hΔ0 hΔ1
  exact (Nat.cast_le.mpr (tildeT_le_of_le hu1 hα_le)).trans hu_le_B

/-! ### 4. Theorem 1 (`thm:$k$-NN`, `main.tex:458-481` & Section 6) -/

/-- Explicit per-arm non-asymptotic sample complexity term:
`min(c log(n/δ) log(2 log(2/Δ)) / Δ^2, m)` when `Δ > 0`, and `m` when `Δ = 0`. -/
noncomputable def explicitComplexityTerm (c : ℝ) (n m : ℕ) (δ Δ : ℝ) : ℝ :=
  if Δ = 0 then (m : ℝ)
  else min (c * Real.log ((n : ℝ) / δ) * (Real.log (2 * Real.log (2 / Δ)) / Δ ^ 2)) (m : ℝ)

/-- Explicit three-sum non-asymptotic upper bound `N(x, X, h)` matching `eq:sampcsimple`
(`main.tex:458-470`). -/
noncomputable def explicitSampleComplexity {n m : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (X : Fin n → EuclideanSpace ℝ (Fin m))
    (k h : ℕ) (hk : 1 ≤ k) (hkhn : k + h < n) (δ : ℝ) : ℝ :=
  let d := sortedDist (datasetDist x X)
  let dK := d ⟨k - 1, by omega⟩
  let dKH := d ⟨k + h, hkhn⟩
  (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ a.1 < k,
      explicitComplexityTerm c n m δ (dKH - d a)) +
    (∑ a ∈ Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1,
      explicitComplexityTerm c n m δ (d a - dK)) +
    (h : ℝ) * explicitComplexityTerm c n m δ (dKH - dK)

/-- Decomposition of the per-arm sum `∑ i, explicitComplexityTerm c n m δ (armGap i)` into the
three-sum form `explicitSampleComplexity` (`main.tex:458-470`). -/
private theorem sum_armGap_eq_explicitSampleComplexity {n m : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (X : Fin n → EuclideanSpace ℝ (Fin m))
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n) (δ : ℝ) :
    (∑ i : Fin n, explicitComplexityTerm c n m δ (armGap (datasetDist x X) hk hkhn i)) =
      explicitSampleComplexity c x X k h hk hkhn δ := by
  classical
  set d := datasetDist x X
  have hreindex : (∑ i : Fin n, explicitComplexityTerm c n m δ (armGap d hk hkhn i)) =
      ∑ a : Fin n, explicitComplexityTerm c n m δ (armGap d hk hkhn (Tuple.sort d a)) :=
    (Equiv.sum_comp (Tuple.sort d) _).symm
  rw [hreindex, explicitSampleComplexity]
  set sClose := Finset.univ.filter fun a : Fin n ↦ a.1 < k
  set sMid := Finset.univ.filter fun a : Fin n ↦ k ≤ a.1 ∧ a.1 < k + h
  set sFar := Finset.univ.filter fun a : Fin n ↦ k + h ≤ a.1
  have hpart : (Finset.univ : Finset (Fin n)) = sClose ∪ sMid ∪ sFar := by
    ext a
    simp only [sClose, sMid, sFar, mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  have hd1 : Disjoint sClose sMid := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [sClose, sMid, mem_filter] at h1 h2; omega
  have hd2 : Disjoint (sClose ∪ sMid) sFar := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [sClose, sMid, sFar, mem_union, mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hC : ∑ a ∈ sClose, explicitComplexityTerm c n m δ (armGap d hk hkhn (Tuple.sort d a)) =
      ∑ a ∈ sClose, explicitComplexityTerm c n m δ
        (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : ((Tuple.sort d).symm (Tuple.sort d a)).1 < k := by
      simpa using (mem_filter.mp ha).2
    rw [armGap_of_rank_lt hk hkhn ha', sortedDist_apply, sortedDist_apply]
  have hF : ∑ a ∈ sFar, explicitComplexityTerm c n m δ (armGap d hk hkhn (Tuple.sort d a)) =
      ∑ a ∈ sFar, explicitComplexityTerm c n m δ
        (sortedDist d a - sortedDist d ⟨k - 1, by omega⟩) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : k + h ≤ ((Tuple.sort d).symm (Tuple.sort d a)).1 := by
      simpa using (mem_filter.mp ha).2
    rw [armGap_of_rank_ge hk hkhn ha', sortedDist_apply, sortedDist_apply]
  have hM : ∑ a ∈ sMid, explicitComplexityTerm c n m δ (armGap d hk hkhn (Tuple.sort d a)) =
      (h : ℝ) * explicitComplexityTerm c n m δ
        (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) := by
    have hcongr : ∑ a ∈ sMid, explicitComplexityTerm c n m δ (armGap d hk hkhn (Tuple.sort d a)) =
        ∑ _a ∈ sMid, explicitComplexityTerm c n m δ
          (sortedDist d ⟨k + h, hkhn⟩ - sortedDist d ⟨k - 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ⟨h1, h2⟩ := (mem_filter.mp ha).2
      rw [armGap_of_rank_mid hk hkhn (by simpa using h1) (by simpa using h2)]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_mid : sMid.card = h := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin h)))
        (fun a ha ↦ ⟨a.1 - k, by have := (mem_filter.mp ha).2; omega⟩)
        (fun _ _ ↦ mem_univ _) ?_ ?_).trans (Fintype.card_fin h)
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (mem_filter.mp ha₁).2
        have h2 := (mem_filter.mp ha₂).2
        have hval := Fin.mk.inj heq
        exact Fin.ext (by omega)
      · intro b _
        exact ⟨⟨k + b.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
    rw [hcard_mid]
  rw [hC, hF, hM]
  ring

/-- Deterministic pathwise guarantee on `EventAlpha` for Algorithm 1: correctness, iteration count,
and coordinate evaluation bound (`main.tex:588-687`). -/
private theorem pathwise_knn_of_eventAlpha {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    {Y : Fin n → ℕ → ℝ} {α : ℕ → ℝ}
    (hα_nn : ∀ u, 0 ≤ α u)
    (hα_anti : ∀ ⦃u v : ℕ⦄, 1 ≤ u → u ≤ v → α v ≤ α u)
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (c : ℝ) (δ : ℝ)
    (hTbound : ∀ i : Fin n,
      (cappedTildeT m α (armGap (datasetDist x X) hk hkhn i) : ℝ) ≤
        explicitComplexityTerm c n m δ (armGap (datasetDist x X) hk hkhn i))
    (hE : EventAlpha (datasetDist x X) Y α) :
    (adaptiveKNNOutput m (datasetDist x X) Y α hα_nn hk hkhn).card = k + h ∧
      (∃ S : Finset (Fin n), IsKNearestNeighbors (datasetDist x X) k S ∧
        S ⊆ adaptiveKNNOutput m (datasetDist x X) Y α hα_nn hk hkhn) ∧
      ((runAdaptiveKNN m (datasetDist x X) Y α hα_nn hk hkhn).iters : ℝ) ≤
        explicitSampleComplexity c x X k h hk hkhn δ ∧
      ((runAdaptiveKNN m (datasetDist x X) Y α hα_nn hk hkhn).coordEvals : ℝ) ≤
        (n : ℝ) + 6 * explicitSampleComplexity c x X k h hk hkhn δ := by
  set d := datasetDist x X
  have hcard := adaptiveKNNOutput_card m d Y α hα_nn hk hkhn
  have hcorr := runAdaptiveKNN_correct_of_eventAlpha hm d Y α hα_nn hk hkhn hE
  let B : Fin n → ℕ := fun i ↦ cappedTildeT m α (armGap d hk hkhn i)
  have hiters_nat : (runAdaptiveKNN m d Y α hα_nn hk hkhn).iters ≤ ∑ i : Fin n, min (B i) m := by
    refine runAdaptiveKNN_iters_le_of_step_lt hm d Y α hα_nn hk hkhn B ?_
    intro s hbnd hnot
    set dhat := effEmpiricalDist m d Y s.counts
    set a := fun i ↦ effAlpha m α (s.counts i)
    have hconf : ∀ i, |dhat i - d i| ≤ a i :=
      fun i ↦ abs_effEmpiricalDist_sub_le hE (fun j ↦ (hbnd j).1) i
    have hbad := lemma_oneisbad hk hkhn hconf (fun i ↦ effAlpha_nonneg hα_nn _) hnot
    rcases hbad with hq | hb
    · left
      have hlt_B : s.counts (indexQ1 dhat a hk (by omega)) < B (indexQ1 dhat a hk (by omega)) := by
        by_contra hge
        push Not at hge
        exact fact_uneedy hm hα_anti hk hkhn hE (fun j ↦ (hbnd j).1) hge hq
      have hlt_m : s.counts (indexQ1 dhat a hk (by omega)) < m :=
        lt_of_lt_of_le hlt_B (cappedTildeT_le_m hm α (armGap_nonneg d hk hkhn _))
      exact lt_min hlt_B hlt_m
    · right
      have hlt_B : s.counts (indexB2 dhat a hkhn) < B (indexB2 dhat a hkhn) := by
        by_contra hge
        push Not at hge
        exact fact_uneedy hm hα_anti hk hkhn hE (fun j ↦ (hbnd j).1) hge hb
      have hlt_m : s.counts (indexB2 dhat a hkhn) < m :=
        lt_of_lt_of_le hlt_B (cappedTildeT_le_m hm α (armGap_nonneg d hk hkhn _))
      exact lt_min hlt_B hlt_m
  have hiters_real : ((runAdaptiveKNN m d Y α hα_nn hk hkhn).iters : ℝ) ≤
      explicitSampleComplexity c x X k h hk hkhn δ := by
    rw [← sum_armGap_eq_explicitSampleComplexity c x X hk hkhn δ]
    calc ((runAdaptiveKNN m d Y α hα_nn hk hkhn).iters : ℝ)
        ≤ ((∑ i : Fin n, min (B i) m : ℕ) : ℝ) := Nat.cast_le.mpr hiters_nat
      _ = ∑ i : Fin n, (min (B i) m : ℝ) := by push_cast; rfl
      _ ≤ ∑ i : Fin n, (B i : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          exact_mod_cast min_le_left (B i) m
      _ ≤ ∑ i : Fin n, explicitComplexityTerm c n m δ (armGap d hk hkhn i) :=
          Finset.sum_le_sum fun i _ ↦ hTbound i
  have hevals_nat := runAdaptiveKNN_coordEvals_le hm d Y α hα_nn hk hkhn
  have hevals_real : ((runAdaptiveKNN m d Y α hα_nn hk hkhn).coordEvals : ℝ) ≤
      (n : ℝ) + 6 * explicitSampleComplexity c x X k h hk hkhn δ := by
    have h1 : ((runAdaptiveKNN m d Y α hα_nn hk hkhn).coordEvals : ℝ) ≤
        (n : ℝ) + 6 * ((runAdaptiveKNN m d Y α hα_nn hk hkhn).iters : ℝ) := by
      exact_mod_cast hevals_nat
    linarith
  exact ⟨hcard, hcorr, hiters_real, hevals_real⟩

/-- Measurability of `EventAlpha` on `coordSampleMeasure`. -/
private theorem measurableSet_eventAlpha {n m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (X : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℕ → ℝ) :
    MeasurableSet
      {ω : Fin n × ℕ → Fin m | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} := by
  have heq : {ω : Fin n × ℕ → Fin m | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} =
      ⋂ i : Fin n, ⋂ u : ℕ, ⋂ _ : 1 ≤ u,
        {ω : Fin n × ℕ → Fin m |
          |empiricalMean (sampledSqDiffs x X ω i) u - datasetDist x X i| ≤ α u} := by
    ext ω; simp [eventAlpha_iff]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hmeas : Measurable fun ω : Fin n × ℕ → Fin m ↦
      |empiricalMean (sampledSqDiffs x X ω i) u - datasetDist x X i| := by
    have hm_emp : Measurable fun ω : Fin n × ℕ → Fin m ↦
        empiricalMean (sampledSqDiffs x X ω i) u := by
      have hsum : (fun ω : Fin n × ℕ → Fin m ↦ empiricalMean (sampledSqDiffs x X ω i) u) =
          fun ω ↦ (∑ r ∈ Finset.range u, coordSqDiff x (X i) (ω (i, r))) / (u : ℝ) := by
        funext ω; rw [empiricalMean_eq]; congr 1
        exact Finset.sum_congr rfl fun r _ ↦ sampledSqDiffs_apply x X ω i r
      rw [hsum]
      exact (Finset.measurable_sum _ fun r _ ↦
        (measurable_of_countable _).comp (measurable_pi_apply (i, r))).div_const _
    exact continuous_abs.measurable.comp (hm_emp.sub measurable_const)
  exact measurableSet_le hmeas measurable_const

/-- **Theorem 1 (`thm:$k$-NN`, general `δ ∈ (0, 1)`, `main.tex:473-481`, Section 6)**:
for any `‖·‖_∞ ≤ 1/2` query `x` and dataset `X` (`m ≥ 1`, `1 ≤ k`, `k + h < n`), Algorithm 1
run with `betaGeneral` (`δ ∈ (0, 1)`) succeeds with probability at least `1 - δ`, returning a
set of size `k + h` containing a valid `k`-nearest-neighbor set with loop iterations at most
`explicitSampleComplexity 60000 x X k h hk hkhn δ` and coordinate evaluations at most
`n + 6 * explicitSampleComplexity 60000 x X k h hk hkhn δ`. -/
theorem theorem_knn_general {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hX : ∀ i, IsHalfBounded (X i))
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let α := alphaRadius betaGeneral (δ / (n : ℝ))
    let hα := alphaRadius_nonneg betaGeneral (δ / (n : ℝ))
    ENNReal.ofReal (1 - δ) ≤ coordSampleMeasure n hm
      {ω | (adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).card =
          k + h ∧
        (∃ S : Finset (Fin n), IsKNearestNeighbors (datasetDist x X) k S ∧
          S ⊆ adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn) ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).iters : ℝ) ≤
          explicitSampleComplexity 60000 x X k h hk hkhn δ ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).coordEvals :
          ℝ) ≤ (n : ℝ) + 6 * explicitSampleComplexity 60000 x X k h hk hkhn δ} := by
  intro α hα
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hδ'0 : 0 < δ / (n : ℝ) := div_pos hδ0 hnR
  have hδ'1 : δ / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnR]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn0
    linarith
  have hTbound : ∀ i : Fin n,
      (cappedTildeT m α (armGap (datasetDist x X) hk hkhn i) : ℝ) ≤
        explicitComplexityTerm 60000 n m δ (armGap (datasetDist x X) hk hkhn i) := by
    intro i
    set Δ := armGap (datasetDist x X) hk hkhn i
    have hΔ_nn : 0 ≤ Δ := armGap_nonneg _ hk hkhn i
    have hΔ_le1 : Δ ≤ 1 :=
      armGap_le_one (fun j ↦ by rw [datasetDist_apply]; exact normalizedSqDist_mem_Icc hm hx (hX j))
        hk hkhn i
    unfold explicitComplexityTerm
    by_cases hΔ0 : Δ = 0
    · rw [ite_eq_left hΔ0]
      exact_mod_cast cappedTildeT_le_m hm α hΔ_nn
    · rw [ite_eq_right hΔ0]
      have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
      obtain ⟨u, hu1, hαu, huB⟩ := exists_alphaRadius_betaGeneral_le hn2 hδ0 hδ1 hΔpos hΔ_le1
      have hct : (cappedTildeT m α Δ : ℝ) ≤ min (u : ℝ) (m : ℝ) := by
        have hmin := cappedTildeT_le_min hm hΔ_nn hu1 hαu
        exact le_min (Nat.cast_le.mpr (hmin.trans (min_le_left _ _)))
          (Nat.cast_le.mpr (hmin.trans (min_le_right _ _)))
      exact hct.trans (min_le_min_right (m : ℝ) huB)
  have hsub : {ω | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} ⊆
      {ω | (adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).card =
          k + h ∧
        (∃ S : Finset (Fin n), IsKNearestNeighbors (datasetDist x X) k S ∧
          S ⊆ adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn) ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).iters : ℝ) ≤
          explicitSampleComplexity 60000 x X k h hk hkhn δ ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).coordEvals :
          ℝ) ≤ (n : ℝ) + 6 * explicitSampleComplexity 60000 x X k h hk hkhn δ} :=
    fun ω hE ↦ pathwise_knn_of_eventAlpha hm hα
      (fun _ _ hu huv ↦ alphaRadius_betaGeneral_antitone hδ'0 hδ'1 hu huv)
      hk hkhn 60000 δ hTbound hE
  have hfail := lemma_probound_general hn0 hm hx hX hδ0 hδ1
  have hmeas := measurableSet_eventAlpha x X α
  have hcompl :
      coordSampleMeasure n hm {ω | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} =
      1 - coordSampleMeasure n hm
        {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} := by
    have hadd := measure_add_measure_compl (μ := coordSampleMeasure n hm) hmeas
    rw [measure_univ] at hadd
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hadd
  calc ENNReal.ofReal (1 - δ)
      = 1 - ENNReal.ofReal δ := by rw [ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
    _ ≤ 1 - coordSampleMeasure n hm
          {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} :=
        tsub_le_tsub_left hfail 1
    _ = coordSampleMeasure n hm {ω | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} :=
        hcompl.symm
    _ ≤ _ := measure_mono hsub

/-- **Theorem 1 (`thm:$k$-NN`, Footnote 2 `δ ∈ (0, 0.05)`, `main.tex:325-331, 473-481`)**:
same guarantee for Algorithm 1 run with Footnote 2's `betaSmall` and explicit constant
`c = 12000`. -/
theorem theorem_knn_small_delta {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hX : ∀ i, IsHalfBounded (X i))
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 20) :
    let α := alphaRadius betaSmall (δ / (n : ℝ))
    let hα := alphaRadius_nonneg betaSmall (δ / (n : ℝ))
    ENNReal.ofReal (1 - δ) ≤ coordSampleMeasure n hm
      {ω | (adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).card =
          k + h ∧
        (∃ S : Finset (Fin n), IsKNearestNeighbors (datasetDist x X) k S ∧
          S ⊆ adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn) ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).iters : ℝ) ≤
          explicitSampleComplexity 12000 x X k h hk hkhn δ ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).coordEvals :
          ℝ) ≤ (n : ℝ) + 6 * explicitSampleComplexity 12000 x X k h hk hkhn δ} := by
  intro α hα
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hδ'0 : 0 < δ / (n : ℝ) := div_pos hδ0 hnR
  have hδ'1 : δ / (n : ℝ) ≤ (1 : ℝ) / 20 := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [div_le_iff₀ hnR]
    nlinarith
  have hTbound : ∀ i : Fin n,
      (cappedTildeT m α (armGap (datasetDist x X) hk hkhn i) : ℝ) ≤
        explicitComplexityTerm 12000 n m δ (armGap (datasetDist x X) hk hkhn i) := by
    intro i
    set Δ := armGap (datasetDist x X) hk hkhn i
    have hΔ_nn : 0 ≤ Δ := armGap_nonneg _ hk hkhn i
    have hΔ_le1 : Δ ≤ 1 :=
      armGap_le_one (fun j ↦ by rw [datasetDist_apply]; exact normalizedSqDist_mem_Icc hm hx (hX j))
        hk hkhn i
    unfold explicitComplexityTerm
    by_cases hΔ0 : Δ = 0
    · rw [ite_eq_left hΔ0]
      exact_mod_cast cappedTildeT_le_m hm α hΔ_nn
    · rw [ite_eq_right hΔ0]
      have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
      obtain ⟨u, hu1, hαu, huB⟩ := exists_alphaRadius_betaSmall_le hn1 hδ0 hδ1 hΔpos hΔ_le1
      have hct : (cappedTildeT m α Δ : ℝ) ≤ min (u : ℝ) (m : ℝ) := by
        have hmin := cappedTildeT_le_min hm hΔ_nn hu1 hαu
        exact le_min (Nat.cast_le.mpr (hmin.trans (min_le_left _ _)))
          (Nat.cast_le.mpr (hmin.trans (min_le_right _ _)))
      exact hct.trans (min_le_min_right (m : ℝ) huB)
  have hsub : {ω | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} ⊆
      {ω | (adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).card =
          k + h ∧
        (∃ S : Finset (Fin n), IsKNearestNeighbors (datasetDist x X) k S ∧
          S ⊆ adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn) ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).iters : ℝ) ≤
          explicitSampleComplexity 12000 x X k h hk hkhn δ ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).coordEvals :
          ℝ) ≤ (n : ℝ) + 6 * explicitSampleComplexity 12000 x X k h hk hkhn δ} :=
    fun ω hE ↦ pathwise_knn_of_eventAlpha hm hα
      (fun _ _ hu huv ↦ alphaRadius_betaSmall_antitone hδ'0 hδ'1 hu huv)
      hk hkhn 12000 δ hTbound hE
  have hfail := lemma_probound_small_delta hn0 hm hx hX hδ0 hδ1
  have hmeas := measurableSet_eventAlpha x X α
  have hcompl :
      coordSampleMeasure n hm {ω | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} =
      1 - coordSampleMeasure n hm
        {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} := by
    have hadd := measure_add_measure_compl (μ := coordSampleMeasure n hm) hmeas
    rw [measure_univ] at hadd
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hadd
  calc ENNReal.ofReal (1 - δ)
      = 1 - ENNReal.ofReal δ := by rw [ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
    _ ≤ 1 - coordSampleMeasure n hm
          {ω | ¬ EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} :=
        tsub_le_tsub_left hfail 1
    _ = coordSampleMeasure n hm {ω | EventAlpha (datasetDist x X) (sampledSqDiffs x X ω) α} :=
        hcompl.symm
    _ ≤ _ := measure_mono hsub

/-- **Theorem 1 under unique `k`-nearest neighbors (`betaGeneral`)**: when `d_(k) < d_(k+1)`,
Algorithm 1 returns a set of size `k + h` containing the unique `k`-NN set
`canonicalKNNSet (datasetDist x X) k` with probability at least `1 - δ`. -/
theorem theorem_knn_general_unique {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hX : ∀ i, IsHalfBounded (X i))
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (huniq : HasUniqueKNN (datasetDist x X) k hk (by omega))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let α := alphaRadius betaGeneral (δ / (n : ℝ))
    let hα := alphaRadius_nonneg betaGeneral (δ / (n : ℝ))
    ENNReal.ofReal (1 - δ) ≤ coordSampleMeasure n hm
      {ω | (adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).card =
          k + h ∧
        canonicalKNNSet (datasetDist x X) k ⊆
          adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).iters : ℝ) ≤
          explicitSampleComplexity 60000 x X k h hk hkhn δ ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).coordEvals :
          ℝ) ≤ (n : ℝ) + 6 * explicitSampleComplexity 60000 x X k h hk hkhn δ} := by
  intro α hα
  refine (theorem_knn_general hm hx hX hk hkhn hδ0 hδ1).trans (measure_mono ?_)
  rintro ω ⟨hcard, ⟨S, hS, hSsub⟩, hiters, hevals⟩
  rw [eq_canonicalKNNSet_of_hasUniqueKNN huniq hS] at hSsub
  exact ⟨hcard, hSsub, hiters, hevals⟩

/-- **Theorem 1 under unique `k`-NNs (Footnote 2 `betaSmall`)**: when `d_(k) < d_(k+1)`,
Algorithm 1 with `betaSmall` returns a set of size `k + h` containing the unique `k`-NN set
`canonicalKNNSet (datasetDist x X) k` with probability at least `1 - δ`. -/
theorem theorem_knn_small_delta_unique {n m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin m)} {X : Fin n → EuclideanSpace ℝ (Fin m)}
    (hx : IsHalfBounded x) (hX : ∀ i, IsHalfBounded (X i))
    {k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    (huniq : HasUniqueKNN (datasetDist x X) k hk (by omega))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 20) :
    let α := alphaRadius betaSmall (δ / (n : ℝ))
    let hα := alphaRadius_nonneg betaSmall (δ / (n : ℝ))
    ENNReal.ofReal (1 - δ) ≤ coordSampleMeasure n hm
      {ω | (adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).card =
          k + h ∧
        canonicalKNNSet (datasetDist x X) k ⊆
          adaptiveKNNOutput m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).iters : ℝ) ≤
          explicitSampleComplexity 12000 x X k h hk hkhn δ ∧
        ((runAdaptiveKNN m (datasetDist x X) (sampledSqDiffs x X ω) α hα hk hkhn).coordEvals :
          ℝ) ≤ (n : ℝ) + 6 * explicitSampleComplexity 12000 x X k h hk hkhn δ} := by
  intro α hα
  refine (theorem_knn_small_delta hm hx hX hk hkhn hδ0 hδ1).trans (measure_mono ?_)
  rintro ω ⟨hcard, ⟨S, hS, hSsub⟩, hiters, hevals⟩
  rw [eq_canonicalKNNSet_of_hasUniqueKNN huniq hS] at hSsub
  exact ⟨hcard, hSsub, hiters, hevals⟩

/-! ### 5. Section 4.1 Partition-Restoration Bound and Section 4.2 Subspace Example -/

/-- **Section 4.1 (`sec:iteration-complexity`, `main.tex:386-392`)**:
computational complexity model matching the paper's 7-heap analysis: initialization via Floyd's
algorithm takes `O(n)` operations and each iteration updates 2 arms in `O(log n)` operations. -/
noncomputable def heapComputationalCost (n iters : ℕ) : ℝ :=
  (n : ℝ) + (iters : ℝ) * (Real.log (n : ℝ) + 1)

/-- Under the 7-heap cost model of Section 4.1, `heapComputationalCost n iters` is bounded by
`(n + iters) * (log n + 1)`. -/
theorem heapComputationalCost_le {n : ℕ} (hn : 1 ≤ n) (iters : ℕ) :
    heapComputationalCost n iters ≤ ((n : ℝ) + (iters : ℝ)) * (Real.log (n : ℝ) + 1) := by
  unfold heapComputationalCost
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  nlinarith

/-- **Section 4.2 Low-dimensional incoherent subspace example — `ℓ_∞` normalization**
(`main.tex:489-504`): if `U : Fin p → EuclideanSpace ℝ (Fin m)` has columns of `ℓ_2`-norm
`√(m/p) / B` satisfying the incoherence bound `|⟨u_r / ‖u_r‖, e_j⟩| ≤ B / √m` (`B ≥ 1`), and
`‖y‖_2 = 1/2`, then `x = ∑ r, y_r • u_r` satisfies `‖x‖_∞ ≤ 1/2`. -/
theorem subspace_inf_norm_le_half {m p : ℕ} (hm : 0 < m) (hp : 0 < p) {B : ℝ} (hB : 0 < B)
    (U : Fin p → EuclideanSpace ℝ (Fin m))
    (hnorm : ∀ r : Fin p, ‖U r‖ = Real.sqrt ((m : ℝ) / (p : ℝ)) / B)
    (hincoh : ∀ r : Fin p, ∀ j : Fin m, |U r j / ‖U r‖| ≤ B / Real.sqrt (m : ℝ))
    (y : EuclideanSpace ℝ (Fin p)) (hy : ‖y‖ ≤ (1 : ℝ) / 2) :
    IsHalfBounded (∑ r : Fin p, y r • U r) := by
  rw [isHalfBounded_iff]
  intro j
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hcol : ∀ r : Fin p, |U r j| ≤ 1 / Real.sqrt (p : ℝ) := by
    intro r
    have hUr_pos : 0 < ‖U r‖ := by rw [hnorm r]; positivity
    have h1 := hincoh r j
    rw [abs_div, abs_of_pos hUr_pos, div_le_iff₀ hUr_pos] at h1
    calc |U r j| ≤ B / Real.sqrt (m : ℝ) * ‖U r‖ := h1
      _ = B / Real.sqrt (m : ℝ) * (Real.sqrt ((m : ℝ) / (p : ℝ)) / B) := by rw [hnorm r]
      _ = 1 / Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_div hmR.le]
          have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
          have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
          field_simp [hB.ne', hsm, hsp]
  have hcoord : (∑ r : Fin p, y r • U r) j = ∑ r : Fin p, y r * U r j := by
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hcoord]
  have hcs : |∑ r : Fin p, y r * U r j| ^ 2 ≤
      (∑ r : Fin p, (y r) ^ 2) * (∑ r : Fin p, (U r j) ^ 2) := by
    rw [sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ y r) (fun r ↦ U r j)
  have hy_sq : ∑ r : Fin p, (y r) ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hU_sq : ∑ r : Fin p, (U r j) ^ 2 ≤ 1 := by
    calc ∑ r : Fin p, (U r j) ^ 2
        ≤ ∑ _r : Fin p, (1 / Real.sqrt (p : ℝ)) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
          rw [← sq_abs (U r j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcol r) 2
      _ = (p : ℝ) * (1 / (p : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, one_pow,
            Real.sq_sqrt hpR.le]
      _ = 1 := mul_one_div_cancel hpR.ne'
  have hsq_le : |∑ r : Fin p, y r * U r j| ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := by
    calc |∑ r : Fin p, y r * U r j| ^ 2
        ≤ ‖y‖ ^ 2 * 1 := by
          rw [← hy_sq]
          exact hcs.trans
            (mul_le_mul_of_nonneg_left hU_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = ‖y‖ ^ 2 := mul_one _
      _ ≤ ((1 : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith [abs_nonneg (∑ r : Fin p, y r * U r j)]

/-- **Section 4.2 Low-dimensional subspace normalized distance identity** (`main.tex:506-508`):
when `U` has pairwise orthogonal columns of `ℓ_2`-norm `√(m/p) / B`,
`(1/m) ‖U y - U y_i‖_2^2 = (1 / (p B^2)) ‖y - y_i‖_2^2`. -/
theorem subspace_normalizedSqDist_eq {m p : ℕ} (hm : 0 < m) (hp : 0 < p) {B : ℝ} (hB : 0 < B)
    (U : Fin p → EuclideanSpace ℝ (Fin m))
    (horth : ∀ r s : Fin p, r ≠ s → inner ℝ (U r) (U s) = 0)
    (hnorm : ∀ r : Fin p, ‖U r‖ = Real.sqrt ((m : ℝ) / (p : ℝ)) / B)
    (y y' : EuclideanSpace ℝ (Fin p)) :
    normalizedSqDist (∑ r : Fin p, y r • U r) (∑ r : Fin p, y' r • U r) =
      ‖y - y'‖ ^ 2 / ((p : ℝ) * B ^ 2) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hnorm_sq_eq : normalizedSqDist (∑ r : Fin p, y r • U r) (∑ r : Fin p, y' r • U r) =
      ‖(∑ r : Fin p, y r • U r) - (∑ r : Fin p, y' r • U r)‖ ^ 2 / (m : ℝ) := by
    rw [normalizedSqDist_eq_avg, PiLp.norm_sq_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordSqDiff_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm_sq_eq]
  have hdiff : (∑ r : Fin p, y r • U r) - (∑ r : Fin p, y' r • U r) =
      ∑ r : Fin p, (y r - y' r) • U r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ (sub_smul (y r) (y' r) (U r)).symm
  rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
  have hinner_term : ∀ r : Fin p,
      inner ℝ ((y r - y' r) • U r) (∑ s : Fin p, (y s - y' s) • U s) =
        (y r - y' r) ^ 2 * ‖U r‖ ^ 2 := by
    intro r
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; ring
    · intro s _ hsr
      rw [inner_smul_left, inner_smul_right, horth r s hsr.symm, mul_zero, mul_zero]
    · intro hr; exact absurd (mem_univ r) hr
  simp_rw [hinner_term, hnorm, div_pow, Real.sq_sqrt (div_nonneg hmR.le hpR.le)]
  rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
  have hysq : ∑ r : Fin p, (y r - y' r) ^ 2 = ∑ r : Fin p, ‖(y - y') r‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hysq]
  field_simp [hmR.ne', hpR.ne', hB.ne']

/-- **Section 4.2 Subspace inverse-square gap scaling** (`main.tex:509`):
`(Δ_{i,j})^{-2} = (Δ^y_{i,j})^{-2} B^4`. -/
theorem subspace_gap_inv_sq_eq (B dY_i dY_j : ℝ) :
    ((dY_i / B ^ 2 - dY_j / B ^ 2) ^ 2)⁻¹ = ((dY_i - dY_j) ^ 2)⁻¹ * B ^ 4 := by
  have h1 : dY_i / B ^ 2 - dY_j / B ^ 2 = (dY_i - dY_j) / B ^ 2 := by ring
  rw [h1, div_pow, inv_div, ← div_eq_inv_mul, div_eq_mul_inv]
  ring

end Papers.arxiv_1902_09465
