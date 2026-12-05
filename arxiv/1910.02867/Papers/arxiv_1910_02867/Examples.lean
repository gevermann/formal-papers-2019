module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Hamada and Shunsuke Ichiki,
   "Characterization of the equality of weak efficiency and efficiency on convex free disposal
   hulls", arXiv:1910.02867 (arXiv math.OC, submitted 2019-10-07, updated 2021-03-05; staged
   TeX main.tex), https://arxiv.org/abs/1910.02867. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_02867.MainCharacterization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples for Weak Efficiency and Efficiency on Free Disposal Hulls

This module formalizes the four two-dimensional illustrative examples in Section 3 of `main.tex`
(`arXiv:1910.02867`, submitted 2019-10-07, updated 2021-03-05):

- **Example 3.1**: `ex1Domain`, `ex1Domain_def`, `ex1Domain_eq`,
  `convex_upperImage_ex1Domain`, `paretoSet_ex1Domain_zero`, `paretoSet_ex1Domain_one`,
  `paretoSet_ex1Domain`, `weakParetoSet_ex1Domain`, `iUnion_subproblem_subset_ex1Domain`, and
  `weakParetoSet_eq_paretoSet_ex1Domain`.
- **Example 3.2**: `ex2Domain`, `ex2Domain_def`, `ex2Domain_eq`,
  `upperImage_ex2Domain_eq_ex1Domain`, `convex_upperImage_ex2Domain`, `paretoSet_ex2Domain_zero`,
  `paretoSet_ex2Domain_one`, `paretoSet_ex2Domain`, `weakParetoSet_ex2Domain`,
  `not_iUnion_subproblem_subset_ex2Domain`, and `weakParetoSet_ne_paretoSet_ex2Domain`.
- **Example 3.3**: `ex3Domain`, `ex3Domain_def`, `ex3Domain_eq`,
  `paretoSet_ex3Domain_zero`, `paretoSet_ex3Domain_one`, `paretoSet_ex3Domain`,
  `weakParetoSet_ex3Domain`, `iUnion_subproblem_subset_ex3Domain`,
  `not_convex_upperImage_ex3Domain`, and `weakParetoSet_ne_paretoSet_ex3Domain`.
- **Example 3.4**: `ex4Domain`, `ex4Domain_def`, `ex4Domain_eq`,
  `paretoSet_ex4Domain_zero`, `paretoSet_ex4Domain_one`, `paretoSet_ex4Domain`,
  `weakParetoSet_ex4Domain`, `iUnion_subproblem_subset_ex4Domain`,
  `weakParetoSet_eq_paretoSet_ex4Domain`, and `not_convex_upperImage_ex4Domain`.

## Main declarations

- `Papers.arxiv_1910_02867.ex1Domain`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_ex1Domain`.
- `Papers.arxiv_1910_02867.ex2Domain`,
  `Papers.arxiv_1910_02867.upperImage_ex2Domain_eq_ex1Domain`,
  `Papers.arxiv_1910_02867.weakParetoSet_ne_paretoSet_ex2Domain`.
- `Papers.arxiv_1910_02867.ex3Domain`,
  `Papers.arxiv_1910_02867.not_convex_upperImage_ex3Domain`,
  `Papers.arxiv_1910_02867.weakParetoSet_ne_paretoSet_ex3Domain`.
- `Papers.arxiv_1910_02867.ex4Domain`,
  `Papers.arxiv_1910_02867.not_convex_upperImage_ex4Domain`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_ex4Domain`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1910.02867`, submitted 2019-10-07, updated 2021-03-05),
Section 3:

- Example 3.1: `ex1Domain`, `ex1Domain_eq`, `convex_upperImage_ex1Domain`,
  `paretoSet_ex1Domain_zero`, `paretoSet_ex1Domain_one`, `paretoSet_ex1Domain`,
  `weakParetoSet_ex1Domain`, `iUnion_subproblem_subset_ex1Domain`,
  `weakParetoSet_eq_paretoSet_ex1Domain`.
- Example 3.2: `ex2Domain`, `ex2Domain_eq`, `upperImage_ex2Domain_eq_ex1Domain`,
  `convex_upperImage_ex2Domain`, `paretoSet_ex2Domain_zero`, `paretoSet_ex2Domain_one`,
  `paretoSet_ex2Domain`, `weakParetoSet_ex2Domain`, `not_iUnion_subproblem_subset_ex2Domain`,
  `weakParetoSet_ne_paretoSet_ex2Domain`.
- Example 3.3: `ex3Domain`, `ex3Domain_eq`, `paretoSet_ex3Domain_zero`,
  `paretoSet_ex3Domain_one`, `paretoSet_ex3Domain`, `weakParetoSet_ex3Domain`,
  `iUnion_subproblem_subset_ex3Domain`, `not_convex_upperImage_ex3Domain`,
  `weakParetoSet_ne_paretoSet_ex3Domain`.
- Example 3.4: `ex4Domain`, `ex4Domain_eq`, `paretoSet_ex4Domain_zero`,
  `paretoSet_ex4Domain_one`, `paretoSet_ex4Domain`, `weakParetoSet_ex4Domain`,
  `iUnion_subproblem_subset_ex4Domain`, `weakParetoSet_eq_paretoSet_ex4Domain`,
  `not_convex_upperImage_ex4Domain`.
-/

public section

namespace Papers.arxiv_1910_02867

open Multiobjective

/-! ### Helper lemmas for planar segments, convex combinations, and `Fin 2` subproblems -/

section Helpers

private lemma fin_two_vec_eq_iff {x y : Fin 2 → ℝ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  rw [funext_iff, Fin.forall_fin_two]

private lemma fin_two_lt_iff {x y : Fin 2 → ℝ} :
    x < y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 ∧ (x 0 < y 0 ∨ x 1 < y 1) := by
  rw [Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two, and_assoc]

private lemma mem_segment_fin_two_of_fst_lt {a b y : Fin 2 → ℝ} (hab : a 0 < b 0) :
    y ∈ segment ℝ a b ↔
      a 0 ≤ y 0 ∧ y 0 ≤ b 0 ∧ (y 1 - a 1) * (b 0 - a 0) = (b 1 - a 1) * (y 0 - a 0) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨hy0, hy1, heq⟩
    have hden : 0 < b 0 - a 0 := sub_pos.mpr hab
    refine ⟨(y 0 - a 0) / (b 0 - a 0), ⟨div_nonneg (sub_nonneg.mpr hy0) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right hy1 _)⟩, ?_⟩
    rw [fin_two_vec_eq_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : b 0 - a 0 ≠ 0 := hden.ne'
    constructor
    · field_simp [hne]; ring
    · field_simp [hne]; linarith

private lemma mem_segment_fin_two_of_fst_eq_snd_lt {a b y : Fin 2 → ℝ}
    (h0 : a 0 = b 0) (h1 : b 1 < a 1) :
    y ∈ segment ℝ a b ↔ y 0 = a 0 ∧ b 1 ≤ y 1 ∧ y 1 ≤ a 1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hy1, hy2⟩
    have hden : 0 < a 1 - b 1 := sub_pos.mpr h1
    refine ⟨(a 1 - y 1) / (a 1 - b 1), ⟨div_nonneg (sub_nonneg.mpr hy2) hden.le,
      (div_le_one hden).mpr (sub_le_sub_left hy1 _)⟩, ?_⟩
    rw [fin_two_vec_eq_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : a 1 - b 1 ≠ 0 := hden.ne'
    constructor
    · rw [← h0, hy0]; field_simp [hne]; ring
    · field_simp [hne]; ring

private lemma mem_convexHull_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p₁ p₂ p₃ y : E} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (hy : a • p₁ + b • p₂ + c • p₃ = y) :
    y ∈ convexHull ℝ ({p₁, p₂, p₃} : Set E) := by
  have hconv := convex_convexHull ℝ ({p₁, p₂, p₃} : Set E)
  have hp₁ : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set E) := subset_convexHull ℝ _ (by simp)
  have hp₂ : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set E) := subset_convexHull ℝ _ (by simp)
  have hp₃ : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set E) := subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (add_nonneg hb hc) with hbc0 | hbc_pos
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    rw [← hy, ha1, hb0, hc0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact hp₁
  · have hq : (b / (b + c)) • p₂ + (c / (b + c)) • p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set E) :=
      hconv hp₂ hp₃ (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
        (by rw [← add_div, div_self hbc_pos.ne'])
    have hcomb : a • p₁ + (b + c) • ((b / (b + c)) • p₂ + (c / (b + c)) • p₃) = y := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_pos.ne',
        mul_div_cancel₀ _ hbc_pos.ne', ← add_assoc, hy]
    rw [← hcomb]
    exact hconv hp₁ hq ha (add_nonneg hb hc) (by linarith)

private lemma bilinear_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {p₁ p₂ p₃ p₄ : E}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) (hp₄ : p₄ ∈ S)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - u) • ((1 - v) • p₁ + v • p₂) + u • ((1 - v) • p₃ + v • p₄) ∈ S :=
  hS (hS hp₁ hp₂ (sub_nonneg.mpr hv1) hv0 (sub_add_cancel 1 v))
    (hS hp₃ hp₄ (sub_nonneg.mpr hv1) hv0 (sub_add_cancel 1 v))
    (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)

private lemma finset_fin_two_eq_of_nonempty (I : Finset (Fin 2)) (hI : I.Nonempty) :
    I = {0} ∨ I = {1} ∨ I = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · right; right; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · exfalso
    obtain ⟨i, hi⟩ := hI
    fin_cases i <;> contradiction

private lemma mem_paretoSet_subproblemObj_singleton_iff {Y : Set (Fin 2 → ℝ)} {i₀ : Fin 2}
    {y : Fin 2 → ℝ} :
    y ∈ paretoSet Y (subproblemObj id {i₀}) ↔ y ∈ Y ∧ ∀ x ∈ Y, y i₀ ≤ x i₀ := by
  rw [mem_paretoSet_subproblemObj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [Finset.mem_singleton, forall_eq, exists_eq_left, id_eq, and_iff_right_of_imp lt_le,
    not_lt]
  where lt_le {a b : ℝ} (h : a < b) : a ≤ b := h.le

private lemma iUnion_subproblem_subset_of_endpoints {Y : Set (Fin 2 → ℝ)}
    (h0 : paretoSet Y (subproblemObj id {0}) ⊆ paretoSet Y id)
    (h1 : paretoSet Y (subproblemObj id {1}) ⊆ paretoSet Y id) :
    (⋃ (I : Finset (Fin 2)) (_ : I.Nonempty), paretoSet Y (subproblemObj id I)) ⊆
      paretoSet Y id := by
  intro y hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨I, hI, hyI⟩ := hy
  rcases finset_fin_two_eq_of_nonempty I hI with rfl | rfl | rfl
  · exact h0 hyI
  · exact h1 hyI
  · simpa only [paretoSet_subproblemObj_univ] using hyI

private lemma upperImage_subset_of_subset_upperImage {ι : Type*} {A B : Set (ι → ℝ)}
    (hsub : A ⊆ upperImage B id) : upperImage A id ⊆ upperImage B id := by
  intro z hz
  obtain ⟨a, haA, haz⟩ := mem_upperImage_iff.mp hz
  obtain ⟨b, hbB, hba⟩ := mem_upperImage_iff.mp (hsub haA)
  exact mem_upperImage_iff.mpr ⟨b, hbB, fun i ↦ (hba i).trans (haz i)⟩

end Helpers

/-! ### Example 3.1 -/

section Example1

/-- Convex hull of `(0, 1)`, `(1, 0)`, `(2, 1)`, `(1, 2)` in `Fin 2 → ℝ`. -/
@[expose] def ex1Domain : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![0, 1], ![1, 0], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ))

/-- Definitional equality for `ex1Domain`. -/
theorem ex1Domain_def :
    ex1Domain = convexHull ℝ ({![0, 1], ![1, 0], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)) := rfl

/-- Inequality characterization of `ex1Domain`. -/
theorem ex1Domain_eq :
    ex1Domain = {y | 1 ≤ y 0 + y 1 ∧ y 0 + y 1 ≤ 3 ∧ -1 ≤ y 0 - y 1 ∧ y 0 - y 1 ≤ 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [ex1Domain_def]
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl | rfl) <;>
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro y ⟨h1, h2, h3, h4⟩
    rw [ex1Domain_def]
    have hconv := convex_convexHull ℝ ({![0, 1], ![1, 0], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ))
    have hmem : (1 - (y 0 + y 1 - 1) / 2) •
          ((1 - (y 0 - y 1 + 1) / 2) • (![0, 1] : Fin 2 → ℝ) +
            ((y 0 - y 1 + 1) / 2) • ![1, 0]) +
        ((y 0 + y 1 - 1) / 2) •
          ((1 - (y 0 - y 1 + 1) / 2) • (![1, 2] : Fin 2 → ℝ) +
            ((y 0 - y 1 + 1) / 2) • ![2, 1]) ∈
        convexHull ℝ ({![0, 1], ![1, 0], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)) :=
      bilinear_mem_convex hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (by linarith) (by linarith) (by linarith)
    convert hmem using 1
    rw [fin_two_vec_eq_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor <;> ring

private lemma mem_segment_ex1_iff {y : Fin 2 → ℝ} :
    y ∈ segment ℝ (![0, 1] : Fin 2 → ℝ) ![1, 0] ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := by
  rw [mem_segment_fin_two_of_fst_lt (a := ![0, 1]) (b := ![1, 0]) (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hy0, hy1, heq⟩; exact ⟨hy0, by linarith, by linarith⟩
  · rintro ⟨hy0, hy1, hsum⟩; exact ⟨hy0, by linarith, by linarith⟩

/-- The free disposal hull `upperImage ex1Domain id` is convex. -/
theorem convex_upperImage_ex1Domain : Convex ℝ (upperImage ex1Domain id) :=
  convex_upperImage_id (ex1Domain_def ▸ convex_convexHull ℝ _)

/-- On `ex1Domain`, the efficient set of the first coordinate subproblem is `{(0, 1)}`. -/
theorem paretoSet_ex1Domain_zero : paretoSet ex1Domain (subproblemObj id {0}) = {![0, 1]} := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex1Domain_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, _, h3, _⟩, hmin⟩
    have hle : y 0 ≤ 0 := by simpa using hmin ![0, 1] (by norm_num)
    rw [fin_two_vec_eq_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> linarith
  · rintro rfl
    refine ⟨by norm_num, fun x ⟨hx1, _, hx3, _⟩ ↦ ?_⟩
    simp only [Matrix.cons_val_zero]; linarith

/-- On `ex1Domain`, the efficient set of the second coordinate subproblem is `{(1, 0)}`. -/
theorem paretoSet_ex1Domain_one : paretoSet ex1Domain (subproblemObj id {1}) = {![1, 0]} := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex1Domain_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, _, _, h4⟩, hmin⟩
    have hle : y 1 ≤ 0 := by simpa using hmin ![1, 0] (by norm_num)
    rw [fin_two_vec_eq_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> linarith
  · rintro rfl
    refine ⟨by norm_num, fun x ⟨hx1, _, _, hx4⟩ ↦ ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith

/-- On `ex1Domain`, the Pareto efficient set is the segment from `(0, 1)` to `(1, 0)`. -/
theorem paretoSet_ex1Domain :
    paretoSet ex1Domain id = segment ℝ (![0, 1] : Fin 2 → ℝ) ![1, 0] := by
  ext y
  rw [mem_paretoSet_iff, isEfficient_iff, ex1Domain_eq, mem_segment_ex1_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hnd⟩
    have hy0 : 0 ≤ y 0 := by linarith
    have hy1 : 0 ≤ y 1 := by linarith
    refine ⟨hy0, hy1, le_antisymm ?_ h1⟩
    by_contra hgt
    push Not at hgt
    by_cases hy0_ge : 1 ≤ y 0
    · refine hnd ![1, 0] (by norm_num) ?_
      rw [fin_two_lt_iff]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hy0_ge, hy1, ?_⟩
      by_cases hlt0 : 1 < y 0
      · exact Or.inl hlt0
      · exact Or.inr (by linarith)
    · push Not at hy0_ge
      refine hnd ![y 0, 1 - y 0]
        ⟨by simp, by simp, by simp; linarith, by simp; linarith⟩ ?_
      rw [fin_two_lt_iff]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨le_rfl, by linarith, Or.inr (by linarith)⟩
  · rintro ⟨hy0, hy1, hsum⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun x ⟨hx1, _, _, _⟩ hlt ↦ ?_⟩
    rw [fin_two_lt_iff] at hlt
    simp only [id_eq] at hlt
    rcases hlt with ⟨hle0, hle1, h0 | h1⟩ <;> linarith

/-- On `ex1Domain`, every nonempty coordinate subproblem Pareto set lies in
`paretoSet ex1Domain id`. -/
theorem iUnion_subproblem_subset_ex1Domain :
    (⋃ (I : Finset (Fin 2)) (_ : I.Nonempty), paretoSet ex1Domain (subproblemObj id I)) ⊆
      paretoSet ex1Domain id := by
  refine iUnion_subproblem_subset_of_endpoints ?_ ?_
  · rw [paretoSet_ex1Domain_zero, paretoSet_ex1Domain, Set.singleton_subset_iff]
    exact left_mem_segment ℝ _ _
  · rw [paretoSet_ex1Domain_one, paretoSet_ex1Domain, Set.singleton_subset_iff]
    exact right_mem_segment ℝ _ _

/-- On `ex1Domain`, the weakly efficient set coincides with the efficient set. -/
theorem weakParetoSet_eq_paretoSet_ex1Domain :
    weakParetoSet ex1Domain id = paretoSet ex1Domain id :=
  (weakParetoSet_eq_paretoSet_iff_of_convex_upperImage convex_upperImage_ex1Domain).mpr
    iUnion_subproblem_subset_ex1Domain

/-- On `ex1Domain`, the weakly efficient set is the segment from `(0, 1)` to `(1, 0)`. -/
theorem weakParetoSet_ex1Domain :
    weakParetoSet ex1Domain id = segment ℝ (![0, 1] : Fin 2 → ℝ) ![1, 0] :=
  weakParetoSet_eq_paretoSet_ex1Domain.trans paretoSet_ex1Domain

end Example1

/-! ### Example 3.2 -/

section Example2

/-- Convex hull of `(0, 2)`, `(0, 1)`, `(1, 0)`, `(2, 0)` in `Fin 2 → ℝ`. -/
@[expose] def ex2Domain : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![0, 2], ![0, 1], ![1, 0], ![2, 0]} : Set (Fin 2 → ℝ))

/-- Definitional equality for `ex2Domain`. -/
theorem ex2Domain_def :
    ex2Domain = convexHull ℝ ({![0, 2], ![0, 1], ![1, 0], ![2, 0]} : Set (Fin 2 → ℝ)) := rfl

/-- Inequality characterization of `ex2Domain`. -/
theorem ex2Domain_eq :
    ex2Domain = {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 1 ≤ y 0 + y 1 ∧ y 0 + y 1 ≤ 2} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [ex2Domain_def]
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl | rfl) <;>
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · rintro x ⟨hx0, hx1, hx2, hx3⟩ y ⟨hy0, hy1, hy2, hy3⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro y ⟨h0, h1, h2, h3⟩
    rw [ex2Domain_def]
    have hconv := convex_convexHull ℝ ({![0, 2], ![0, 1], ![1, 0], ![2, 0]} : Set (Fin 2 → ℝ))
    let s : ℝ := y 0 + y 1
    have hs_pos : 0 < s := by linarith
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hmem : (1 - (s - 1)) • ((1 - y 0 / s) • (![0, 1] : Fin 2 → ℝ) + (y 0 / s) • ![1, 0]) +
          (s - 1) • ((1 - y 0 / s) • (![0, 2] : Fin 2 → ℝ) + (y 0 / s) • ![2, 0]) ∈
        convexHull ℝ ({![0, 2], ![0, 1], ![1, 0], ![2, 0]} : Set (Fin 2 → ℝ)) :=
      bilinear_mem_convex hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (by linarith) (div_nonneg h0 hs_pos.le)
        ((div_le_one hs_pos).mpr (by dsimp [s]; linarith))
    convert hmem using 1
    rw [fin_two_vec_eq_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · field_simp [hs_ne]; dsimp [s]; ring
    · field_simp [hs_ne]; dsimp [s]; ring

/-- The free disposal hulls of `ex2Domain` and `ex1Domain` coincide. -/
theorem upperImage_ex2Domain_eq_ex1Domain : upperImage ex2Domain id = upperImage ex1Domain id := by
  have hconv2 : Convex ℝ (upperImage ex2Domain id) :=
    convex_upperImage_id (ex2Domain_def ▸ convex_convexHull ℝ _)
  refine Set.Subset.antisymm (upperImage_subset_of_subset_upperImage ?_)
    (upperImage_subset_of_subset_upperImage ?_)
  · rw [ex2Domain_def]
    refine convexHull_min ?_ convex_upperImage_ex1Domain
    rintro y (rfl | rfl | rfl | rfl)
    · exact mem_upperImage_iff.mpr
        ⟨![0, 1], subset_convexHull ℝ _ (by simp), fun i ↦ by fin_cases i <;> norm_num⟩
    · exact mem_upperImage_of_mem (subset_convexHull ℝ _ (by simp))
    · exact mem_upperImage_of_mem (subset_convexHull ℝ _ (by simp))
    · exact mem_upperImage_iff.mpr
        ⟨![1, 0], subset_convexHull ℝ _ (by simp), fun i ↦ by fin_cases i <;> norm_num⟩
  · rw [ex1Domain_def]
    refine convexHull_min ?_ hconv2
    rintro y (rfl | rfl | rfl | rfl)
    · exact mem_upperImage_of_mem (subset_convexHull ℝ _ (by simp))
    · exact mem_upperImage_of_mem (subset_convexHull ℝ _ (by simp))
    · exact mem_upperImage_iff.mpr
        ⟨![1, 0], subset_convexHull ℝ _ (by simp), fun i ↦ by fin_cases i <;> norm_num⟩
    · exact mem_upperImage_iff.mpr
        ⟨![0, 1], subset_convexHull ℝ _ (by simp), fun i ↦ by fin_cases i <;> norm_num⟩

/-- The free disposal hull `upperImage ex2Domain id` is convex. -/
theorem convex_upperImage_ex2Domain : Convex ℝ (upperImage ex2Domain id) :=
  upperImage_ex2Domain_eq_ex1Domain ▸ convex_upperImage_ex1Domain

/-- On `ex2Domain`, the efficient set of the first coordinate subproblem is
`segment ℝ ![0, 2] ![0, 1]`. -/
theorem paretoSet_ex2Domain_zero :
    paretoSet ex2Domain (subproblemObj id {0}) = segment ℝ (![0, 2] : Fin 2 → ℝ) ![0, 1] := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex2Domain_eq,
    mem_segment_fin_two_of_fst_eq_snd_lt (a := ![0, 2]) (b := ![0, 1]) rfl (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, hmin⟩
    have hle : y 0 ≤ 0 := by simpa using hmin ![0, 1] (by norm_num)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hy0, hy1, hy2⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun x ⟨hx0, _, _, _⟩ ↦ ?_⟩
    linarith

/-- On `ex2Domain`, the efficient set of the second coordinate subproblem is
`segment ℝ ![1, 0] ![2, 0]`. -/
theorem paretoSet_ex2Domain_one :
    paretoSet ex2Domain (subproblemObj id {1}) = segment ℝ (![1, 0] : Fin 2 → ℝ) ![2, 0] := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex2Domain_eq,
    mem_segment_fin_two_of_fst_lt (a := ![1, 0]) (b := ![2, 0]) (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, hmin⟩
    have hle : y 1 ≤ 0 := by simpa using hmin ![1, 0] (by norm_num)
    have hy1_eq : y 1 = 0 := le_antisymm hle h1
    exact ⟨by linarith, by linarith, by simp [hy1_eq]⟩
  · rintro ⟨hy0, hy1, heq⟩
    have hy1_eq : y 1 = 0 := by linarith
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun x ⟨_, hx1, _, _⟩ ↦ ?_⟩
    linarith

/-- On `ex2Domain`, the Pareto efficient set is the segment from `(0, 1)` to `(1, 0)`. -/
theorem paretoSet_ex2Domain :
    paretoSet ex2Domain id = segment ℝ (![0, 1] : Fin 2 → ℝ) ![1, 0] := by
  ext y
  rw [mem_paretoSet_iff, isEfficient_iff, ex2Domain_eq, mem_segment_ex1_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, hnd⟩
    refine ⟨h0, h1, le_antisymm ?_ h2⟩
    by_contra hgt
    push Not at hgt
    by_cases hy0_ge : 1 ≤ y 0
    · refine hnd ![1, 0] (by norm_num) ?_
      rw [fin_two_lt_iff]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hy0_ge, h1, ?_⟩
      by_cases hlt0 : 1 < y 0
      · exact Or.inl hlt0
      · exact Or.inr (by linarith)
    · push Not at hy0_ge
      refine hnd ![y 0, 1 - y 0]
        ⟨by simpa only [Matrix.cons_val_zero] using h0, by simp; linarith, by simp, by simp⟩ ?_
      rw [fin_two_lt_iff]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨le_rfl, by linarith, Or.inr (by linarith)⟩
  · rintro ⟨hy0, hy1, hsum⟩
    refine ⟨⟨hy0, hy1, by linarith, by linarith⟩, fun x ⟨_, _, hx2, _⟩ hlt ↦ ?_⟩
    rw [fin_two_lt_iff] at hlt
    simp only [id_eq] at hlt
    rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith

/-- On `ex2Domain`, the weakly efficient set is the union of the segments `[(0, 2), (0, 1)]`,
`[(0, 1), (1, 0)]`, and `[(1, 0), (2, 0)]`. -/
theorem weakParetoSet_ex2Domain :
    weakParetoSet ex2Domain id =
      segment ℝ (![0, 2] : Fin 2 → ℝ) ![0, 1] ∪
        segment ℝ (![0, 1] : Fin 2 → ℝ) ![1, 0] ∪
        segment ℝ (![1, 0] : Fin 2 → ℝ) ![2, 0] := by
  ext y
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff, Set.mem_union, Set.mem_union,
    ← paretoSet_ex2Domain_zero, ← paretoSet_ex2Domain, ← paretoSet_ex2Domain_one,
    mem_paretoSet_subproblemObj_singleton_iff, mem_paretoSet_subproblemObj_singleton_iff,
    paretoSet_ex2Domain, mem_segment_ex1_iff, ex2Domain_eq]
  constructor
  · rintro ⟨⟨hy0, hy1, hy2, hy3⟩, hwnd⟩
    by_cases h0 : y 0 = 0
    · left; left; exact ⟨⟨hy0, hy1, hy2, hy3⟩, fun x ⟨hx0, _, _, _⟩ ↦ by linarith⟩
    · by_cases h1 : y 1 = 0
      · right; exact ⟨⟨hy0, hy1, hy2, hy3⟩, fun x ⟨_, hx1, _, _⟩ ↦ by linarith⟩
      · left; right
        refine ⟨hy0, hy1, le_antisymm ?_ hy2⟩
        by_contra hsum_gt
        push Not at hsum_gt
        have hy0_pos : 0 < y 0 := lt_of_le_of_ne hy0 (Ne.symm h0)
        have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy1 (Ne.symm h1)
        let δ : ℝ := min (y 0 / 2) (min (y 1 / 2) ((y 0 + y 1 - 1) / 3))
        have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
        have hδ0 : δ ≤ y 0 / 2 := min_le_left _ _
        have hδ1 : δ ≤ y 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hδs : δ ≤ (y 0 + y 1 - 1) / 3 := (min_le_right _ _).trans (min_le_right _ _)
        refine hwnd ![y 0 - δ, y 1 - δ] ⟨by simp; linarith, by simp; linarith,
          by simp; linarith, by simp; linarith⟩ ?_
        rw [stronglyDominates_fin_two]
        simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, by linarith⟩
  · rintro ((⟨hy, hmin0⟩ | ⟨hy0, hy1, hsum⟩) | ⟨hy, hmin1⟩)
    · refine ⟨hy, fun x hx hdom ↦ ?_⟩
      rw [stronglyDominates_fin_two] at hdom
      simp only [id_eq] at hdom
      linarith [hmin0 x hx, hdom.1]
    · refine ⟨⟨hy0, hy1, by linarith, by linarith⟩, fun x ⟨_, _, hx2, _⟩ hdom ↦ ?_⟩
      rw [stronglyDominates_fin_two] at hdom
      simp only [id_eq] at hdom
      linarith
    · refine ⟨hy, fun x hx hdom ↦ ?_⟩
      rw [stronglyDominates_fin_two] at hdom
      simp only [id_eq] at hdom
      linarith [hmin1 x hx, hdom.2]

/-- On `ex2Domain`, the union of subproblem Pareto sets is not contained in
`paretoSet ex2Domain id`. -/
theorem not_iUnion_subproblem_subset_ex2Domain :
    ¬ ((⋃ (I : Finset (Fin 2)) (_ : I.Nonempty), paretoSet ex2Domain (subproblemObj id I)) ⊆
      paretoSet ex2Domain id) := by
  intro hsub
  have hmem : (![0, 2] : Fin 2 → ℝ) ∈
      ⋃ (I : Finset (Fin 2)) (_ : I.Nonempty), paretoSet ex2Domain (subproblemObj id I) := by
    refine Set.mem_iUnion₂.mpr ⟨{0}, Finset.singleton_nonempty 0, ?_⟩
    rw [paretoSet_ex2Domain_zero]
    exact left_mem_segment ℝ _ _
  have hp := hsub hmem
  rw [paretoSet_ex2Domain, mem_segment_ex1_iff] at hp
  norm_num at hp

/-- On `ex2Domain`, the weakly efficient set is not equal to the efficient set. -/
theorem weakParetoSet_ne_paretoSet_ex2Domain :
    weakParetoSet ex2Domain id ≠ paretoSet ex2Domain id := by
  rw [ne_eq, weakParetoSet_eq_paretoSet_iff_of_convex_upperImage convex_upperImage_ex2Domain]
  exact not_iUnion_subproblem_subset_ex2Domain

end Example2

/-! ### Example 3.3 -/

section Example3

/-- Union of three triangles spanning `(0, 3)`, `(1, 2)`, `(1, 1)`, `(2, 0)`, and `(2, 3)` in
`Fin 2 → ℝ`. -/
@[expose] def ex3Domain : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![0, 3], ![1, 2], ![2, 3]} : Set (Fin 2 → ℝ)) ∪
    convexHull ℝ ({![1, 2], ![1, 1], ![2, 3]} : Set (Fin 2 → ℝ)) ∪
    convexHull ℝ ({![1, 1], ![2, 0], ![2, 3]} : Set (Fin 2 → ℝ))

/-- Definitional equality for `ex3Domain`. -/
theorem ex3Domain_def :
    ex3Domain =
      convexHull ℝ ({![0, 3], ![1, 2], ![2, 3]} : Set (Fin 2 → ℝ)) ∪
        convexHull ℝ ({![1, 2], ![1, 1], ![2, 3]} : Set (Fin 2 → ℝ)) ∪
        convexHull ℝ ({![1, 1], ![2, 0], ![2, 3]} : Set (Fin 2 → ℝ)) := rfl

/-- Piecewise inequality characterization of `ex3Domain`. -/
theorem ex3Domain_eq :
    ex3Domain =
      {y | (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 3 - y 0 ≤ y 1 ∧ y 1 ≤ 3) ∨
        (1 ≤ y 0 ∧ y 0 ≤ 2 ∧ 2 - y 0 ≤ y 1 ∧ y 1 ≤ 3)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [ex3Domain_def]
    have h23 : ∀ S : Set (Fin 2 → ℝ),
        S ⊆ {y : Fin 2 → ℝ | 1 ≤ y 0 ∧ y 0 ≤ 2 ∧ 2 - y 0 ≤ y 1 ∧ y 1 ≤ 3} →
        convexHull ℝ S ⊆
          {y | (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 3 - y 0 ≤ y 1 ∧ y 1 ≤ 3) ∨
            (1 ≤ y 0 ∧ y 0 ≤ 2 ∧ 2 - y 0 ≤ y 1 ∧ y 1 ≤ 3)} := by
      intro S hS y hy
      have hy' : y ∈ {y : Fin 2 → ℝ | 1 ≤ y 0 ∧ y 0 ≤ 2 ∧ 2 - y 0 ≤ y 1 ∧ y 1 ≤ 3} := by
        refine convexHull_min hS ?_ hy
        rintro u ⟨hu0, hu1, hu2, hu3⟩ v ⟨hv0, hv1, hv2, hv3⟩ a b ha hb hab
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      exact Or.inr hy'
    refine Set.union_subset (Set.union_subset ?_ (h23 _ ?_)) (h23 _ ?_)
    · intro y hy
      have hy' : y ∈ {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ 2 ∧ 3 - y 0 ≤ y 1 ∧ y 1 ≤ 3} := by
        refine convexHull_min ?_ ?_ hy
        · rintro u (rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
        · rintro u ⟨hu0, hu1, hu2, hu3⟩ v ⟨hv0, hv1, hv2, hv3⟩ a b ha hb hab
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      rcases hy' with ⟨hy0, hy1, hy2, hy3⟩
      by_cases hle : y 0 ≤ 1
      · left; exact ⟨hy0, hle, hy2, hy3⟩
      · right; exact ⟨by linarith, hy1, by linarith, hy3⟩
    · rintro u (rfl | rfl | rfl) <;>
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · rintro u (rfl | rfl | rfl) <;>
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  · rintro y (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · rw [ex3Domain_def]
      left; left
      refine mem_convexHull_three (a := (y 1 - y 0 - 1) / 2) (b := 3 - y 1)
        (c := (y 0 + y 1 - 3) / 2) (by linarith) (by linarith) (by linarith) (by ring) ?_
      rw [fin_two_vec_eq_iff]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      constructor <;> ring
    · rw [ex3Domain_def]
      by_cases hline1 : 1 + y 0 ≤ y 1
      · left; left
        refine mem_convexHull_three (a := (y 1 - y 0 - 1) / 2) (b := 3 - y 1)
          (c := (y 0 + y 1 - 3) / 2) (by linarith) (by linarith) (by linarith) (by ring) ?_
        rw [fin_two_vec_eq_iff]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        constructor <;> ring
      · by_cases hline2 : 2 * y 0 - 1 ≤ y 1
        · left; right
          refine mem_convexHull_three (a := y 1 - 2 * y 0 + 1) (b := y 0 + 1 - y 1)
            (c := y 0 - 1) (by linarith) (by linarith) (by linarith) (by ring) ?_
          rw [fin_two_vec_eq_iff]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          constructor <;> ring
        · right
          refine mem_convexHull_three (a := 2 - y 0) (b := (2 * y 0 - 1 - y 1) / 3)
            (c := (y 1 + y 0 - 2) / 3) (by linarith) (by linarith) (by linarith) (by ring) ?_
          rw [fin_two_vec_eq_iff]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          constructor <;> ring

private lemma mem_segment_ex3_left_iff {y : Fin 2 → ℝ} :
    y ∈ segment ℝ (![0, 3] : Fin 2 → ℝ) ![1, 2] ↔ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 0 + y 1 = 3 := by
  rw [mem_segment_fin_two_of_fst_lt (a := ![0, 3]) (b := ![1, 2]) (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1, heq⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩; exact ⟨h0, h1, by linarith⟩

private lemma mem_segment_ex3_right_iff {y : Fin 2 → ℝ} :
    y ∈ segment ℝ (![1, 1] : Fin 2 → ℝ) ![2, 0] ↔ 1 ≤ y 0 ∧ y 0 ≤ 2 ∧ y 0 + y 1 = 2 := by
  rw [mem_segment_fin_two_of_fst_lt (a := ![1, 1]) (b := ![2, 0]) (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1, heq⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩; exact ⟨h0, h1, by linarith⟩

/-- On `ex3Domain`, the efficient set of the first coordinate subproblem is `{(0, 3)}`. -/
theorem paretoSet_ex3Domain_zero : paretoSet ex3Domain (subproblemObj id {0}) = {![0, 3]} := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex3Domain_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩ | ⟨h0, _, _, _⟩, hmin⟩
    · have hle : y 0 ≤ 0 := by simpa using hmin ![0, 3] (by left; norm_num)
      rw [fin_two_vec_eq_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> linarith
    · exfalso
      have hle : y 0 ≤ 0 := by simpa using hmin ![0, 3] (by left; norm_num)
      linarith
  · rintro rfl
    refine ⟨by left; norm_num, fun x hx ↦ ?_⟩
    rcases hx with ⟨hx0, _, _, _⟩ | ⟨hx0, _, _, _⟩ <;> simp only [Matrix.cons_val_zero] <;> linarith

/-- On `ex3Domain`, the efficient set of the second coordinate subproblem is `{(2, 0)}`. -/
theorem paretoSet_ex3Domain_one : paretoSet ex3Domain (subproblemObj id {1}) = {![2, 0]} := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex3Domain_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h1, h2, _⟩ | ⟨h0, h1, h2, h3⟩, hmin⟩
    · exfalso
      have hle : y 1 ≤ 0 := by simpa using hmin ![2, 0] (by right; norm_num)
      linarith
    · have hle : y 1 ≤ 0 := by simpa using hmin ![2, 0] (by right; norm_num)
      rw [fin_two_vec_eq_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> linarith
  · rintro rfl
    refine ⟨by right; norm_num, fun x hx ↦ ?_⟩
    rcases hx with ⟨_, hx1, hx2, _⟩ | ⟨_, hx1, hx2, _⟩ <;>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] <;> linarith

/-- On `ex3Domain`, the Pareto efficient set is
`(segment ℝ ![0, 3] ![1, 2] ∪ segment ℝ ![1, 1] ![2, 0]) \ {![1, 2]}`. -/
theorem paretoSet_ex3Domain :
    paretoSet ex3Domain id =
      (segment ℝ (![0, 3] : Fin 2 → ℝ) ![1, 2] ∪ segment ℝ (![1, 1] : Fin 2 → ℝ) ![2, 0]) \
        {![1, 2]} := by
  ext y
  rw [mem_paretoSet_iff, isEfficient_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    mem_segment_ex3_left_iff, mem_segment_ex3_right_iff, ex3Domain_eq]
  constructor
  · rintro ⟨hy, hnd⟩
    have hne : y ≠ ![1, 2] := by
      intro heq; subst heq
      refine hnd ![1, 1] (by right; norm_num) ?_
      rw [fin_two_lt_iff]
      norm_num
    refine ⟨?_, hne⟩
    rcases hy with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · left
      refine ⟨h0, h1, le_antisymm ?_ (by linarith)⟩
      by_contra hgt
      push Not at hgt
      by_cases hy0_eq : y 0 = 1
      · refine hnd ![1, 1] (by right; norm_num) ?_
        rw [fin_two_lt_iff]
        simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
      · refine hnd ![y 0, 3 - y 0]
          (by left; exact ⟨by simp; linarith, by simp; linarith, by simp, by simp; linarith⟩) ?_
        rw [fin_two_lt_iff]
        simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨le_rfl, by linarith, Or.inr (by linarith)⟩
    · right
      refine ⟨h0, h1, le_antisymm ?_ (by linarith)⟩
      by_contra hgt
      push Not at hgt
      refine hnd ![y 0, 2 - y 0]
        (by right; exact ⟨by simp; linarith, by simp; linarith, by simp, by simp; linarith⟩) ?_
      rw [fin_two_lt_iff]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨le_rfl, by linarith, Or.inr (by linarith)⟩
  · rintro ⟨⟨hy0, hy1, hsum⟩ | ⟨hy0, hy1, hsum⟩, hne⟩
    · have hy0_lt : y 0 < 1 := by
        refine lt_of_le_of_ne hy1 fun heq ↦ hne ?_
        rw [fin_two_vec_eq_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨heq, by linarith⟩
      refine ⟨by left; exact ⟨hy0, hy1, by linarith, by linarith⟩, fun x hx hlt ↦ ?_⟩
      rw [fin_two_lt_iff] at hlt
      simp only [id_eq] at hlt
      rcases hx with ⟨hx0, hx1, hx2, hx3⟩ | ⟨hx0, hx1, hx2, hx3⟩
      · rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith
      · linarith
    · refine ⟨by right; exact ⟨hy0, hy1, by linarith, by linarith⟩, fun x hx hlt ↦ ?_⟩
      rw [fin_two_lt_iff] at hlt
      simp only [id_eq] at hlt
      rcases hx with ⟨hx0, hx1, hx2, hx3⟩ | ⟨hx0, hx1, hx2, hx3⟩
      · linarith
      · rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith

/-- On `ex3Domain`, the weakly efficient set is the union of the segments `[(0, 3), (1, 2)]`,
`[(1, 2), (1, 1)]`, and `[(1, 1), (2, 0)]`. -/
theorem weakParetoSet_ex3Domain :
    weakParetoSet ex3Domain id =
      segment ℝ (![0, 3] : Fin 2 → ℝ) ![1, 2] ∪
        segment ℝ (![1, 2] : Fin 2 → ℝ) ![1, 1] ∪
        segment ℝ (![1, 1] : Fin 2 → ℝ) ![2, 0] := by
  ext y
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff, Set.mem_union, Set.mem_union,
    mem_segment_ex3_left_iff,
    mem_segment_fin_two_of_fst_eq_snd_lt (a := ![1, 2]) (b := ![1, 1]) rfl (by norm_num),
    mem_segment_ex3_right_iff, ex3Domain_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hy, hwnd⟩
    rcases hy with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · left; left
      refine ⟨h0, h1, le_antisymm ?_ (by linarith)⟩
      by_contra hgt
      push Not at hgt
      have hy0_pos : 0 < y 0 := lt_of_le_of_ne h0 fun heq ↦ by linarith
      let δ : ℝ := min (y 0 / 2) ((y 0 + y 1 - 3) / 3)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
      have hδ0 : δ ≤ y 0 / 2 := min_le_left _ _
      have hδs : δ ≤ (y 0 + y 1 - 3) / 3 := min_le_right _ _
      refine hwnd ![y 0 - δ, y 1 - δ] (by
        left; exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
        ?_
      rw [stronglyDominates_fin_two]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩
    · by_cases hy0_eq : y 0 = 1
      · by_cases hy1_le : y 1 ≤ 2
        · left; right; exact ⟨hy0_eq, by linarith, hy1_le⟩
        · exfalso
          push Not at hy1_le
          let δ : ℝ := min (1 / 2) ((y 1 - 2) / 3)
          have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
          have hδ0 : δ ≤ 1 / 2 := min_le_left _ _
          have hδ1 : δ ≤ (y 1 - 2) / 3 := min_le_right _ _
          refine hwnd ![1 - δ, 2 + 2 * δ] (by
            left
            exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
            ?_
          rw [stronglyDominates_fin_two]
          simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith, by linarith⟩
      · right
        refine ⟨h0, h1, le_antisymm ?_ (by linarith)⟩
        by_contra hgt
        push Not at hgt
        have hy0_gt : 1 < y 0 := lt_of_le_of_ne h0 (Ne.symm hy0_eq)
        let δ : ℝ := min ((y 0 - 1) / 2) ((y 0 + y 1 - 2) / 3)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ0 : δ ≤ (y 0 - 1) / 2 := min_le_left _ _
        have hδs : δ ≤ (y 0 + y 1 - 2) / 3 := min_le_right _ _
        refine hwnd ![y 0 - δ, y 1 - δ] (by
          right; exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
          ?_
        rw [stronglyDominates_fin_two]
        simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith, by linarith⟩
  · rintro ((⟨h0, h1, hsum⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, hsum⟩)
    · refine ⟨by left; exact ⟨h0, h1, by linarith, by linarith⟩, fun x hx hdom ↦ ?_⟩
      rw [stronglyDominates_fin_two] at hdom
      simp only [id_eq] at hdom
      rcases hx with ⟨_, _, hx2, _⟩ | ⟨hx0, _, _, _⟩ <;> linarith
    · refine ⟨by right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun x hx hdom ↦ ?_⟩
      rw [stronglyDominates_fin_two] at hdom
      simp only [id_eq] at hdom
      rcases hx with ⟨_, hx1, hx2, _⟩ | ⟨hx0, _, _, _⟩ <;> linarith
    · refine ⟨by right; exact ⟨h0, h1, by linarith, by linarith⟩, fun x hx hdom ↦ ?_⟩
      rw [stronglyDominates_fin_two] at hdom
      simp only [id_eq] at hdom
      rcases hx with ⟨_, hx1, hx2, _⟩ | ⟨_, _, hx2, _⟩ <;> linarith

/-- On `ex3Domain`, every nonempty coordinate subproblem Pareto set lies in
`paretoSet ex3Domain id`. -/
theorem iUnion_subproblem_subset_ex3Domain :
    (⋃ (I : Finset (Fin 2)) (_ : I.Nonempty), paretoSet ex3Domain (subproblemObj id I)) ⊆
      paretoSet ex3Domain id := by
  refine iUnion_subproblem_subset_of_endpoints ?_ ?_
  · rw [paretoSet_ex3Domain_zero, paretoSet_ex3Domain, Set.singleton_subset_iff]
    refine ⟨Or.inl (left_mem_segment ℝ _ _), fun heq ↦ ?_⟩
    have h0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) heq
    norm_num at h0
  · rw [paretoSet_ex3Domain_one, paretoSet_ex3Domain, Set.singleton_subset_iff]
    refine ⟨Or.inr (right_mem_segment ℝ _ _), fun heq ↦ ?_⟩
    have h0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) heq
    norm_num at h0

/-- The free disposal hull `upperImage ex3Domain id` is not convex. -/
theorem not_convex_upperImage_ex3Domain : ¬ Convex ℝ (upperImage ex3Domain id) := by
  intro hconv
  have h1 : (![0, 3] : Fin 2 → ℝ) ∈ upperImage ex3Domain id := by
    refine mem_upperImage_of_mem ?_
    rw [ex3Domain_eq]; left; norm_num
  have h2 : (![1, 1] : Fin 2 → ℝ) ∈ upperImage ex3Domain id := by
    refine mem_upperImage_of_mem ?_
    rw [ex3Domain_eq]; right; norm_num
  have hmid := hconv h1 h2 (a := (1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, hx, hle⟩ := mem_upperImage_iff.mp hmid
  rw [ex3Domain_eq] at hx
  have hle0 : x 0 ≤ 1 / 2 := by
    have h0' := hle 0
    simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0'
    linarith
  have hle1 : x 1 ≤ 2 := by
    have h1' := hle 1
    simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1'
    linarith
  rcases hx with ⟨_, _, hx2, _⟩ | ⟨hx0, _, _, _⟩ <;> linarith

/-- On `ex3Domain`, the weakly efficient set is not equal to the efficient set. -/
theorem weakParetoSet_ne_paretoSet_ex3Domain :
    weakParetoSet ex3Domain id ≠ paretoSet ex3Domain id := by
  intro heq
  have hmem : (![1, 2] : Fin 2 → ℝ) ∈ weakParetoSet ex3Domain id := by
    rw [weakParetoSet_ex3Domain]
    exact Or.inl (Or.inl (right_mem_segment ℝ _ _))
  rw [heq, paretoSet_ex3Domain] at hmem
  exact hmem.2 rfl

end Example3

/-! ### Example 3.4 -/

section Example4

/-- Union of two triangles spanning `(0, 3)`, `(2, 2)`, `(3, 0)`, and `(3, 3)` in
`Fin 2 → ℝ`. -/
@[expose] def ex4Domain : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![0, 3], ![2, 2], ![3, 3]} : Set (Fin 2 → ℝ)) ∪
    convexHull ℝ ({![2, 2], ![3, 0], ![3, 3]} : Set (Fin 2 → ℝ))

/-- Definitional equality for `ex4Domain`. -/
theorem ex4Domain_def :
    ex4Domain =
      convexHull ℝ ({![0, 3], ![2, 2], ![3, 3]} : Set (Fin 2 → ℝ)) ∪
        convexHull ℝ ({![2, 2], ![3, 0], ![3, 3]} : Set (Fin 2 → ℝ)) := rfl

/-- Piecewise inequality characterization of `ex4Domain`. -/
theorem ex4Domain_eq :
    ex4Domain =
      {y | (0 ≤ y 0 ∧ y 0 ≤ 2 ∧ 3 - y 0 / 2 ≤ y 1 ∧ y 1 ≤ 3) ∨
        (2 ≤ y 0 ∧ y 0 ≤ 3 ∧ 6 - 2 * y 0 ≤ y 1 ∧ y 1 ≤ 3)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [ex4Domain_def]
    refine Set.union_subset ?_ ?_
    · intro y hy
      have hy' : y ∈ {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ 3 ∧ 3 - y 0 / 2 ≤ y 1 ∧ y 1 ≤ 3} := by
        refine convexHull_min ?_ ?_ hy
        · rintro u (rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
        · rintro u ⟨hu0, hu1, hu2, hu3⟩ v ⟨hv0, hv1, hv2, hv3⟩ a b ha hb hab
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      rcases hy' with ⟨hy0, hy1, hy2, hy3⟩
      by_cases hle : y 0 ≤ 2
      · left; exact ⟨hy0, hle, hy2, hy3⟩
      · right; exact ⟨by linarith, hy1, by linarith, hy3⟩
    · intro y hy
      have hy' : y ∈ {y : Fin 2 → ℝ | 2 ≤ y 0 ∧ y 0 ≤ 3 ∧ 6 - 2 * y 0 ≤ y 1 ∧ y 1 ≤ 3} := by
        refine convexHull_min ?_ ?_ hy
        · rintro u (rfl | rfl | rfl) <;>
            simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
        · rintro u ⟨hu0, hu1, hu2, hu3⟩ v ⟨hv0, hv1, hv2, hv3⟩ a b ha hb hab
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      exact Or.inr hy'
  · rintro y (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · rw [ex4Domain_def]
      left
      refine mem_convexHull_three (a := (y 1 - y 0) / 3) (b := 3 - y 1)
        (c := (y 0 + 2 * y 1 - 6) / 3) (by linarith) (by linarith) (by linarith) (by ring) ?_
      rw [fin_two_vec_eq_iff]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      constructor <;> ring
    · rw [ex4Domain_def]
      by_cases hdiag : y 0 ≤ y 1
      · left
        refine mem_convexHull_three (a := (y 1 - y 0) / 3) (b := 3 - y 1)
          (c := (y 0 + 2 * y 1 - 6) / 3) (by linarith) (by linarith) (by linarith) (by ring) ?_
        rw [fin_two_vec_eq_iff]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        constructor <;> ring
      · right
        refine mem_convexHull_three (a := 3 - y 0) (b := (y 0 - y 1) / 3)
          (c := (y 1 + 2 * y 0 - 6) / 3) (by linarith) (by linarith) (by linarith) (by ring) ?_
        rw [fin_two_vec_eq_iff]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        constructor <;> ring

private lemma mem_segment_ex4_left_iff {y : Fin 2 → ℝ} :
    y ∈ segment ℝ (![0, 3] : Fin 2 → ℝ) ![2, 2] ↔ 0 ≤ y 0 ∧ y 0 ≤ 2 ∧ y 1 = 3 - y 0 / 2 := by
  rw [mem_segment_fin_two_of_fst_lt (a := ![0, 3]) (b := ![2, 2]) (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1, heq⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, heq⟩; exact ⟨h0, h1, by linarith⟩

private lemma mem_segment_ex4_right_iff {y : Fin 2 → ℝ} :
    y ∈ segment ℝ (![2, 2] : Fin 2 → ℝ) ![3, 0] ↔ 2 ≤ y 0 ∧ y 0 ≤ 3 ∧ y 1 = 6 - 2 * y 0 := by
  rw [mem_segment_fin_two_of_fst_lt (a := ![2, 2]) (b := ![3, 0]) (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1, heq⟩; exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, heq⟩; exact ⟨h0, h1, by linarith⟩

/-- On `ex4Domain`, the efficient set of the first coordinate subproblem is `{(0, 3)}`. -/
theorem paretoSet_ex4Domain_zero : paretoSet ex4Domain (subproblemObj id {0}) = {![0, 3]} := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex4Domain_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩ | ⟨h0, _, _, _⟩, hmin⟩
    · have hle : y 0 ≤ 0 := by simpa using hmin ![0, 3] (by left; norm_num)
      rw [fin_two_vec_eq_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> linarith
    · exfalso
      have hle : y 0 ≤ 0 := by simpa using hmin ![0, 3] (by left; norm_num)
      linarith
  · rintro rfl
    refine ⟨by left; norm_num, fun x hx ↦ ?_⟩
    rcases hx with ⟨hx0, _, _, _⟩ | ⟨hx0, _, _, _⟩ <;> simp only [Matrix.cons_val_zero] <;> linarith

/-- On `ex4Domain`, the efficient set of the second coordinate subproblem is `{(3, 0)}`. -/
theorem paretoSet_ex4Domain_one : paretoSet ex4Domain (subproblemObj id {1}) = {![3, 0]} := by
  ext y
  rw [mem_paretoSet_subproblemObj_singleton_iff, ex4Domain_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h1, h2, _⟩ | ⟨h0, h1, h2, h3⟩, hmin⟩
    · exfalso
      have hle : y 1 ≤ 0 := by simpa using hmin ![3, 0] (by right; norm_num)
      linarith
    · have hle : y 1 ≤ 0 := by simpa using hmin ![3, 0] (by right; norm_num)
      rw [fin_two_vec_eq_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> linarith
  · rintro rfl
    refine ⟨by right; norm_num, fun x hx ↦ ?_⟩
    rcases hx with ⟨_, hx1, hx2, _⟩ | ⟨_, hx1, hx2, _⟩ <;>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] <;> linarith

private lemma weakParetoSet_ex4Domain_subset :
    weakParetoSet ex4Domain id ⊆
      segment ℝ (![0, 3] : Fin 2 → ℝ) ![2, 2] ∪ segment ℝ (![2, 2] : Fin 2 → ℝ) ![3, 0] := by
  intro y hy
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff, ex4Domain_eq] at hy
  rw [Set.mem_union, mem_segment_ex4_left_iff, mem_segment_ex4_right_iff]
  rcases hy with ⟨⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩, hwnd⟩
  · left
    refine ⟨h0, h1, le_antisymm ?_ h2⟩
    by_contra hgt
    push Not at hgt
    have hy0_pos : 0 < y 0 := lt_of_le_of_ne h0 fun heq ↦ by linarith
    let δ : ℝ := min (y 0 / 2) ((y 1 - (3 - y 0 / 2)) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ0 : δ ≤ y 0 / 2 := min_le_left _ _
    have hδ1 : δ ≤ (y 1 - (3 - y 0 / 2)) / 2 := min_le_right _ _
    refine hwnd ![y 0 - δ, y 1 - δ] (by
      left; exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩) ?_
    rw [stronglyDominates_fin_two]
    simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith⟩
  · by_cases hy0_eq : y 0 = 2
    · left
      refine ⟨by linarith, by linarith, le_antisymm ?_ (by linarith)⟩
      by_contra hgt
      push Not at hgt
      let δ : ℝ := min 1 ((y 1 - 2) / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ0 : δ ≤ 1 := min_le_left _ _
      have hδ1 : δ ≤ (y 1 - 2) / 2 := min_le_right _ _
      refine hwnd ![2 - δ, y 1 - δ] (by
        left; exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
        ?_
      rw [stronglyDominates_fin_two]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩
    · right
      refine ⟨h0, h1, le_antisymm ?_ h2⟩
      by_contra hgt
      push Not at hgt
      have hy0_gt : 2 < y 0 := lt_of_le_of_ne h0 (Ne.symm hy0_eq)
      let δ : ℝ := min ((y 0 - 2) / 2) ((y 1 - (6 - 2 * y 0)) / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ0 : δ ≤ (y 0 - 2) / 2 := min_le_left _ _
      have hδ1 : δ ≤ (y 1 - (6 - 2 * y 0)) / 4 := min_le_right _ _
      refine hwnd ![y 0 - δ, y 1 - δ] (by
        right; exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
        ?_
      rw [stronglyDominates_fin_two]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩

private lemma union_segments_subset_paretoSet_ex4Domain :
    segment ℝ (![0, 3] : Fin 2 → ℝ) ![2, 2] ∪ segment ℝ (![2, 2] : Fin 2 → ℝ) ![3, 0] ⊆
      paretoSet ex4Domain id := by
  intro y hy
  rw [mem_paretoSet_iff, isEfficient_iff, ex4Domain_eq]
  rw [Set.mem_union, mem_segment_ex4_left_iff, mem_segment_ex4_right_iff] at hy
  rcases hy with ⟨hy0, hy1, hy_eq⟩ | ⟨hy0, hy1, hy_eq⟩
  · refine ⟨by left; exact ⟨hy0, hy1, by linarith, by linarith⟩, fun x hx hlt ↦ ?_⟩
    rw [fin_two_lt_iff] at hlt
    simp only [id_eq] at hlt
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩ | ⟨hx0, hx1, hx2, hx3⟩
    · rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith
    · rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith
  · refine ⟨by right; exact ⟨hy0, hy1, by linarith, by linarith⟩, fun x hx hlt ↦ ?_⟩
    rw [fin_two_lt_iff] at hlt
    simp only [id_eq] at hlt
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩ | ⟨hx0, hx1, hx2, hx3⟩
    · rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith
    · rcases hlt with ⟨hle0, hle1, h0' | h1'⟩ <;> linarith

/-- On `ex4Domain`, the Pareto efficient set is
`segment ℝ ![0, 3] ![2, 2] ∪ segment ℝ ![2, 2] ![3, 0]`. -/
theorem paretoSet_ex4Domain :
    paretoSet ex4Domain id =
      segment ℝ (![0, 3] : Fin 2 → ℝ) ![2, 2] ∪ segment ℝ (![2, 2] : Fin 2 → ℝ) ![3, 0] :=
  Set.Subset.antisymm
    ((paretoSet_subset_weakParetoSet ex4Domain id).trans weakParetoSet_ex4Domain_subset)
    union_segments_subset_paretoSet_ex4Domain

/-- On `ex4Domain`, the weakly efficient set is
`segment ℝ ![0, 3] ![2, 2] ∪ segment ℝ ![2, 2] ![3, 0]`. -/
theorem weakParetoSet_ex4Domain :
    weakParetoSet ex4Domain id =
      segment ℝ (![0, 3] : Fin 2 → ℝ) ![2, 2] ∪ segment ℝ (![2, 2] : Fin 2 → ℝ) ![3, 0] :=
  Set.Subset.antisymm weakParetoSet_ex4Domain_subset
    (union_segments_subset_paretoSet_ex4Domain.trans (paretoSet_subset_weakParetoSet ex4Domain id))

/-- On `ex4Domain`, the weakly efficient set coincides with the efficient set. -/
theorem weakParetoSet_eq_paretoSet_ex4Domain :
    weakParetoSet ex4Domain id = paretoSet ex4Domain id :=
  weakParetoSet_ex4Domain.trans paretoSet_ex4Domain.symm

/-- On `ex4Domain`, every nonempty coordinate subproblem Pareto set lies in
`paretoSet ex4Domain id`. -/
theorem iUnion_subproblem_subset_ex4Domain :
    (⋃ (I : Finset (Fin 2)) (_ : I.Nonempty), paretoSet ex4Domain (subproblemObj id I)) ⊆
      paretoSet ex4Domain id := by
  refine iUnion_subproblem_subset_of_endpoints ?_ ?_
  · rw [paretoSet_ex4Domain_zero, paretoSet_ex4Domain, Set.singleton_subset_iff]
    exact Or.inl (left_mem_segment ℝ _ _)
  · rw [paretoSet_ex4Domain_one, paretoSet_ex4Domain, Set.singleton_subset_iff]
    exact Or.inr (right_mem_segment ℝ _ _)

/-- The free disposal hull `upperImage ex4Domain id` is not convex. -/
theorem not_convex_upperImage_ex4Domain : ¬ Convex ℝ (upperImage ex4Domain id) := by
  intro hconv
  have h1 : (![0, 3] : Fin 2 → ℝ) ∈ upperImage ex4Domain id := by
    refine mem_upperImage_of_mem ?_
    rw [ex4Domain_eq]; left; norm_num
  have h2 : (![3, 0] : Fin 2 → ℝ) ∈ upperImage ex4Domain id := by
    refine mem_upperImage_of_mem ?_
    rw [ex4Domain_eq]; right; norm_num
  have hmid := hconv h1 h2 (a := (1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, hx, hle⟩ := mem_upperImage_iff.mp hmid
  rw [ex4Domain_eq] at hx
  have hle0 : x 0 ≤ 3 / 2 := by
    have h0' := hle 0
    simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0'
    linarith
  have hle1 : x 1 ≤ 3 / 2 := by
    have h1' := hle 1
    simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1'
    linarith
  rcases hx with ⟨_, _, hx2, _⟩ | ⟨hx0, _, _, _⟩ <;> linarith

end Example4

end Papers.arxiv_1910_02867
