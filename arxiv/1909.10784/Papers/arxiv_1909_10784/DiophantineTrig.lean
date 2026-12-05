module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.Tactic

/-!
# Diophantine Non-Liouville Estimates and Trigonometric Denominator Bounds

Formalizes the Diophantine non-Liouville condition and inverse trigonometric growth estimates from
Section 3 of Sylvain Ribault, *"The non-rational limit of D-series minimal models"*
(`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.IsNonLiouville`: irrationality paired with the Diophantine lower bound
  `∃ m q₀ : ℕ, ∀ p q : ℤ, q₀ < q → 1 / (q : ℝ) ^ m < |α - p / q|` (Eq. (3.7)).
* `isNonLiouville_iff_irrational_and_not_liouville`: exact equivalence with Mathlib's
  `Irrational α ∧ ¬ Liouville α`.
* `volume_compl_isNonLiouville_eq_zero`, `ae_isNonLiouville`: the excluded set
  `{α | ¬ IsNonLiouville α}` has Lebesgue measure zero (Section 3, "Convergence of alternating
  sums").
* `cos_pi_mul_ne_zero_of_irrational`, `sin_pi_mul_ne_zero_of_irrational`: nonvanishing of
  `Real.cos (π * n * α)` and `Real.sin (π * n * α)` for irrational `α`.
* `inv_abs_cos_pi_mul_le`, `inv_abs_sin_pi_mul_le`: polynomial upper bounds
  `(|cos (π * n * α)|)⁻¹ ≤ C * (1 + |n|) ^ m` and `(|sin (π * n * α)|)⁻¹ ≤ C * (1 + |n|) ^ m`
  for non-Liouville `α`.
* `norm_complex_cos_le`, `norm_complex_cos_two_pi_mul_le`: exponential strip bounds for
  `Complex.cos`.

## Source correspondence

* Section 3 ("Convergence of alternating sums" and "Non-alternating sums"), Eqs. (3.7)–(3.8):
  non-Liouville hypothesis, measure-zero complement, and polynomial growth of
  `1 / cos (π n β^2)` and `1 / sin (π n β^2)`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open MeasureTheory Set

/-! ### 1. Non-Liouville Diophantine condition and Lebesgue measure -/

/-- Diophantine non-Liouville condition (Eq. (3.7)): `α` is irrational and admits
`m, q₀ : ℕ` with `|α - p / q| > 1 / q^m` for all `p : ℤ` and `q : ℤ` with `q > q₀`. -/
def IsNonLiouville (α : ℝ) : Prop :=
  Irrational α ∧ ∃ (m q₀ : ℕ), ∀ (p q : ℤ), (q₀ : ℤ) < q → 1 / (q : ℝ) ^ m < |α - (p : ℝ) / q|

/-- Definitional unfolding of `IsNonLiouville`. -/
theorem isNonLiouville_def (α : ℝ) :
    IsNonLiouville α =
      (Irrational α ∧
        ∃ (m q₀ : ℕ), ∀ (p q : ℤ), (q₀ : ℤ) < q → 1 / (q : ℝ) ^ m < |α - (p : ℝ) / q|) :=
  rfl

/-- Unfolding characterization of `IsNonLiouville`. -/
@[simp, grind =]
theorem isNonLiouville_iff {α : ℝ} :
    IsNonLiouville α ↔
      Irrational α ∧
        ∃ (m q₀ : ℕ), ∀ (p q : ℤ), (q₀ : ℤ) < q → 1 / (q : ℝ) ^ m < |α - (p : ℝ) / q| :=
  Iff.rfl

/-- Every `IsNonLiouville` real number is irrational. -/
theorem IsNonLiouville.irrational {α : ℝ} (h : IsNonLiouville α) : Irrational α := h.1

/-- Equivalence between `IsNonLiouville α` and Mathlib's `Irrational α ∧ ¬ Liouville α`. -/
theorem isNonLiouville_iff_irrational_and_not_liouville {α : ℝ} :
    IsNonLiouville α ↔ Irrational α ∧ ¬ Liouville α := by
  constructor
  · rintro ⟨hirr, m, q₀, hbd⟩
    refine ⟨hirr, fun hL ↦ ?_⟩
    rcases ((Filter.eventually_gt_atTop q₀).and_frequently (hL.frequently_exists_num m)).exists
      with ⟨q, hq, p, _, hlt'⟩
    have hbd' := hbd p q (by exact_mod_cast hq)
    exact lt_asymm hbd' (by simpa using hlt')
  · rintro ⟨hirr, hnotL⟩
    refine ⟨hirr, ?_⟩
    rw [Liouville] at hnotL
    push Not at hnotL
    rcases hnotL with ⟨m, hm⟩
    refine ⟨m + 1, 1, fun p q hq ↦ ?_⟩
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hne : α ≠ (p : ℝ) / (q : ℝ) := by
      have hrat := hirr.ne_rat ((p : ℚ) / (q : ℚ))
      simpa using hrat
    have hle := hm p q hq hne
    have hlt_pow : 1 / (q : ℝ) ^ (m + 1) < 1 / (q : ℝ) ^ m := by
      apply one_div_lt_one_div_of_lt (pow_pos (zero_lt_one.trans hq1) m)
      calc (q : ℝ) ^ m = (q : ℝ) ^ m * 1 := (mul_one _).symm
        _ < (q : ℝ) ^ m * (q : ℝ) := mul_lt_mul_of_pos_left hq1 (pow_pos (zero_lt_one.trans hq1) m)
        _ = (q : ℝ) ^ (m + 1) := (pow_succ _ _).symm
    exact hlt_pow.trans_le hle

/-- The set of real numbers failing `IsNonLiouville` has Lebesgue measure zero. -/
theorem volume_compl_isNonLiouville_eq_zero :
    volume {α : ℝ | ¬ IsNonLiouville α} = 0 := by
  have hsub : {α : ℝ | ¬ IsNonLiouville α} ⊆
      {α : ℝ | ¬ Irrational α} ∪ {α : ℝ | Liouville α} := by
    intro α hα
    change ¬ IsNonLiouville α at hα
    change ¬ Irrational α ∨ Liouville α
    rw [isNonLiouville_iff_irrational_and_not_liouville, not_and_or, not_not] at hα
    exact hα
  have hrat : volume {α : ℝ | ¬ Irrational α} = 0 := by
    have heq : {α : ℝ | ¬ Irrational α} = Set.range ((↑) : ℚ → ℝ) := by
      ext α; simp [Irrational]
    rw [heq]
    exact (Set.countable_range _).measure_zero volume
  exact measure_mono_null hsub (measure_union_null hrat volume_setOfPred_liouville)

/-- Lebesgue almost every real number satisfies `IsNonLiouville`. -/
theorem ae_isNonLiouville : ∀ᵐ α : ℝ, IsNonLiouville α := by
  simpa [ae_iff] using volume_compl_isNonLiouville_eq_zero

/-! ### 2. Nonvanishing and polynomial bounds on `cos(πnα)⁻¹` and `sin(πnα)⁻¹` -/

/-- For irrational `α`, `Real.cos (π * n * α) ≠ 0` for all `n : ℤ`. -/
theorem cos_pi_mul_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) (n : ℤ) :
    Real.cos (Real.pi * (n : ℝ) * α) ≠ 0 := by
  intro hcos
  rw [Real.cos_eq_zero_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_zero, zero_mul] at hk
    have hnz : (2 * (k : ℝ) + 1) ≠ 0 := by
      intro h0
      have h0z : 2 * k + 1 = 0 := by exact_mod_cast h0
      omega
    have hmul0 : (2 * (k : ℝ) + 1) * Real.pi = 0 := by linarith
    exact (mul_ne_zero hnz Real.pi_ne_zero) hmul0
  have hpi_cancel : (n : ℝ) * α = (2 * (k : ℝ) + 1) / 2 := by
    have : Real.pi * ((n : ℝ) * α) = Real.pi * ((2 * (k : ℝ) + 1) / 2) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero this
  have hrat : α = (((2 * k + 1 : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ) : ℚ) := by
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    push_cast
    field_simp [hnR]
    linarith
  exact hα.ne_rat _ hrat

/-- For irrational `α`, `Real.sin (π * n * α) ≠ 0` for all `n ≠ 0`. -/
theorem sin_pi_mul_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) {n : ℤ} (hn : n ≠ 0) :
    Real.sin (Real.pi * (n : ℝ) * α) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have hpi_cancel : (n : ℝ) * α = (k : ℝ) := by
    have : Real.pi * ((n : ℝ) * α) = Real.pi * (k : ℝ) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero this
  have hrat : α = ((k : ℚ) / (n : ℚ) : ℚ) := by
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    push_cast
    field_simp [hnR]
    linarith
  exact hα.ne_rat _ hrat

private lemma exists_int_sub_le_half (y : ℝ) : ∃ k : ℤ, |y - (k : ℝ)| ≤ 1 / 2 := by
  refine ⟨round y, ?_⟩
  simpa [abs_sub_comm] using abs_sub_round y

private lemma exists_halfInt_sub_le_half (y : ℝ) :
    ∃ k : ℤ, |y - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  rcases exists_int_sub_le_half (y - 1 / 2) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  convert hk using 2
  ring

private lemma two_mul_abs_le_abs_sin_pi_mul {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hpi_t : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hj := Real.mul_abs_le_abs_sin hpi_t
  rw [abs_mul, abs_of_pos Real.pi_pos] at hj
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
  linarith

/-- **Diophantine cosine denominator bound**: if `α` is non-Liouville, then `|cos (π * n * α)|⁻¹`
grows at most polynomially in `|n|`. -/
theorem inv_abs_cos_pi_mul_le {α : ℝ} (hα : IsNonLiouville α) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ n : ℤ, (|Real.cos (Real.pi * (n : ℝ) * α)|)⁻¹ ≤
      C * (1 + |(n : ℝ)|) ^ m := by
  rcases hα with ⟨hirr, m, q₀, hbd⟩
  let S : Finset ℤ := Finset.Icc (-((q₀ : ℤ) / 2)) ((q₀ : ℤ) / 2)
  have hS0 : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpos_val : ∀ n : ℤ, 0 < |Real.cos (Real.pi * (n : ℝ) * α)| :=
    fun n ↦ abs_pos.mpr (cos_pi_mul_ne_zero_of_irrational hirr n)
  let f : ℤ → ℝ := fun n ↦ (|Real.cos (Real.pi * (n : ℝ) * α)|)⁻¹
  let M₀ : ℝ := S.sup' ⟨0, hS0⟩ f
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le (inv_pos.mpr (hpos_val 0)) (Finset.le_sup' f hS0)
  let C : ℝ := max M₀ ((2 : ℝ) ^ m)
  have hC_pos : 0 < C := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  refine ⟨C, m, hC_pos, fun n ↦ ?_⟩
  by_cases hn_small : 2 * |n| ≤ (q₀ : ℤ)
  · have h2le : -(q₀ : ℤ) ≤ 2 * n ∧ 2 * n ≤ (q₀ : ℤ) := abs_le.mp (by
      rwa [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)])
    have hle : -((q₀ : ℤ) / 2) ≤ n ∧ n ≤ (q₀ : ℤ) / 2 := ⟨by omega, by omega⟩
    have hnS : n ∈ S := Finset.mem_Icc.mpr hle
    have hleM : (|Real.cos (Real.pi * (n : ℝ) * α)|)⁻¹ ≤ M₀ := Finset.le_sup' f hnS
    have h1pow : (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ m := one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)])
    calc (|Real.cos (Real.pi * (n : ℝ) * α)|)⁻¹ ≤ M₀ := hleM
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |(n : ℝ)|) ^ m := mul_le_mul_of_nonneg_left h1pow hC_pos.le
  · have hn_big : (q₀ : ℤ) < 2 * |n| := lt_of_not_ge hn_small
    have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hn_small
    have hna_one : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hna_posR : (0 : ℝ) < |(n : ℝ)| := lt_of_lt_of_le one_pos hna_one
    rcases exists_halfInt_sub_le_half (|(n : ℝ)| * α) with ⟨k, hk⟩
    set t : ℝ := |(n : ℝ)| * α - ((k : ℝ) + 1 / 2)
    have hcos_eq : |Real.cos (Real.pi * (n : ℝ) * α)| = |Real.sin (Real.pi * t)| := by
      have habs_cos : |Real.cos (Real.pi * (n : ℝ) * α)| =
          |Real.cos (Real.pi * |(n : ℝ)| * α)| := by
        rcases le_or_gt 0 n with hn | hn
        · rw [abs_of_nonneg (by exact_mod_cast hn : (0 : ℝ) ≤ n)]
        · rw [abs_of_neg (by exact_mod_cast hn : (n : ℝ) < 0)]; simp [mul_neg, neg_mul]
      rw [habs_cos]
      have harg : Real.pi * |(n : ℝ)| * α = (Real.pi * t + (k : ℝ) * Real.pi) + Real.pi / 2 := by
        dsimp only [t]; ring
      rw [harg, Real.cos_add_pi_div_two, abs_neg, Real.sin_add_int_mul_pi,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hsin_ge := two_mul_abs_le_abs_sin_pi_mul hk
    have hdioph := hbd (2 * k + 1) (2 * |n|) hn_big
    have ht_eq_diff : |t| = |(n : ℝ)| * |α - ((2 * k + 1 : ℤ) : ℝ) / ((2 * |n| : ℤ) : ℝ)| := by
      have hdiv : |(n : ℝ)| * (α - ((2 * k + 1 : ℤ) : ℝ) / ((2 * |n| : ℤ) : ℝ)) = t := by
        dsimp only [t]; push_cast; field_simp [hna_posR.ne']
      rw [← hdiv, abs_mul, abs_abs]
    have hcos_gt : 1 / ((2 : ℝ) ^ m * |(n : ℝ)| ^ m) < |Real.cos (Real.pi * (n : ℝ) * α)| := by
      rw [hcos_eq]
      refine lt_of_lt_of_le ?_ hsin_ge
      have hmul := mul_lt_mul_of_pos_left hdioph (by positivity : 0 < 2 * |(n : ℝ)|)
      have hmul_eq :
          2 * |(n : ℝ)| * |α - ((2 * k + 1 : ℤ) : ℝ) / ((2 * |n| : ℤ) : ℝ)| = 2 * |t| := by
        rw [ht_eq_diff]; ring
      have hden_eq : ((2 * |n| : ℤ) : ℝ) ^ m = (2 : ℝ) ^ m * |(n : ℝ)| ^ m := by
        push_cast; rw [mul_pow]
      have hnum_ge : 1 ≤ 2 * |(n : ℝ)| := by linarith
      have hpow_pos : 0 < (2 : ℝ) ^ m * |(n : ℝ)| ^ m := by positivity
      calc 1 / ((2 : ℝ) ^ m * |(n : ℝ)| ^ m)
          ≤ (2 * |(n : ℝ)|) / ((2 : ℝ) ^ m * |(n : ℝ)| ^ m) :=
            div_le_div_of_nonneg_right hnum_ge hpow_pos.le
        _ = 2 * |(n : ℝ)| * (1 / ((2 * |n| : ℤ) : ℝ) ^ m) := by rw [hden_eq]; ring
        _ < 2 * |t| := by rw [← hmul_eq]; exact hmul
    have hinv_lt : (|Real.cos (Real.pi * (n : ℝ) * α)|)⁻¹ < (2 : ℝ) ^ m * |(n : ℝ)| ^ m := by
      have h1 := inv_strictAnti₀ (by positivity : 0 < 1 / ((2 : ℝ) ^ m * |(n : ℝ)| ^ m)) hcos_gt
      simpa [one_div] using h1
    have hpow_le : |(n : ℝ)| ^ m ≤ (1 + |(n : ℝ)|) ^ m := by
      gcongr; linarith
    calc (|Real.cos (Real.pi * (n : ℝ) * α)|)⁻¹
        ≤ (2 : ℝ) ^ m * |(n : ℝ)| ^ m := hinv_lt.le
      _ ≤ C * |(n : ℝ)| ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C * (1 + |(n : ℝ)|) ^ m := mul_le_mul_of_nonneg_left hpow_le hC_pos.le

/-- **Diophantine sine denominator bound**: if `α` is non-Liouville, then `|sin (π * n * α)|⁻¹`
grows at most polynomially in `|n|` for `n ≠ 0`. -/
theorem inv_abs_sin_pi_mul_le {α : ℝ} (hα : IsNonLiouville α) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ n : ℤ, n ≠ 0 →
      (|Real.sin (Real.pi * (n : ℝ) * α)|)⁻¹ ≤ C * (1 + |(n : ℝ)|) ^ m := by
  rcases hα with ⟨hirr, m, q₀, hbd⟩
  let S : Finset ℤ := (Finset.Icc (-(q₀ : ℤ)) (q₀ : ℤ)).erase 0
  have hpos_val : ∀ n : ℤ, n ≠ 0 → 0 < |Real.sin (Real.pi * (n : ℝ) * α)| :=
    fun n hn ↦ abs_pos.mpr (sin_pi_mul_ne_zero_of_irrational hirr hn)
  let f : ℤ → ℝ := fun n ↦ (|Real.sin (Real.pi * (n : ℝ) * α)|)⁻¹
  let M₀ : ℝ := if hS : S.Nonempty then S.sup' hS f else 1
  have hM₀_pos : 0 < M₀ := by
    by_cases hS : S.Nonempty
    · simp only [M₀, hS, ↓reduceDIte]
      rcases hS with ⟨n₀, hn₀⟩
      have hn₀_ne : n₀ ≠ 0 := (Finset.mem_erase.mp hn₀).1
      exact lt_of_lt_of_le (inv_pos.mpr (hpos_val n₀ hn₀_ne)) (Finset.le_sup' f hn₀)
    · simp [M₀, hS]
  let C : ℝ := max M₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  refine ⟨C, m, hC_pos, fun n hn0 ↦ ?_⟩
  by_cases hn_small : |n| ≤ (q₀ : ℤ)
  · have hle : -(q₀ : ℤ) ≤ n ∧ n ≤ (q₀ : ℤ) := abs_le.mp hn_small
    have hnS : n ∈ S := Finset.mem_erase.mpr ⟨hn0, Finset.mem_Icc.mpr hle⟩
    have hS : S.Nonempty := ⟨n, hnS⟩
    have hleM : (|Real.sin (Real.pi * (n : ℝ) * α)|)⁻¹ ≤ M₀ := by
      simp only [M₀, hS, ↓reduceDIte]
      exact Finset.le_sup' f hnS
    have h1pow : (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ m := one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)])
    calc (|Real.sin (Real.pi * (n : ℝ) * α)|)⁻¹ ≤ M₀ := hleM
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |(n : ℝ)|) ^ m := mul_le_mul_of_nonneg_left h1pow hC_pos.le
  · have hn_big : (q₀ : ℤ) < |n| := lt_of_not_ge hn_small
    have hna_one : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hna_posR : (0 : ℝ) < |(n : ℝ)| := lt_of_lt_of_le one_pos hna_one
    rcases exists_int_sub_le_half (|(n : ℝ)| * α) with ⟨k, hk⟩
    set t : ℝ := |(n : ℝ)| * α - (k : ℝ)
    have hsin_eq : |Real.sin (Real.pi * (n : ℝ) * α)| = |Real.sin (Real.pi * t)| := by
      have habs_sin : |Real.sin (Real.pi * (n : ℝ) * α)| =
          |Real.sin (Real.pi * |(n : ℝ)| * α)| := by
        rcases le_or_gt 0 n with hn | hn
        · rw [abs_of_nonneg (by exact_mod_cast hn : (0 : ℝ) ≤ n)]
        · rw [abs_of_neg (by exact_mod_cast hn : (n : ℝ) < 0)]; simp [mul_neg, neg_mul]
      rw [habs_sin]
      have harg : Real.pi * |(n : ℝ)| * α = Real.pi * t + k * Real.pi := by
        dsimp only [t]; ring
      rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hsin_ge := two_mul_abs_le_abs_sin_pi_mul hk
    have hdioph := hbd k |n| hn_big
    have ht_eq_diff : |t| = |(n : ℝ)| * |α - (k : ℝ) / ((|n| : ℤ) : ℝ)| := by
      have hdiv : |(n : ℝ)| * (α - (k : ℝ) / ((|n| : ℤ) : ℝ)) = t := by
        dsimp only [t]; rw [Int.cast_abs]; field_simp [hna_posR.ne']
      rw [← hdiv, abs_mul, abs_abs]
    have hsin_gt : 1 / |(n : ℝ)| ^ m < |Real.sin (Real.pi * (n : ℝ) * α)| := by
      rw [hsin_eq]
      refine lt_of_lt_of_le ?_ hsin_ge
      have hmul := mul_lt_mul_of_pos_left hdioph (by positivity : 0 < 2 * |(n : ℝ)|)
      have hmul_eq : 2 * |(n : ℝ)| * |α - (k : ℝ) / ((|n| : ℤ) : ℝ)| = 2 * |t| := by
        rw [ht_eq_diff]; ring
      have hden_eq : ((|n| : ℤ) : ℝ) ^ m = |(n : ℝ)| ^ m := by rw [Int.cast_abs]
      have hnum_ge : 1 ≤ 2 * |(n : ℝ)| := by linarith
      have hpow_pos : 0 < |(n : ℝ)| ^ m := by positivity
      calc 1 / |(n : ℝ)| ^ m ≤ (2 * |(n : ℝ)|) / |(n : ℝ)| ^ m :=
            div_le_div_of_nonneg_right hnum_ge hpow_pos.le
        _ = 2 * |(n : ℝ)| * (1 / ((|n| : ℤ) : ℝ) ^ m) := by rw [hden_eq]; ring
        _ < 2 * |t| := by rw [← hmul_eq]; exact hmul
    have hinv_lt : (|Real.sin (Real.pi * (n : ℝ) * α)|)⁻¹ < |(n : ℝ)| ^ m := by
      have h1 := inv_strictAnti₀ (by positivity : 0 < 1 / |(n : ℝ)| ^ m) hsin_gt
      simpa [one_div] using h1
    have hpow_le : |(n : ℝ)| ^ m ≤ (1 + |(n : ℝ)|) ^ m := by
      gcongr; linarith
    calc (|Real.sin (Real.pi * (n : ℝ) * α)|)⁻¹ ≤ |(n : ℝ)| ^ m := hinv_lt.le
      _ = 1 * |(n : ℝ)| ^ m := (one_mul _).symm
      _ ≤ C * |(n : ℝ)| ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C * (1 + |(n : ℝ)|) ^ m := mul_le_mul_of_nonneg_left hpow_le hC_pos.le

/-! ### 3. Exponential bounds for complex cosine -/

/-- Complex cosine exponential bound `‖Complex.cos z‖ ≤ Real.exp |z.im|` for all `z : ℂ`. -/
theorem norm_complex_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, show (z * Complex.I).re = -z.im by simp]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, show (-z * Complex.I).re = z.im by simp]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

/-- Strip exponential bound for `Complex.cos (2 * π * n * β * P)`. -/
theorem norm_complex_cos_two_pi_mul_le (β : ℝ) (n : ℤ) (P : ℂ) :
    ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P)‖ ≤
      Real.exp (2 * Real.pi * |β * P.im| * |(n : ℝ)|) := by
  refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
  have him : (2 * (Real.pi : ℂ) * (n : ℂ) * (β : ℂ) * P).im =
      2 * Real.pi * (n : ℝ) * β * P.im := by
    simp [mul_assoc]
  rw [him, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
    mul_assoc (2 * Real.pi * |(n : ℝ)|) |β| |P.im|, ← abs_mul β P.im]
  have heq : 2 * Real.pi * |(n : ℝ)| * |β * P.im| =
      2 * Real.pi * |β * P.im| * |(n : ℝ)| := by ring
  exact heq.le

end Papers.arxiv_1909_10784
