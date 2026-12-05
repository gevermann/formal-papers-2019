module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Coin Theorems and the
   Fourier Expansion", arXiv:1906.03743, https://arxiv.org/abs/1906.03743, DOI:
   https://doi.org/10.4086/cjtcs.2020.004. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.FourierGrowth
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Larger Bias and Beyond Level 1: Tal's Coin Bound and Randomized Rounding

This module formalizes Tal's restriction-closed coin theorem (Lemma 3.1), the Figure 1 collapse of
low-bias and high-bias coin theorems for closed classes, and Hoeffding concentration of Fourier sums
under randomized Boolean rounding (Lemma 3.4) from Section 3 of Rohit Agrawal, *"Coin Theorems and
the Fourier Expansion"* (`arXiv:1906.03743`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1906_03743.roundedSign`: `±1`-valued Boolean function induced by a truth-table
  configuration `ω : (Fin m → Bool) → Bool` via `Cslib.BitString.signVal`.
* `Papers.arxiv_1906_03743.roundingMeasure`: product Bernoulli probability measure on truth-table
  configurations rounding `g : (Fin m → Bool) → [-1, 1]` to `{1, -1}` with expectation `g`.

## Main results

* `Papers.arxiv_1906_03743.hasDerivAt_biasedExpect_eq_chhlRestriction`,
  `Papers.arxiv_1906_03743.tal_coin_bound_of_restriction_closed`,
  `Papers.arxiv_1906_03743.tal_coin_bound_nonneg_of_restriction_closed`,
  `Papers.arxiv_1906_03743.tal_linear_coin_bound_of_restriction_closed`,
  `Papers.arxiv_1906_03743.tal_full_coin_bound_of_restriction_closed`: Tal's restriction-closed
  coin theorem (Lemma 3.1, repaired with `|ε|`) and linear coin bounds.
* `Papers.arxiv_1906_03743.tal_coin_bound_literal_neg_bias_counterexample`: negative-bias
  counterexample on `Fin 2 → Bool` to the un-absoluted literal logarithm formula in Lemma 3.1.
* `Papers.arxiv_1906_03743.large_bias_coin_of_small_bias_coin_of_closed`: Figure 1 collapse from
  `1 / n`-bias coin bounds to full-range linear coin bounds for closed classes.
* `Papers.arxiv_1906_03743.integral_roundingMeasure_eval_eq`,
  `Papers.arxiv_1906_03743.iIndepFun_roundingMeasure`,
  `Papers.arxiv_1906_03743.rounding_fourier_sum_concentration`: randomized Boolean rounding and
  Hoeffding–Fourier concentration (Lemma 3.4).

## References

* R. Agrawal, *Coin Theorems and the Fourier Expansion*, `arXiv:1906.03743`, Chicago Journal of
  Theoretical Computer Science 2020, Art. 4 (doi:10.4086/cjtcs.2020.004).
-/

public section

namespace Papers.arxiv_1906_03743

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Tal's Restriction-Closed Coin Theorem -/

section TalCoinBound

variable {n : ℕ}

private lemma sum_singleton_eq_filter_card_one (g : Finset (Fin n) → ℝ) :
    (∑ i : Fin n, g {i}) = ∑ S : Finset (Fin n) with #S = 1, g S := by
  refine sum_nbij (fun i ↦ ({i} : Finset (Fin n))) (fun i _ ↦ by simp)
    (fun _ _ _ _ hij ↦ singleton_injective hij) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp hS).2
  exact ⟨i, mem_univ i, hi.symm⟩

private lemma hasDerivAt_biasedExpect_zero_aux (f : (Fin n → Bool) → ℝ) :
    HasDerivAt (fun δ ↦ biasedExpect δ f) (∑ i : Fin n, fourierCoeff f {i}) 0 := by
  have hfun : (fun δ ↦ biasedExpect δ f) =
      fun δ ↦ ∑ S : Finset (Fin n), fourierCoeff f S * δ ^ #S :=
    funext fun δ ↦ biasedExpect_eq_sum_fourierCoeff δ f
  rw [hfun, sum_singleton_eq_filter_card_one, sum_filter]
  refine HasDerivAt.fun_sum fun S _ ↦ ?_
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · simp only [h0, pow_zero, mul_one, zero_ne_one, ↓reduceIte]
    exact hasDerivAt_const 0 (fourierCoeff f S)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
    · simp only [← h1, pow_one, ↓reduceIte]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (fourierCoeff f S)
    · have hne1 : #S ≠ 1 := by omega
      have hne0 : #S - 1 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte]
      simpa [zero_pow hne0] using (hasDerivAt_pow #S (0 : ℝ)).const_mul (fourierCoeff f S)

/-- Derivative of `x ↦ biasedExpect x f` at any interior bias `|ε₀| < 1` via the CHHL/Tal
restriction distribution. -/
theorem hasDerivAt_biasedExpect_eq_chhlRestriction {ε₀ : ℝ} (hε₀ : |ε₀| < 1)
    (f : (Fin n → Bool) → ℝ) :
    HasDerivAt (fun x ↦ biasedExpect x f)
      ((1 - |ε₀|)⁻¹ * ∑ ρ : PartialAssignment (Fin n),
        chhlRestrictionWeight ε₀ ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}) ε₀ := by
  let d : ℝ := (1 - |ε₀|)⁻¹ * ∑ ρ : PartialAssignment (Fin n),
    chhlRestrictionWeight ε₀ ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}
  let φ : ℝ → ℝ := fun u ↦ biasedExpect (ε₀ + u) f
  have hφ : HasDerivAt φ d 0 := by
    have hφ_eq : φ = fun u ↦ ∑ ρ : PartialAssignment (Fin n),
        chhlRestrictionWeight ε₀ ρ * biasedExpect (u / (1 - |ε₀|)) (f ∘ ρ.fill) :=
      funext fun u ↦ biasedExpect_add_eq_sum_chhlRestriction hε₀ u f
    rw [hφ_eq]
    have hsum : HasDerivAt
        (fun u ↦ ∑ ρ : PartialAssignment (Fin n),
          chhlRestrictionWeight ε₀ ρ * biasedExpect (u / (1 - |ε₀|)) (f ∘ ρ.fill))
        (∑ ρ : PartialAssignment (Fin n), chhlRestrictionWeight ε₀ ρ *
          ((∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}) * (1 - |ε₀|)⁻¹)) 0 := by
      refine HasDerivAt.fun_sum fun ρ _ ↦ ?_
      have hlin : HasDerivAt (fun u : ℝ ↦ u / (1 - |ε₀|)) (1 - |ε₀|)⁻¹ 0 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (1 - |ε₀|)⁻¹
      have h0 : (0 : ℝ) / (1 - |ε₀|) = 0 := zero_div _
      have hcomp := (h0 ▸ hasDerivAt_biasedExpect_zero_aux (f ∘ ρ.fill)).comp (0 : ℝ) hlin
      exact hcomp.const_mul (chhlRestrictionWeight ε₀ ρ)
    convert hsum using 1
    simp only [d, mul_sum]
    refine sum_congr rfl fun ρ _ ↦ ?_
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hshift : HasDerivAt (fun x : ℝ ↦ x - ε₀) 1 ε₀ := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id ε₀).add_const (-ε₀)
  have h0 : ε₀ - ε₀ = 0 := sub_self ε₀
  have hφ0 : HasDerivAt φ d (ε₀ - ε₀) := h0 ▸ hφ
  have hcomp : HasDerivAt (φ ∘ fun x : ℝ ↦ x - ε₀) (d * 1) ε₀ :=
    HasDerivAt.comp (𝕜 := ℝ) ε₀ hφ0 hshift
  have hfeq : (φ ∘ fun x : ℝ ↦ x - ε₀) = fun x ↦ biasedExpect x f := funext fun x ↦ by simp [φ]
  rwa [hfeq, mul_one] at hcomp

private lemma abs_chhl_deriv_le {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    {t : ℝ} (ht : ∀ g ∈ ℱ, |∑ i : Fin n, fourierCoeff g {i}| ≤ t)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) {x : ℝ} (hx : |x| < 1) :
    |(1 - |x|)⁻¹ * ∑ ρ : PartialAssignment (Fin n),
        chhlRestrictionWeight x ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}| ≤
      t / (1 - |x|) := by
  have hpos : 0 < 1 - |x| := sub_pos.mpr hx
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hsum : |∑ ρ : PartialAssignment (Fin n),
      chhlRestrictionWeight x ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}| ≤ t := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ρ : PartialAssignment (Fin n),
          |chhlRestrictionWeight x ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}|
        ≤ ∑ ρ : PartialAssignment (Fin n), chhlRestrictionWeight x ρ * t :=
          sum_le_sum fun ρ _ ↦ by
            have hw := chhlRestrictionWeight_nonneg hx.le ρ
            rw [abs_mul, abs_of_nonneg hw]
            exact mul_le_mul_of_nonneg_left (ht _ (hrest f hf ρ)) hw
      _ = t := by rw [← sum_mul, sum_chhlRestrictionWeight_eq_one, one_mul]
  calc (1 - |x|)⁻¹ * |∑ ρ : PartialAssignment (Fin n),
        chhlRestrictionWeight x ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}|
      ≤ (1 - |x|)⁻¹ * t := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = t / (1 - |x|) := by ring

private lemma hasDerivAt_log_one_div_one_sub_mul (t : ℝ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x ↦ Real.log (1 / (1 - x)) * t) (t / (1 - u)) u := by
  have hne : 1 - u ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id u).neg.const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u := by
    simpa [Function.comp_def, div_eq_mul_inv] using (Real.hasDerivAt_log hne).comp u hsub
  have hfun : (fun x : ℝ ↦ Real.log (1 / (1 - x)) * t) = fun x ↦ -Real.log (1 - x) * t :=
    funext fun _ ↦ by rw [one_div, Real.log_inv]
  rw [hfun]
  convert hlog.neg.mul_const t using 1
  ring

private lemma tal_bound_aux {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    {t : ℝ} (ht : ∀ g ∈ ℱ, |∑ i : Fin n, fourierCoeff g {i}| ≤ t)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) {s b : ℝ} (hs : |s| = 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    |biasedExpect (s * b) f - 𝔼 x, f x| ≤ Real.log (1 / (1 - b)) * t := by
  let G : ℝ → ℝ := fun u ↦ biasedExpect (s * u) f - 𝔼 x, f x
  let G' : ℝ → ℝ := fun u ↦
    ((1 - |s * u|)⁻¹ * ∑ ρ : PartialAssignment (Fin n),
      chhlRestrictionWeight (s * u) ρ * ∑ i : Fin n, fourierCoeff (f ∘ ρ.fill) {i}) * s
  let B : ℝ → ℝ := fun u ↦ Real.log (1 / (1 - u)) * t
  have hG_deriv : ∀ u ∈ Set.Icc (0 : ℝ) b, HasDerivAt G (G' u) u := fun u hu ↦ by
    have hsu : |s * u| < 1 := by
      rw [abs_mul, hs, one_mul, abs_of_nonneg hu.1]
      exact hu.2.trans_lt hb1
    have hlin : HasDerivAt (fun x : ℝ ↦ s * x) s u := by simpa using (hasDerivAt_id u).const_mul s
    exact ((hasDerivAt_biasedExpect_eq_chhlRestriction hsu f).comp u hlin).sub_const (𝔼 x, f x)
  have hB_deriv : ∀ u ∈ Set.Icc (0 : ℝ) b, HasDerivAt B (t / (1 - u)) u :=
    fun u hu ↦ hasDerivAt_log_one_div_one_sub_mul t (hu.2.trans_lt hb1)
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := G) (f' := G') (B := B) (B' := fun u ↦ t / (1 - u)) (a := 0) (b := b)
    (fun u hu ↦ (hG_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hG_deriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt)
    (by simp [G, B])
    (fun u hu ↦ (hB_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hB_deriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt)
    (fun u hu ↦ by
      have hsu : |s * u| = u := by rw [abs_mul, hs, one_mul, abs_of_nonneg hu.1]
      have hlt : |s * u| < 1 := hsu.symm ▸ hu.2.trans hb1
      have hbd := abs_chhl_deriv_le hrest ht hf hlt
      dsimp only [G']
      rw [Real.norm_eq_abs, abs_mul, hs, mul_one, hsu]
      rwa [hsu] at hbd)
    ⟨hb0, le_rfl⟩
  simpa [G, B, Real.norm_eq_abs] using hle

/-- **Tal's restriction-closed coin theorem** (Lemma 3.1, repaired with `|ε|`): if `ℱ` is closed
under partial-assignment restrictions `g ∘ ρ.fill` and satisfies `|∑ i, fourierCoeff g {i}| ≤ t` for
every `g ∈ ℱ`, then every `f ∈ ℱ` and `|ε| < 1` satisfy
`|biasedExpect ε f - 𝔼 x, f x| ≤ Real.log (1 / (1 - |ε|)) * t`. -/
theorem tal_coin_bound_of_restriction_closed {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    {t : ℝ} (ht : ∀ g ∈ ℱ, |∑ i : Fin n, fourierCoeff g {i}| ≤ t)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) {ε : ℝ} (hε : |ε| < 1) :
    |biasedExpect ε f - 𝔼 x, f x| ≤ Real.log (1 / (1 - |ε|)) * t := by
  by_cases h0 : 0 ≤ ε
  · have h := tal_bound_aux hrest ht hf (s := 1) (b := ε) (by norm_num) h0
      (by rwa [abs_of_nonneg h0] at hε)
    simpa [abs_of_nonneg h0] using h
  · have hneg : 0 ≤ -ε := by linarith
    have habs : |ε| = -ε := abs_of_neg (lt_of_not_ge h0)
    have h := tal_bound_aux hrest ht hf (s := -1) (b := -ε) (by norm_num) hneg (habs ▸ hε)
    simpa [habs] using h

/-- Nonnegative-bias specialization of `tal_coin_bound_of_restriction_closed` (`0 ≤ ε < 1`). -/
theorem tal_coin_bound_nonneg_of_restriction_closed {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    {t : ℝ} (ht : ∀ g ∈ ℱ, |∑ i : Fin n, fourierCoeff g {i}| ≤ t)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    |biasedExpect ε f - 𝔼 x, f x| ≤ Real.log (1 / (1 - ε)) * t := by
  have h := tal_coin_bound_of_restriction_closed hrest ht hf (ε := ε) (by rwa [abs_of_nonneg hε0])
  rwa [abs_of_nonneg hε0] at h

/-- Counterexample on `Fin 2 → Bool` refuting the literal un-absoluted formula
`Real.log (1 / (1 - ε)) * t` in Lemma 3.1 (`\label{lem:restrictfl1givescoin}`, `main.tex:593`) at
negative bias `ε = -1 / 2`: the Boolean class `ℱ = {±chi ℝ {0}, ±1}` is closed under coordinate
restrictions, input XOR translations, and output negation and satisfies `levelL1Norm 1 g ≤ 1` for
all `g ∈ ℱ`, yet the sign-monotone dictator `f x = signVal (x 0)` has
`|biasedExpect (-1 / 2) f - 𝔼 x, f x| = 1 / 2 > 0 > Real.log (1 / (1 - (-1 / 2))) * 1`. -/
theorem tal_coin_bound_literal_neg_bias_counterexample :
    ∃ (ℱ : Set ((Fin 2 → Bool) → ℝ)) (f : (Fin 2 → Bool) → ℝ),
      (∀ g ∈ ℱ, ∀ x : Fin 2 → Bool, g x = 1 ∨ g x = -1) ∧
      (∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin 2), g ∘ ρ.fill ∈ ℱ) ∧
      (∀ g ∈ ℱ, ∀ σ : Fin 2 → Bool, (fun x ↦ g (x + σ)) ∈ ℱ) ∧
      (∀ g ∈ ℱ, -g ∈ ℱ) ∧
      (∀ g ∈ ℱ, levelL1Norm 1 g ≤ 1) ∧
      (∀ g ∈ ℱ, |∑ i : Fin 2, fourierCoeff g {i}| ≤ 1) ∧
      f ∈ ℱ ∧ IsSignMonotone f ∧ |(-1 / 2 : ℝ)| < 1 ∧
      ¬ (|biasedExpect (-1 / 2) f - 𝔼 x, f x| ≤
          Real.log (1 / (1 - (-1 / 2 : ℝ))) * 1) := by
  let d : (Fin 2 → Bool) → ℝ := fun x ↦ signVal (x 0)
  let c₁ : (Fin 2 → Bool) → ℝ := fun _ ↦ 1
  let ℱ : Set ((Fin 2 → Bool) → ℝ) := {d, -d, c₁, -c₁}
  have hd_chi : d = chi ℝ ({0} : Finset (Fin 2)) := funext fun x ↦ (chi_singleton 0 x).symm
  have hc_chi : c₁ = chi ℝ (∅ : Finset (Fin 2)) := funext fun x ↦ (chi_empty x).symm
  have hd_l1 : levelL1Norm 1 d = 1 := by rw [hd_chi, levelL1Norm_chi]; simp
  have hc_l1 : levelL1Norm 1 c₁ = 0 := by rw [hc_chi, levelL1Norm_chi]; simp
  have hℱ_l1 : ∀ g ∈ ℱ, levelL1Norm 1 g ≤ 1 := by
    rintro g (rfl | rfl | rfl | rfl) <;> simp [hd_l1, hc_l1]
  refine ⟨ℱ, d, ?_, ?_, ?_, ?_, hℱ_l1, ?_, Set.mem_insert _ _, isSignMonotone_signVal_coord 0,
    by norm_num, ?_⟩
  · rintro g (rfl | rfl | rfl | rfl) x
    · dsimp [d]; cases x 0 <;> norm_num [signVal]
    · change -signVal (x 0) = 1 ∨ -signVal (x 0) = -1; cases x 0 <;> norm_num [signVal]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro g (rfl | rfl | rfl | rfl) ρ
    · cases hρ : ρ 0 with
      | none =>
        have heq : d ∘ ρ.fill = d := funext fun x ↦ by simp [d, PartialAssignment.fill, hρ]
        rw [heq]; exact Set.mem_insert _ _
      | some b =>
        cases b
        · have heq : d ∘ ρ.fill = c₁ := funext fun x ↦ by simp [d, c₁, PartialAssignment.fill, hρ]
          rw [heq]; simp [ℱ]
        · have heq : d ∘ ρ.fill = -c₁ := funext fun x ↦ by simp [d, c₁, PartialAssignment.fill, hρ]
          rw [heq]; simp [ℱ]
    · cases hρ : ρ 0 with
      | none =>
        have heq : (-d) ∘ ρ.fill = -d := funext fun x ↦ by simp [d, PartialAssignment.fill, hρ]
        rw [heq]; simp [ℱ]
      | some b =>
        cases b
        · have heq : (-d) ∘ ρ.fill = -c₁ := funext fun x ↦ by
            simp [d, c₁, PartialAssignment.fill, hρ]
          rw [heq]; simp [ℱ]
        · have heq : (-d) ∘ ρ.fill = c₁ := funext fun x ↦ by
            simp [d, c₁, PartialAssignment.fill, hρ]
          rw [heq]; simp [ℱ]
    · have heq : c₁ ∘ ρ.fill = c₁ := rfl
      rw [heq]; simp [ℱ]
    · have heq : (-c₁) ∘ ρ.fill = -c₁ := rfl
      rw [heq]; simp [ℱ]
  · rintro g (rfl | rfl | rfl | rfl) σ
    · cases hσ : σ 0
      · have heq : (fun x ↦ d (x + σ)) = d := funext fun x ↦ by
          dsimp [d]; simp [Bool.add_eq_xor, hσ]
        rw [heq]; simp [ℱ]
      · have heq : (fun x ↦ d (x + σ)) = -d := funext fun x ↦ by
          change signVal ((x + σ) 0) = -signVal (x 0)
          simp [Pi.add_apply, Bool.add_eq_xor, hσ, signVal_not]
        rw [heq]; simp [ℱ]
    · cases hσ : σ 0
      · have heq : (fun x ↦ (-d) (x + σ)) = -d := funext fun x ↦ by
          change -signVal ((x + σ) 0) = -signVal (x 0)
          simp [Pi.add_apply, Bool.add_eq_xor, hσ]
        rw [heq]; simp [ℱ]
      · have heq : (fun x ↦ (-d) (x + σ)) = d := funext fun x ↦ by
          change -signVal ((x + σ) 0) = signVal (x 0)
          simp [Pi.add_apply, Bool.add_eq_xor, hσ, signVal_not]
        rw [heq]; simp [ℱ]
    · have heq : (fun x ↦ c₁ (x + σ)) = c₁ := rfl
      rw [heq]; simp [ℱ]
    · have heq : (fun x ↦ (-c₁) (x + σ)) = -c₁ := rfl
      rw [heq]; simp [ℱ]
  · rintro g (rfl | rfl | rfl | rfl) <;> simp [ℱ]
  · intro g hg
    exact (abs_sum_le_sum_abs _ _).trans (levelOneNorm_eq_sum_singleton g ▸ hℱ_l1 g hg)
  · have hb : biasedExpect (-1 / 2 : ℝ) d = -1 / 2 := by
      rw [hd_chi, biasedExpect_chi]
      norm_num
    have hu : (𝔼 x, d x) = 0 := by
      rw [← biasedExpect_zero, hd_chi, biasedExpect_chi]
      norm_num
    have hlog : Real.log (1 / (1 - (-1 / 2 : ℝ))) < 0 := by
      rw [show (1 / (1 - (-1 / 2 : ℝ))) = 2 / 3 by norm_num]
      exact Real.log_neg (by norm_num) (by norm_num)
    rw [hb, hu]
    linarith [show |(-1 / 2 : ℝ) - 0| = 1 / 2 by norm_num]

private lemma log_one_div_one_sub_le_five_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 99 / 100) :
    Real.log (1 / (1 - u)) ≤ 5 * u := by
  have h1u : 0 < 1 - u := by linarith
  rw [Real.log_le_iff_le_exp (div_pos one_pos h1u), div_le_iff₀ h1u]
  let ψ : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (5 * x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ ((4 - 5 * x) * Real.exp (5 * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (5 * y)) (Real.exp (5 * x) * 5) x := by
      simpa using ((hasDerivAt_id x).const_mul (5 : ℝ)).exp
    convert h1.mul h2 using 1
    ring
  by_cases hsplit : u ≤ 4 / 5
  · have hmono : MonotoneOn ψ (Set.Icc 0 (4 / 5)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (4 / 5))
        (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hψ_deriv x).deriv]
          exact mul_nonneg (by linarith [hx.2]) (Real.exp_nonneg _)
    have h0 : ψ 0 ≤ ψ u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hsplit⟩ hu0
    simpa [ψ, mul_comm] using h0
  · push Not at hsplit
    have hanti : AntitoneOn ψ (Set.Icc (4 / 5) (99 / 100)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (4 / 5) (99 / 100))
        (fun x _ ↦ (hψ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hψ_deriv x).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (Real.exp_nonneg _)
    have hend : ψ (99 / 100) ≤ ψ u := hanti ⟨hsplit.le, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
    have hexp99 : (264 / 100 : ℝ) ≤ Real.exp (99 / 100) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100) 4
      norm_num [sum_range_succ, Nat.factorial] at hsum
      linarith
    have hexp5 : (100 : ℝ) ≤ Real.exp (5 * (99 / 100 : ℝ)) := by
      rw [show (5 : ℝ) * (99 / 100 : ℝ) = (5 : ℕ) * (99 / 100 : ℝ) by norm_num, Real.exp_nat_mul]
      calc (100 : ℝ) ≤ (264 / 100 : ℝ) ^ 5 := by norm_num
        _ ≤ Real.exp (99 / 100) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp99 5
    have h1 : (1 : ℝ) ≤ ψ (99 / 100) := by dsimp only [ψ]; nlinarith
    exact (h1.trans hend).trans_eq (mul_comm _ _)

/-- Linear coin bound consequence of Tal's theorem for `|ε| ≤ min (1 / t) (99 / 100)`. -/
theorem tal_linear_coin_bound_of_restriction_closed {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    {t : ℝ} (ht_pos : 0 < t) (ht : ∀ g ∈ ℱ, |∑ i : Fin n, fourierCoeff g {i}| ≤ t)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) {ε : ℝ} (hε : |ε| ≤ min (1 / t) (99 / 100)) :
    |biasedExpect ε f - 𝔼 x, f x| ≤ 5 * t * |ε| := by
  have hε99 : |ε| ≤ 99 / 100 := hε.trans (min_le_right _ _)
  have hε1 : |ε| < 1 := by linarith
  calc |biasedExpect ε f - 𝔼 x, f x|
      ≤ Real.log (1 / (1 - |ε|)) * t := tal_coin_bound_of_restriction_closed hrest ht hf hε1
    _ ≤ (5 * |ε|) * t :=
        mul_le_mul_of_nonneg_right (log_one_div_one_sub_le_five_mul (abs_nonneg ε) hε99) ht_pos.le
    _ = 5 * t * |ε| := by ring

/-- Full-range linear coin bound `5 * t * |ε|` across all `|ε| ≤ 1` for bounded restriction-closed
classes (`1 ≤ t`). -/
theorem tal_full_coin_bound_of_restriction_closed {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    {t : ℝ} (ht_one : 1 ≤ t) (ht : ∀ g ∈ ℱ, |∑ i : Fin n, fourierCoeff g {i}| ≤ t)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ ℱ) (hf_bdd : ∀ x : Fin n → Bool, |f x| ≤ 1)
    {ε : ℝ} (hε : |ε| ≤ 1) :
    |biasedExpect ε f - 𝔼 x, f x| ≤ 5 * t * |ε| := by
  by_cases h99 : |ε| ≤ 99 / 100
  · calc |biasedExpect ε f - 𝔼 x, f x|
        ≤ Real.log (1 / (1 - |ε|)) * t :=
          tal_coin_bound_of_restriction_closed hrest ht hf (by linarith)
      _ ≤ (5 * |ε|) * t :=
          mul_le_mul_of_nonneg_right (log_one_div_one_sub_le_five_mul (abs_nonneg ε) h99)
            (by linarith)
      _ = 5 * t * |ε| := by ring
  · push Not at h99
    have hb1 : |biasedExpect ε f| ≤ 1 := abs_biasedExpect_le hε hf_bdd
    have hb0 : |𝔼 x, f x| ≤ 1 := by
      rw [← biasedExpect_zero]
      exact abs_biasedExpect_le (by norm_num) hf_bdd
    have hdiff : |biasedExpect ε f - 𝔼 x, f x| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith

private lemma one_add_pow_le_quadratic (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hum : (m : ℝ) * u ≤ 1) :
    (1 + u) ^ m ≤ 1 + (m : ℝ) * u + ((m : ℝ) * u) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast at hum ⊢
    have hk : (k : ℝ) * u ≤ 1 := by nlinarith
    have hstep : (1 + u) ^ (k + 1) ≤ (1 + (k : ℝ) * u + ((k : ℝ) * u) ^ 2) * (1 + u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (ih hk) (by linarith)
    have hcu : ((k : ℝ) ^ 2) * u ^ 3 ≤ (k : ℝ) * u ^ 2 := by
      have hku2 : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
      calc ((k : ℝ) ^ 2) * u ^ 3 = ((k : ℝ) * u) * ((k : ℝ) * u ^ 2) := by ring
        _ ≤ 1 * ((k : ℝ) * u ^ 2) := mul_le_mul_of_nonneg_right hk hku2
        _ = (k : ℝ) * u ^ 2 := one_mul _
    nlinarith [sq_nonneg u]

private lemma abs_sum_singleton_le_of_inv_n_coin (hn : 1 ≤ n) {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x : Fin n → Bool, |g x| ≤ 1) {B : ℝ}
    (hcoin : |biasedExpect (1 / (n : ℝ)) g - 𝔼 x, g x| ≤ B * (1 / (n : ℝ))) :
    |∑ i : Fin n, fourierCoeff g {i}| ≤ B + 1 := by
  set ε : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε := div_pos one_pos hn_pos
  have hεn : (n : ℝ) * ε = 1 := mul_one_div_cancel hn_pos.ne'
  let s₂ : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) ↦ 2 ≤ #S
  have hsplit : biasedExpect ε g - (𝔼 x, g x) - ε * ∑ i : Fin n, fourierCoeff g {i} =
      ∑ S ∈ s₂, fourierCoeff g S * ε ^ #S := by
    rw [biasedExpect_sub_expect, sum_singleton_eq_filter_card_one, mul_sum]
    have hpart : univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅) =
        univ.filter (fun S : Finset (Fin n) ↦ #S = 1) ∪ s₂ := by
      ext S
      simp only [s₂, mem_filter, mem_univ, true_and, mem_union, ← nonempty_iff_ne_empty, ← card_pos]
      omega
    have hdisj : Disjoint (univ.filter (fun S : Finset (Fin n) ↦ #S = 1)) s₂ := by
      rw [disjoint_filter]
      intro _ _ h1 h2
      omega
    rw [hpart, sum_union hdisj]
    have h1 : (∑ S : Finset (Fin n) with #S = 1, fourierCoeff g S * ε ^ #S) =
        ∑ S : Finset (Fin n) with #S = 1, ε * fourierCoeff g S :=
      sum_congr rfl fun S hS ↦ by rw [(mem_filter.mp hS).2, pow_one, mul_comm]
    rw [h1]
    ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s₂ (fun S ↦ |fourierCoeff g S|) (fun S ↦ ε ^ #S)
  have hl2 : ∑ S ∈ s₂, |fourierCoeff g S| ^ 2 ≤ 1 := by
    simp_rw [sq_abs]
    have hsub : s₂ ⊆ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅) := by
      intro S hS
      rw [mem_filter]
      refine ⟨mem_univ S, nonempty_iff_ne_empty.mp (card_pos.mp ?_)⟩
      have h2 := (mem_filter.mp hS).2
      omega
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      ((expect_sub_expect_sq_eq_sum_fourierCoeff_sq g).symm.trans_le
        (expect_sub_expect_sq_le_one_of_abs_le_one hg))
  have hpow : ∑ S ∈ s₂, (ε ^ #S) ^ 2 ≤ ε ^ 2 := by
    have hbinom : ∑ S : Finset (Fin n), (ε ^ 2) ^ #S = (1 + ε ^ 2) ^ n := by
      have hprod : (∏ _i : Fin n, (1 + ε ^ 2)) =
        ∑ S ∈ (univ : Finset (Fin n)).powerset, (ε ^ 2) ^ #S := by
        rw [prod_one_add]
        exact sum_congr rfl fun _ _ ↦ by simp [prod_const]
      simpa [prod_const, powerset_univ] using hprod.symm
    have hcompl : (∑ S : Finset (Fin n), (ε ^ 2) ^ #S) =
        1 + (n : ℝ) * ε ^ 2 + ∑ S ∈ s₂, (ε ^ 2) ^ #S := by
      have huniv : (univ : Finset (Finset (Fin n))) =
          ({∅} ∪ univ.filter (fun S : Finset (Fin n) ↦ #S = 1)) ∪ s₂ := by
        ext S
        simp only [s₂, mem_univ, mem_union, mem_singleton, mem_filter, true_and, true_iff]
        rcases eq_or_ne S ∅ with rfl | hne
        · exact Or.inl (Or.inl rfl)
        · have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
          omega
      have hd1 : Disjoint ({∅} : Finset (Finset (Fin n)))
          (univ.filter fun S : Finset (Fin n) ↦ #S = 1) := by simp
      have hd2 : Disjoint (({∅} : Finset (Finset (Fin n))) ∪
          univ.filter (fun S : Finset (Fin n) ↦ #S = 1)) s₂ := by
        rw [disjoint_union_left]
        refine ⟨by simp [s₂], ?_⟩
        rw [disjoint_filter]
        intro _ _ h1 h2
        omega
      conv_lhs => rw [huniv]
      rw [sum_union hd2, sum_union hd1, sum_singleton, card_empty, pow_zero]
      have hc1 : (∑ S : Finset (Fin n) with #S = 1, (ε ^ 2) ^ #S) = (n : ℝ) * ε ^ 2 := by
        rw [← sum_singleton_eq_filter_card_one]
        simp [nsmul_eq_mul]
      rw [hc1]
    have hnu : (n : ℝ) * ε ^ 2 ≤ 1 := by
      calc (n : ℝ) * ε ^ 2 = ((n : ℝ) * ε) * ε := by ring
        _ = ε := by rw [hεn, one_mul]
        _ ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn
    have hquad := one_add_pow_le_quadratic n (sq_nonneg ε) hnu
    have hrew : ∑ S ∈ s₂, (ε ^ #S) ^ 2 = ∑ S ∈ s₂, (ε ^ 2) ^ #S :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    have hsq : ((n : ℝ) * ε ^ 2) ^ 2 = ε ^ 2 := by
      calc ((n : ℝ) * ε ^ 2) ^ 2 = ((n : ℝ) * ε) ^ 2 * ε ^ 2 := by ring
        _ = ε ^ 2 := by rw [hεn]; ring
    linarith
  have hrem : |biasedExpect ε g - (𝔼 x, g x) - ε * ∑ i : Fin n, fourierCoeff g {i}| ≤ ε := by
    rw [hsplit]
    calc |∑ S ∈ s₂, fourierCoeff g S * ε ^ #S|
        ≤ ∑ S ∈ s₂, |fourierCoeff g S| * ε ^ #S :=
          (abs_sum_le_sum_abs _ _).trans_eq <|
            sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le _)]
      _ ≤ Real.sqrt (∑ S ∈ s₂, |fourierCoeff g S| ^ 2) *
            Real.sqrt (∑ S ∈ s₂, (ε ^ #S) ^ 2) := hcs
      _ ≤ 1 * ε := mul_le_mul ((Real.sqrt_le_sqrt hl2).trans_eq Real.sqrt_one)
          ((Real.sqrt_le_sqrt hpow).trans_eq (Real.sqrt_sq hε_pos.le))
          (Real.sqrt_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have hmul : ε * |∑ i : Fin n, fourierCoeff g {i}| ≤ ε * (B + 1) := by
    have htri : |ε * ∑ i : Fin n, fourierCoeff g {i}| ≤
        |biasedExpect ε g - 𝔼 x, g x| +
          |biasedExpect ε g - (𝔼 x, g x) - ε * ∑ i : Fin n, fourierCoeff g {i}| := by
      have heq : ε * ∑ i : Fin n, fourierCoeff g {i} =
          (biasedExpect ε g - 𝔼 x, g x) -
            (biasedExpect ε g - (𝔼 x, g x) - ε * ∑ i : Fin n, fourierCoeff g {i}) := by ring
      conv_lhs => rw [heq]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos hε_pos] at htri
    linarith
  exact le_of_mul_le_mul_left hmul hε_pos

/-- **Figure 1 collapse**: if `1 ≤ n` and `ℱ` consists of `[-1, 1]`-bounded
functions closed under partial-assignment restrictions `g ∘ ρ.fill` and input XOR translations
`x ↦ g (x + σ)`, then a `1 / n`-bias coin bound `B / n` (`0 ≤ B`) implies `levelL1Norm 1 f ≤ B + 1`
and the full-range linear coin bound `5 * (B + 1) * |ε|` for all `|ε| ≤ 1`. -/
theorem large_bias_coin_of_small_bias_coin_of_closed (hn : 1 ≤ n) {ℱ : Set ((Fin n → Bool) → ℝ)}
    (hbdd : ∀ g ∈ ℱ, ∀ x : Fin n → Bool, |g x| ≤ 1)
    (hrest : ∀ g ∈ ℱ, ∀ ρ : PartialAssignment (Fin n), g ∘ ρ.fill ∈ ℱ)
    (hneg : ∀ g ∈ ℱ, ∀ σ : Fin n → Bool, (fun x ↦ g (x + σ)) ∈ ℱ)
    {B : ℝ} (hB : 0 ≤ B)
    (hcoin : ∀ g ∈ ℱ, |biasedExpect (1 / (n : ℝ)) g - 𝔼 x, g x| ≤ B * (1 / (n : ℝ))) :
    (∀ f ∈ ℱ, levelL1Norm 1 f ≤ B + 1) ∧
      (∀ f ∈ ℱ, ∀ ε : ℝ, |ε| ≤ 1 → |biasedExpect ε f - 𝔼 x, f x| ≤ 5 * (B + 1) * |ε|) := by
  have hl1 : ∀ f ∈ ℱ, levelL1Norm 1 f ≤ B + 1 := fun f hf ↦ by
    obtain ⟨σ, hσ⟩ := exists_add_fourierCoeff_singleton_eq_abs f
    have hsum : levelL1Norm 1 f = ∑ i : Fin n, fourierCoeff (fun x ↦ f (x + σ)) {i} := by
      rw [levelOneNorm_eq_sum_singleton]
      exact sum_congr rfl fun i _ ↦ (hσ i).symm
    have hmem : (fun x ↦ f (x + σ)) ∈ ℱ := hneg f hf σ
    have habs := abs_sum_singleton_le_of_inv_n_coin hn (hbdd _ hmem) (hcoin _ hmem)
    exact hsum ▸ (le_abs_self _).trans habs
  refine ⟨hl1, fun f hf ε hε ↦ ?_⟩
  exact tal_full_coin_bound_of_restriction_closed hrest (by linarith)
    (fun g hg ↦ (abs_sum_le_sum_abs _ _).trans (levelOneNorm_eq_sum_singleton g ▸ hl1 g hg))
    hf (hbdd f hf) hε

end TalCoinBound

/-! ### Randomized Boolean Rounding and Fourier Sum Concentration -/

section RandomizedRounding

variable {m : ℕ}

private lemma expect_eq_inv_two_pow_mul_sum' (f : (Fin m → Bool) → ℝ) :
    (𝔼 x, f x) = ((2 : ℝ) ^ m)⁻¹ * ∑ x, f x := by
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  rw [Finset.expect_eq_sum_div_card, card_univ, hcard, div_eq_inv_mul]

/-- The `±1`-valued Boolean function on `Fin m → Bool` induced by `ω : (Fin m → Bool) → Bool` via
`Cslib.BitString.signVal`. -/
@[expose]
def roundedSign (ω : (Fin m → Bool) → Bool) : (Fin m → Bool) → ℝ :=
  fun x ↦ signVal (ω x)

/-- Pointwise `{1, -1}` range of `roundedSign ω`. -/
theorem roundedSign_eq_one_or_neg_one (ω : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    roundedSign ω x = 1 ∨ roundedSign ω x = -1 := by
  rw [roundedSign]
  cases ω x <;> norm_num [signVal]

/-- Unit pointwise modulus of `roundedSign ω`. -/
theorem abs_roundedSign (ω : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    |roundedSign ω x| = 1 :=
  abs_signVal (ω x)

/-- Product Bernoulli probability measure on `(Fin m → Bool) → Bool` assigning `false` (`+1`) with
probability `(1 + g x) / 2` and `true` (`-1`) with probability `(1 - g x) / 2` independently at each
`x : Fin m → Bool`. -/
noncomputable def roundingMeasure (g : (Fin m → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    MeasureTheory.Measure ((Fin m → Bool) → Bool) :=
  MeasureTheory.Measure.pi fun x ↦
    ProbabilityTheory.bernoulliMeasure false true
      ⟨(1 + g x) / 2, ⟨by linarith [(abs_le.mp (hg x)).1], by linarith [(abs_le.mp (hg x)).2]⟩⟩

/-- `roundingMeasure g hg` is a probability measure. -/
instance instIsProbabilityMeasureRoundingMeasure (g : (Fin m → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (roundingMeasure g hg) := by
  unfold roundingMeasure
  infer_instance

/-- Under `roundingMeasure g hg`, the expected rounded sign at `x` equals `g x`. -/
theorem integral_roundingMeasure_eval_eq (g : (Fin m → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (x : Fin m → Bool) :
    ∫ ω, roundedSign ω x ∂(roundingMeasure g hg) = g x := by
  unfold roundingMeasure
  let ν : (Fin m → Bool) → MeasureTheory.Measure Bool := fun y ↦
    ProbabilityTheory.bernoulliMeasure false true
      ⟨(1 + g y) / 2, ⟨by linarith [(abs_le.mp (hg y)).1], by linarith [(abs_le.mp (hg y)).2]⟩⟩
  have heval := MeasureTheory.integral_comp_eval (μ := ν) (i := x)
    (measurable_of_finite signVal).aestronglyMeasurable
  rw [show (fun ω : (Fin m → Bool) → Bool ↦ roundedSign ω x) = fun ω ↦ signVal (ω x) from rfl,
    heval]
  simp only [ν, ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, signVal_false,
    signVal_true]
  ring

/-- Under `roundingMeasure g hg`, the coordinate evaluations `ω ↦ ω x` are mutually independent. -/
theorem iIndepFun_roundingMeasure_coord (g : (Fin m → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ProbabilityTheory.iIndepFun (fun (x : Fin m → Bool) (ω : (Fin m → Bool) → Bool) ↦ ω x)
      (roundingMeasure g hg) := by
  unfold roundingMeasure
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Under `roundingMeasure g hg`, the rounded signs `ω ↦ roundedSign ω x` are mutually independent.
-/
theorem iIndepFun_roundingMeasure (g : (Fin m → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ProbabilityTheory.iIndepFun (fun (x : Fin m → Bool) (ω : (Fin m → Bool) → Bool) ↦
      roundedSign ω x) (roundingMeasure g hg) :=
  (iIndepFun_roundingMeasure_coord g hg).comp (fun _ ↦ signVal) fun _ ↦ measurable_of_finite _

private lemma sum_sq_sum_chi (𝒯 : Finset (Finset (Fin m))) :
    (∑ x : Fin m → Bool, (∑ S ∈ 𝒯, chi ℝ S x) ^ 2) = (2 : ℝ) ^ m * (#𝒯 : ℝ) := by
  have hexp : (𝔼 x : Fin m → Bool, (∑ S ∈ 𝒯, chi ℝ S x) ^ 2) = (#𝒯 : ℝ) := by
    simp only [sq, sum_mul_sum, expect_sum_comm, expect_chi_mul_chi]
    have hdiag : ∀ S ∈ 𝒯, (∑ T ∈ 𝒯, if S = T then (1 : ℝ) else 0) = 1 := fun S hS ↦ by simp [hS]
    rw [sum_congr rfl hdiag, sum_const, nsmul_eq_mul, mul_one]
  rw [expect_eq_inv_two_pow_mul_sum'] at hexp
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hmul := congrArg ((2 : ℝ) ^ m * ·) hexp
  rwa [← mul_assoc, mul_inv_cancel₀ hpow, one_mul] at hmul

/-- **Hoeffding concentration of Fourier sums under randomized rounding** (Lemma 3.4): for `m ≥
1`, `g : (Fin m → Bool) → [-1, 1]`,
`𝒯 : Finset (Finset (Fin m))`, and `0 ≤ ε`, the `roundingMeasure g hg` tail probability of
`ε ≤ |∑ S ∈ 𝒯, fourierCoeff (roundedSign ω) S - ∑ S ∈ 𝒯, fourierCoeff g S|` is at most
`2 * exp(-2^(m - 1) * ε^2 / #𝒯)`.
-/
theorem rounding_fourier_sum_concentration (hm : 1 ≤ m) {g : (Fin m → Bool) → ℝ}
    (hg : ∀ x : Fin m → Bool, |g x| ≤ 1) (𝒯 : Finset (Finset (Fin m)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (roundingMeasure g hg).real
        {ω | ε ≤ |∑ S ∈ 𝒯, fourierCoeff (roundedSign ω) S - ∑ S ∈ 𝒯, fourierCoeff g S|} ≤
      2 * Real.exp (-(2 : ℝ) ^ (m - 1) * ε ^ 2 / (#𝒯 : ℝ)) := by
  let μ := roundingMeasure g hg
  let W : (Fin m → Bool) → ℝ := fun x ↦ ((2 : ℝ) ^ m)⁻¹ * ∑ S ∈ 𝒯, chi ℝ S x
  let Y : (Fin m → Bool) → ((Fin m → Bool) → Bool) → ℝ := fun x ω ↦ W x * (roundedSign ω x - g x)
  let c : (Fin m → Bool) → NNReal := fun x ↦ ⟨W x ^ 2, sq_nonneg (W x)⟩
  have hsum_eq : ∀ ω : (Fin m → Bool) → Bool,
      (∑ S ∈ 𝒯, fourierCoeff (roundedSign ω) S - ∑ S ∈ 𝒯, fourierCoeff g S) =
        ∑ x : Fin m → Bool, Y x ω := fun ω ↦ by
    rw [← sum_sub_distrib]
    simp_rw [fourierCoeff, expect_eq_inv_two_pow_mul_sum', ← mul_sub, ← mul_sum, ← sum_sub_distrib,
      ← sub_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sum]
    dsimp only [Y, W]
    ring
  have hsubG_Z : ∀ x : Fin m → Bool,
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ roundedSign ω x - g x) 1 μ := fun x ↦ by
    have hmeas : AEMeasurable (fun ω : (Fin m → Bool) → Bool ↦ roundedSign ω x - g x) μ :=
      (measurable_of_finite _).aemeasurable
    have hIcc : ∀ᵐ ω ∂μ, roundedSign ω x - g x ∈ Set.Icc (-1 - g x) (1 - g x) :=
      Filter.Eventually.of_forall fun ω ↦ by
        rcases roundedSign_eq_one_or_neg_one ω x with h | h <;> rw [h] <;>
          constructor <;> linarith [abs_le.mp (hg x)]
    have hint : ∫ ω, (roundedSign ω x - g x) ∂μ = 0 := by
      rw [MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
        (MeasureTheory.integrable_const _), integral_roundingMeasure_eval_eq]
      simp
    have hlen : ((‖(1 - g x) - (-1 - g x)‖₊ / 2 : NNReal) ^ 2) = 1 := by
      ext
      push_cast
      rw [show (1 - g x) - (-1 - g x) = 2 by ring, Real.norm_of_nonneg (by norm_num)]
      norm_num
    exact hlen ▸ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hIcc hint
  have hsubG_pos : ∀ x ∈ (univ : Finset (Fin m → Bool)),
      ProbabilityTheory.HasSubgaussianMGF (Y x) (c x) μ := fun x _ ↦ by
    have hm1 := (hsubG_Z x).const_mul (W x)
    have hmul : (⟨W x ^ 2, sq_nonneg (W x)⟩ : NNReal) * 1 = c x := by rw [mul_one]
    exact hmul ▸ hm1
  have hsubG_neg : ∀ x ∈ (univ : Finset (Fin m → Bool)),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ -Y x ω) (c x) μ :=
    fun x hx ↦ (hsubG_pos x hx).neg
  have hindep_pos : ProbabilityTheory.iIndepFun Y μ :=
    (iIndepFun_roundingMeasure_coord g hg).comp (fun x b ↦ W x * (signVal b - g x))
      fun _ ↦ measurable_of_finite _
  have hindep_neg : ProbabilityTheory.iIndepFun (fun x ω ↦ -Y x ω) μ :=
    (iIndepFun_roundingMeasure_coord g hg).comp (fun x b ↦ -(W x * (signVal b - g x)))
      fun _ ↦ measurable_of_finite _
  have htail_pos := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_pos hsubG_pos hε
  have htail_neg := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_neg hsubG_neg hε
  have hcsum : (2 * ((∑ x : Fin m → Bool, c x : NNReal) : ℝ)) =
      (#𝒯 : ℝ) / (2 : ℝ) ^ (m - 1) := by
    have hsum_c : ((∑ x : Fin m → Bool, c x : NNReal) : ℝ) =
        (((2 : ℝ) ^ m)⁻¹) ^ 2 * ∑ x : Fin m → Bool, (∑ S ∈ 𝒯, chi ℝ S x) ^ 2 := by
      push_cast
      have hterm : ∀ x : Fin m → Bool, ((c x : NNReal) : ℝ) =
          (((2 : ℝ) ^ m)⁻¹) ^ 2 * (∑ S ∈ 𝒯, chi ℝ S x) ^ 2 :=
        fun x ↦ mul_pow (((2 : ℝ) ^ m)⁻¹) (∑ S ∈ 𝒯, chi ℝ S x) 2
      simp_rw [hterm, ← mul_sum]
    rw [hsum_c, sum_sq_sum_chi]
    have hm_pow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ, mul_comm]
    rw [hm_pow]
    field_simp
  have hexp_eq : Real.exp (-ε ^ 2 / (2 * ((∑ x : Fin m → Bool, c x : NNReal) : ℝ))) =
      Real.exp (-(2 : ℝ) ^ (m - 1) * ε ^ 2 / (#𝒯 : ℝ)) := by
    congr 1
    rw [hcsum]
    by_cases hcard : (#𝒯 : ℝ) = 0
    · simp [hcard]
    · field_simp [hcard]
  have hsub_set :
      {ω | ε ≤ |∑ S ∈ 𝒯, fourierCoeff (roundedSign ω) S - ∑ S ∈ 𝒯, fourierCoeff g S|} ⊆
        {ω | ε ≤ ∑ x : Fin m → Bool, Y x ω} ∪ {ω | ε ≤ ∑ x : Fin m → Bool, -Y x ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hsum_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, sum_neg_distrib]
    exact le_abs.mp hω
  calc μ.real {ω | ε ≤ |∑ S ∈ 𝒯, fourierCoeff (roundedSign ω) S - ∑ S ∈ 𝒯, fourierCoeff g S|}
      ≤ μ.real ({ω | ε ≤ ∑ x : Fin m → Bool, Y x ω} ∪
          {ω | ε ≤ ∑ x : Fin m → Bool, -Y x ω}) := MeasureTheory.measureReal_mono hsub_set
    _ ≤ μ.real {ω | ε ≤ ∑ x : Fin m → Bool, Y x ω} +
          μ.real {ω | ε ≤ ∑ x : Fin m → Bool, -Y x ω} := MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * ((∑ x : Fin m → Bool, c x : NNReal) : ℝ))) +
          Real.exp (-ε ^ 2 / (2 * ((∑ x : Fin m → Bool, c x : NNReal) : ℝ))) :=
        add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-(2 : ℝ) ^ (m - 1) * ε ^ 2 / (#𝒯 : ℝ)) := by rw [hexp_eq]; ring

end RandomizedRounding

end Papers.arxiv_1906_03743
