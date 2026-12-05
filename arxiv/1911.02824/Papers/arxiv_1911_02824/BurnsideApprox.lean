module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.GammaBatir
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Burnside's Factorial Approximation, Profile Calculus, and Endpoint Bounds

This module formalizes the continuous Burnside profile, its shifted factorial-approximation family,
asymptotic equivalences, and endpoint inequalities from Section 1 and the first part of Section 2
of Necdet Batir, *An alternating proof of sharp inequalities related with Burnside's formula*
(`arXiv:1911.02824v1`).

Specifically, we establish:
1. **The Burnside profile and shifted family**: `Papers.arxiv_1911_02824.burnsideProfile`
   (`t ↦ √(2 * π) * (t / e) ^ t`), its derivative, strict monotonicity on `[1, ∞)`, strict
   antitonicity on `(0, 1)`, range characterizations on `(1, ∞)` and `[1, ∞)`, bundled order
   isomorphism `Papers.arxiv_1911_02824.burnsideProfileOrderIso` onto `(√(2 * π) * e⁻¹, ∞)`, and
   the shifted family `burnsideFun n x = √(2 * π) * ((x + n) / e) ^ (x + n)`.
2. **Logarithmic unit-step monotonicity and midpoint bound**: the symmetric logarithmic midpoint
   inequality `Papers.arxiv_1911_02824.mul_log_add_half_sub_mul_log_sub_half_lt` for `u > 1 / 2`
   (reflecting strict concavity of `log`) and strict monotonicity of
   `t ↦ log (burnsideProfile (t + 1)) - log (burnsideProfile t)` on `(0, ∞)` (reflecting strict
   convexity of `t ↦ t * log t - t`).
3. **Section 1 asymptotics**: Stirling's asymptotic formula
   `Papers.arxiv_1911_02824.factorial_isEquivalent_stirling_formula` and Burnside's asymptotic
   formula `Papers.arxiv_1911_02824.factorial_isEquivalent_burnside` via
   `Papers.arxiv_1911_02824.tendsto_burnsideFun_one_half_div_factorial`.
4. **Endpoint bounds**: `Papers.arxiv_1911_02824.burnsideFun_zero_lt_factorial` and
   `Papers.arxiv_1911_02824.pow_mul_exp_neg_mul_sqrt_two_pi_lt_factorial` (`f(0) < n!` for `1 ≤ n`),
   and the upper bound `Papers.arxiv_1911_02824.factorial_lt_burnsideFun_one_half` and combined
   bracketing `Papers.arxiv_1911_02824.burnsideFun_zero_lt_factorial_and_lt_one_half`
   (`f(0) < n! < f(1 / 2)`), reusing Batir's continuous Gamma upper bound `Real.Gamma_lt_batir`
   from `PaperLib.Analysis.SpecialFunctions.GammaBatir`.

## Main declarations

* `burnsideProfile`, `burnsideProfile_def`, `burnsideProfile_one`,
  `burnsideProfile_one_eq_mul_exp_neg`, `burnsideProfile_pos`, `log_burnsideProfile`,
  `hasDerivAt_burnsideProfile`, `deriv_burnsideProfile`, `continuousOn_burnsideProfile`,
  `strictMonoOn_burnsideProfile`, `strictAntiOn_burnsideProfile_Ioo`,
  `tendsto_burnsideProfile_atTop`, `image_burnsideProfile_Ioi_one`,
  `image_burnsideProfile_Ici_one`.
* `burnsideProfileOrderIso`, `coe_burnsideProfileOrderIso`,
  `burnsideProfile_burnsideProfileOrderIso_symm`, `one_lt_burnsideProfileOrderIso_symm`,
  `burnsideProfileOrderIso_symm_eq_iff`, `strictMono_burnsideProfileOrderIso_symm`.
* `burnsideFun`, `burnsideFun_def`, `burnsideFun_eq_burnsideProfile`, `burnsideFun_zero_right`,
  `burnsideFun_zero_eq_pow_mul_exp_neg`, `burnsideFun_add_nat`, `burnsideFun_one_add`,
  `burnsideFun_pos`, `log_burnsideFun`, `hasDerivAt_burnsideFun`, `deriv_burnsideFun`,
  `deriv_burnsideFun_pos`, `continuousOn_burnsideFun`, `strictMonoOn_burnsideFun`.
* `mul_log_add_half_sub_mul_log_sub_half_lt`, `strictMonoOn_log_burnsideProfile_step`.
* `factorial_isEquivalent_stirling_formula`, `tendsto_burnsideFun_one_half_div_factorial`,
  `factorial_isEquivalent_burnside`.
* `burnsideProfile_one_lt_one`, `burnsideFun_zero_lt_factorial`,
  `pow_mul_exp_neg_mul_sqrt_two_pi_lt_factorial`, `factorial_lt_burnsideFun_one_half`,
  `burnsideFun_zero_lt_factorial_and_lt_one_half`.

## Source correspondence

* `arXiv:1911.02824v1` (`main.tex`):
  * Section 1, Eq. (1.1) (lines 54–56): `factorial_isEquivalent_stirling_formula`.
  * Section 1 (Burnside's formula, lines 63–65): `tendsto_burnsideFun_one_half_div_factorial`,
    `factorial_isEquivalent_burnside`.
  * Section 2 (lines 83–87, 99, 103–106): `burnsideProfile`, `burnsideFun`,
    `hasDerivAt_burnsideFun`, `deriv_burnsideFun_pos`, `continuousOn_burnsideFun`,
    `strictMonoOn_burnsideFun`, `image_burnsideProfile_Ioi_one`, `burnsideProfileOrderIso`.
  * Section 2 (endpoint bounds, lines 88–98): `burnsideFun_zero_lt_factorial`,
    `pow_mul_exp_neg_mul_sqrt_two_pi_lt_factorial`, `Real.Gamma_lt_batir` (reused from
    `PaperLib.Analysis.SpecialFunctions.GammaBatir`), `factorial_lt_burnsideFun_one_half`,
    `burnsideFun_zero_lt_factorial_and_lt_one_half`.
-/

public section

open scoped Asymptotics Nat Real Topology
open Filter Real Set Stirling

namespace Papers.arxiv_1911_02824

/-! ### The continuous Burnside profile and its order isomorphism -/

/-- The continuous Burnside profile `t ↦ √(2 * π) * (t / exp 1) ^ t` on `ℝ`. -/
noncomputable def burnsideProfile (t : ℝ) : ℝ :=
  √(2 * π) * (t / exp 1) ^ t

/-- Definitional unfolding of `burnsideProfile`. -/
theorem burnsideProfile_def (t : ℝ) :
    burnsideProfile t = √(2 * π) * (t / exp 1) ^ t := by
  rfl

@[simp, grind =]
theorem burnsideProfile_one : burnsideProfile 1 = √(2 * π) / exp 1 := by
  rw [burnsideProfile_def, rpow_one, mul_one_div]

/-- Evaluation of `burnsideProfile` at `1` in multiplicative `exp (-1)` form. -/
theorem burnsideProfile_one_eq_mul_exp_neg :
    burnsideProfile 1 = √(2 * π) * exp (-1) := by
  rw [burnsideProfile_one, exp_neg, div_eq_mul_inv]

/-- Strict positivity of `burnsideProfile t` for `0 < t`. -/
theorem burnsideProfile_pos {t : ℝ} (ht : 0 < t) : 0 < burnsideProfile t := by
  rw [burnsideProfile_def]
  positivity

/-- Logarithm of `burnsideProfile t` for `0 < t`. -/
theorem log_burnsideProfile {t : ℝ} (ht : 0 < t) :
    log (burnsideProfile t) = log (2 * π) / 2 + t * log t - t := by
  have hdiv : 0 < t / exp 1 := div_pos ht (exp_pos 1)
  rw [burnsideProfile_def, log_mul (by positivity) (rpow_pos_of_pos hdiv t).ne',
    log_sqrt (by positivity), log_rpow hdiv, log_div ht.ne' (exp_pos 1).ne', log_exp]
  ring

/-- Derivative of `burnsideProfile` at `t > 0`:
`HasDerivAt burnsideProfile (burnsideProfile t * log t) t`. -/
theorem hasDerivAt_burnsideProfile {t : ℝ} (ht : 0 < t) :
    HasDerivAt burnsideProfile (burnsideProfile t * log t) t := by
  let g : ℝ → ℝ := fun y ↦ log (2 * π) / 2 + y * log y - y
  have hmul : HasDerivAt (fun y : ℝ ↦ y * log y) (log t + 1) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_log ht.ne')
    refine h.congr_deriv ?_
    simp only [id]
    field_simp [ht.ne']
  have hg : HasDerivAt g (log t) t := by
    have h := (hmul.const_add (log (2 * π) / 2)).sub (hasDerivAt_id t)
    exact h.congr_deriv (by simp)
  have hexp : HasDerivAt (fun y ↦ exp (g y)) (burnsideProfile t * log t) t := by
    have h := hg.exp
    have hgt : exp (g t) = burnsideProfile t := by
      dsimp only [g]
      rw [← log_burnsideProfile ht, exp_log (burnsideProfile_pos ht)]
    rwa [hgt] at h
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with y (hy : 0 < y)
  dsimp only [g]
  rw [← log_burnsideProfile hy, exp_log (burnsideProfile_pos hy)]

/-- Pointwise derivative formula `deriv burnsideProfile t = burnsideProfile t * log t` for
`0 < t`. -/
theorem deriv_burnsideProfile {t : ℝ} (ht : 0 < t) :
    deriv burnsideProfile t = burnsideProfile t * log t :=
  (hasDerivAt_burnsideProfile ht).deriv

/-- Continuity of `burnsideProfile` on `(0, ∞)`. -/
theorem continuousOn_burnsideProfile : ContinuousOn burnsideProfile (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_burnsideProfile ht).continuousAt.continuousWithinAt

/-- Strict monotonicity of `burnsideProfile` on `[1, ∞)`. -/
theorem strictMonoOn_burnsideProfile : StrictMonoOn burnsideProfile (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_burnsideProfile.mono (Ici_subset_Ioi.mpr zero_lt_one)) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [deriv_burnsideProfile ht0]
  exact mul_pos (burnsideProfile_pos ht0) (log_pos ht)

/-- Strict antitonicity of `burnsideProfile` on `(0, 1)`. -/
theorem strictAntiOn_burnsideProfile_Ioo : StrictAntiOn burnsideProfile (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (continuousOn_burnsideProfile.mono Ioo_subset_Ioi_self) fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  rw [deriv_burnsideProfile ht.1]
  exact mul_neg_of_pos_of_neg (burnsideProfile_pos ht.1) (log_neg ht.1 ht.2)

/-- `burnsideProfile t` tends to `+∞` as `t → +∞`. -/
theorem tendsto_burnsideProfile_atTop : Tendsto burnsideProfile atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ √(2 * π) / exp 1 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (max 1 (exp 1))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have hte : exp 1 ≤ t := le_trans (le_max_right _ _) ht
  have hdiv : 1 ≤ t / exp 1 := (one_le_div (exp_pos 1)).mpr hte
  have hrpow : t / exp 1 ≤ (t / exp 1) ^ t := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hdiv ht1
  calc
    √(2 * π) / exp 1 * t = √(2 * π) * (t / exp 1) := by ring
    _ ≤ √(2 * π) * (t / exp 1) ^ t :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = burnsideProfile t := (burnsideProfile_def t).symm

/-- The image of `(1, ∞)` under `burnsideProfile` is `(√(2 * π) * exp (-1), ∞)`. -/
theorem image_burnsideProfile_Ioi_one :
    burnsideProfile '' Set.Ioi 1 = Set.Ioi (√(2 * π) * exp (-1)) := by
  rw [← burnsideProfile_one_eq_mul_exp_neg]
  exact (continuousOn_burnsideProfile.mono
    (Ici_subset_Ioi.mpr zero_lt_one)).image_Ioi_of_strictMonoOn
    strictMonoOn_burnsideProfile tendsto_burnsideProfile_atTop

/-- The image of `[1, ∞)` under `burnsideProfile` is `[√(2 * π) * exp (-1), ∞)`. -/
theorem image_burnsideProfile_Ici_one :
    burnsideProfile '' Set.Ici 1 = Set.Ici (√(2 * π) * exp (-1)) := by
  rw [← burnsideProfile_one_eq_mul_exp_neg]
  exact (continuousOn_burnsideProfile.mono
    (Ici_subset_Ioi.mpr zero_lt_one)).image_Ici_of_monotoneOn
    strictMonoOn_burnsideProfile.monotoneOn tendsto_burnsideProfile_atTop

/-- Bundled order isomorphism `Set.Ioi 1 ≃o Set.Ioi (√(2 * π) * exp (-1))` induced by
`burnsideProfile`, witnessing existence and strict monotonicity of the inverse on
`(√(2 * π) * exp (-1), ∞)`. -/
noncomputable def burnsideProfileOrderIso :
    Set.Ioi (1 : ℝ) ≃o Set.Ioi (√(2 * π) * exp (-1)) :=
  ((strictMonoOn_burnsideProfile.mono Set.Ioi_subset_Ici_self).orderIso
    burnsideProfile (Set.Ioi 1)).trans
    (Set.orderIsoOfEq _ _ image_burnsideProfile_Ioi_one)

@[simp, grind =]
theorem coe_burnsideProfileOrderIso (t : Set.Ioi (1 : ℝ)) :
    (burnsideProfileOrderIso t : ℝ) = burnsideProfile t := by
  rfl

@[simp, grind =]
theorem burnsideProfile_burnsideProfileOrderIso_symm
    (y : Set.Ioi (√(2 * π) * exp (-1))) :
    burnsideProfile (burnsideProfileOrderIso.symm y : ℝ) = y := by
  change (burnsideProfileOrderIso (burnsideProfileOrderIso.symm y) : ℝ) = y
  simp

/-- Every value produced by `burnsideProfileOrderIso.symm` is strictly greater than `1`. -/
theorem one_lt_burnsideProfileOrderIso_symm
    (y : Set.Ioi (√(2 * π) * exp (-1))) :
    1 < (burnsideProfileOrderIso.symm y : ℝ) :=
  (burnsideProfileOrderIso.symm y).2

/-- Characterization of the real value of `burnsideProfileOrderIso.symm y` on `(1, ∞)`. -/
theorem burnsideProfileOrderIso_symm_eq_iff
    (y : Set.Ioi (√(2 * π) * exp (-1))) {t : ℝ} :
    (burnsideProfileOrderIso.symm y : ℝ) = t ↔ 1 < t ∧ burnsideProfile t = y := by
  constructor
  · rintro rfl
    exact ⟨one_lt_burnsideProfileOrderIso_symm y, burnsideProfile_burnsideProfileOrderIso_symm y⟩
  · rintro ⟨ht, hbt⟩
    have hy : burnsideProfileOrderIso ⟨t, ht⟩ = y := Subtype.ext hbt
    exact congrArg Subtype.val (burnsideProfileOrderIso.symm_apply_eq.mpr hy.symm)

/-- The real-valued inverse `y ↦ (burnsideProfileOrderIso.symm y : ℝ)` is strictly increasing on
`Set.Ioi (√(2 * π) * exp (-1))`. -/
theorem strictMono_burnsideProfileOrderIso_symm :
    StrictMono (fun y : Set.Ioi (√(2 * π) * exp (-1)) ↦ (burnsideProfileOrderIso.symm y : ℝ)) :=
  fun _ _ hxy ↦ burnsideProfileOrderIso.symm.strictMono hxy

/-! ### Shifted Burnside approximation family `burnsideFun` -/

/-- The shifted Burnside function `f(x) = √(2 * π) * ((x + n) / exp 1) ^ (x + n)`. -/
noncomputable def burnsideFun (n : ℕ) (x : ℝ) : ℝ :=
  √(2 * π) * ((x + n) / exp 1) ^ (x + n)

/-- Definitional unfolding of `burnsideFun`. -/
theorem burnsideFun_def (n : ℕ) (x : ℝ) :
    burnsideFun n x = √(2 * π) * ((x + n) / exp 1) ^ (x + n) := by
  rfl

/-- `burnsideFun n x` equals `burnsideProfile (x + n)`. -/
theorem burnsideFun_eq_burnsideProfile (n : ℕ) (x : ℝ) :
    burnsideFun n x = burnsideProfile (x + n) := by
  rfl

@[simp, grind =]
theorem burnsideFun_zero_right (n : ℕ) :
    burnsideFun n 0 = √(2 * π) * ((n : ℝ) / exp 1) ^ n := by
  rw [burnsideFun_def, zero_add, rpow_natCast]

/-- Value of `burnsideFun n 0` written as `n ^ n * exp (-n) * √(2 * π)`. -/
theorem burnsideFun_zero_eq_pow_mul_exp_neg (n : ℕ) :
    burnsideFun n 0 = (n : ℝ) ^ n * exp (-(n : ℝ)) * √(2 * π) := by
  rw [burnsideFun_zero_right, div_pow, ← exp_nat_mul, mul_one, exp_neg, div_eq_mul_inv]
  ring

/-- Natural-number shift identity `burnsideFun n (x + k) = burnsideFun (n + k) x`. -/
theorem burnsideFun_add_nat (n k : ℕ) (x : ℝ) :
    burnsideFun n (x + k) = burnsideFun (n + k) x := by
  simp only [burnsideFun_eq_burnsideProfile, Nat.cast_add]
  ring_nf

/-- Unit shift identity `burnsideFun n (1 + x) = burnsideFun (n + 1) x`. -/
theorem burnsideFun_one_add (n : ℕ) (x : ℝ) :
    burnsideFun n (1 + x) = burnsideFun (n + 1) x := by
  simpa [add_comm] using burnsideFun_add_nat n 1 x

/-- Strict positivity of `burnsideFun n x` when `0 < x + n`. -/
theorem burnsideFun_pos {n : ℕ} {x : ℝ} (hxn : 0 < x + n) : 0 < burnsideFun n x := by
  rw [burnsideFun_eq_burnsideProfile]
  exact burnsideProfile_pos hxn

/-- Logarithm of `burnsideFun n x` when `0 < x + n`. -/
theorem log_burnsideFun {n : ℕ} {x : ℝ} (hxn : 0 < x + n) :
    log (burnsideFun n x) = log (2 * π) / 2 + (x + n) * log (x + n) - (x + n) := by
  rw [burnsideFun_eq_burnsideProfile, log_burnsideProfile hxn]

/-- Derivative of `burnsideFun n` at `x` when `0 < x + n`. -/
theorem hasDerivAt_burnsideFun {n : ℕ} {x : ℝ} (hxn : 0 < x + n) :
    HasDerivAt (burnsideFun n) (burnsideFun n x * log (x + n)) x := by
  rw [show burnsideFun n = fun y ↦ burnsideProfile (y + n) from
    funext (burnsideFun_eq_burnsideProfile n)]
  have h := (hasDerivAt_burnsideProfile hxn).comp x ((hasDerivAt_id x).add_const (n : ℝ))
  simpa only [Function.comp_def, id, mul_one] using h

/-- Pointwise derivative formula `deriv (burnsideFun n) x = burnsideFun n x * log (x + n)` when
`0 < x + n`. -/
theorem deriv_burnsideFun {n : ℕ} {x : ℝ} (hxn : 0 < x + n) :
    deriv (burnsideFun n) x = burnsideFun n x * log (x + n) :=
  (hasDerivAt_burnsideFun hxn).deriv

/-- For `1 ≤ n` and `0 < x`, `0 < deriv (burnsideFun n) x`. -/
theorem deriv_burnsideFun_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < deriv (burnsideFun n) x := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hxn1 : 1 < x + n := by linarith
  have hxn0 : 0 < x + n := by linarith
  rw [deriv_burnsideFun hxn0]
  exact mul_pos (burnsideFun_pos hxn0) (log_pos hxn1)

/-- For `1 ≤ n`, `burnsideFun n` is continuous on `[0, ∞)`. -/
theorem continuousOn_burnsideFun {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (burnsideFun n) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact (hasDerivAt_burnsideFun (by linarith : 0 < x + n)).continuousAt.continuousWithinAt

/-- For `1 ≤ n`, `burnsideFun n` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_burnsideFun {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (burnsideFun n) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_burnsideFun hn) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_burnsideFun_pos hn hx

/-! ### Logarithmic unit-step monotonicity and midpoint helpers -/

/-- Strict logarithmic midpoint inequality: for every real `u > 1 / 2`,
`(u + 1 / 2) * log (u + 1 / 2) - (u - 1 / 2) * log (u - 1 / 2) - 1 < log u`. -/
theorem mul_log_add_half_sub_mul_log_sub_half_lt {u : ℝ} (hu : 1 / 2 < u) :
    (u + 1 / 2) * log (u + 1 / 2) - (u - 1 / 2) * log (u - 1 / 2) - 1 < log u := by
  let h : ℝ → ℝ := fun s ↦
    (u + s) * log (u + s) - (u - s) * log (u - s) - 2 * s * (log u + 1)
  have hmullog {y : ℝ} (hy : 0 < y) :
      HasDerivAt (fun z : ℝ ↦ z * log z) (log y + 1) y := by
    refine ((hasDerivAt_id y).mul (hasDerivAt_log hy.ne')).congr_deriv ?_
    simp only [id]
    field_simp [hy.ne']
  have hd {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      HasDerivAt h (log (u ^ 2 - s ^ 2) - log (u ^ 2)) s := by
    have hus_pos : 0 < u + s := by linarith
    have hmus_pos : 0 < u - s := by linarith
    have hu_pos : 0 < u := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ (u + r) * log (u + r)) (log (u + s) + 1) s := by
      have hc := (hmullog hus_pos).comp s ((hasDerivAt_id s).const_add u)
      simpa [Function.comp_def] using hc
    have h2 : HasDerivAt (fun r : ℝ ↦ (u - r) * log (u - r)) (-(log (u - s) + 1)) s := by
      have hc := (hmullog hmus_pos).comp s ((hasDerivAt_id s).const_sub u)
      simpa [Function.comp_def] using hc
    have h3 : HasDerivAt (fun r : ℝ ↦ 2 * r * (log u + 1)) (2 * (log u + 1)) s := by
      have hc := ((hasDerivAt_id s).const_mul 2).mul_const (log u + 1)
      simpa [id] using hc
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hprod : log (u ^ 2 - s ^ 2) = log (u + s) + log (u - s) := by
      rw [show u ^ 2 - s ^ 2 = (u + s) * (u - s) by ring, log_mul hus_pos.ne' hmus_pos.ne']
    have hsq : log (u ^ 2) = 2 * log u := by
      rw [log_pow]; ring
    linarith
  have hanti : StrictAntiOn h (Set.Icc 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2))
      (fun s hs ↦ (hd hs.1 hs.2).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rcases hs with ⟨hs0, hs1⟩
    rw [(hd hs0.le hs1.le).deriv, sub_neg]
    have hpos : 0 < u ^ 2 - s ^ 2 := by nlinarith
    exact log_lt_log hpos (by nlinarith)
  have hlt : h (1 / 2) < h 0 :=
    hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h0 : h 0 = 0 := by simp [h]
  dsimp only [h] at hlt
  linarith

/-- Strict monotonicity of the logarithmic unit step
`t ↦ log (burnsideProfile (t + 1)) - log (burnsideProfile t)` on `(0, ∞)`. -/
theorem strictMonoOn_log_burnsideProfile_step :
    StrictMonoOn (fun t : ℝ ↦ log (burnsideProfile (t + 1)) - log (burnsideProfile t))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ log (burnsideProfile (t + 1)) - log (burnsideProfile t)
  have hdlog {y : ℝ} (hy : 0 < y) :
      HasDerivAt (fun z : ℝ ↦ log (burnsideProfile z)) (log y) y := by
    have h := (hasDerivAt_burnsideProfile hy).log (burnsideProfile_pos hy).ne'
    exact h.congr_deriv (mul_div_cancel_left₀ (log y) (burnsideProfile_pos hy).ne')
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt g (log (t + 1) - log t) t := by
    have h1 : HasDerivAt (fun z : ℝ ↦ log (burnsideProfile (z + 1))) (log (t + 1)) t := by
      have hc := (hdlog (by linarith : 0 < t + 1)).comp t ((hasDerivAt_id t).add_const 1)
      simpa [Function.comp_def] using hc
    exact h1.sub (hdlog ht)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hd ht).deriv, sub_pos]
  exact log_lt_log ht (by linarith)

/-! ### Section 1 asymptotics -/

/-- **Stirling's formula** in the form `n! ~ n ^ n * exp (-n) * √(2 * π * n)` as `n → ∞`. -/
theorem factorial_isEquivalent_stirling_formula :
    (fun n : ℕ ↦ (n ! : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ n * exp (-(n : ℝ)) * √(2 * π * n) := by
  refine factorial_isEquivalent_stirling.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [show 2 * (n : ℝ) * π = 2 * π * n by ring, div_pow, ← exp_nat_mul, mul_one, exp_neg,
    div_eq_mul_inv]
  ring

/-- The difference between `log (burnsideProfile (y + 1 / 2))` and the continuous Stirling main
term `(y + 1 / 2) * log (y + 1) - (y + 1) + log (2 * π) / 2` tends to `0` as `y → +∞`. -/
private lemma tendsto_log_burnsideProfile_add_half_sub_stirling :
    Tendsto
      (fun y : ℝ ↦
        log (burnsideProfile (y + 1 / 2)) -
          ((y + 1 / 2) * log (y + 1) - (y + 1) + log (2 * π) / 2))
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun y : ℝ ↦ y + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 / 2) tendsto_id
  have hlog : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) -
      (y + 1 / 2) * log (1 + (1 / 2) / (y + 1 / 2))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_mul_log_one_add_div_atTop (1 / 2)).comp hshift)
    simpa only [Function.comp_def, sub_self] using h
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have ht : 0 < y + 1 / 2 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  rw [log_burnsideProfile ht,
    show 1 + (1 / 2) / (y + 1 / 2) = (y + 1) / (y + 1 / 2) by field_simp [ht.ne']; ring,
    log_div hy1.ne' ht.ne']
  ring

/-- The ratio `burnsideFun n (1 / 2) / n!` converges to `1` as `n → ∞`. -/
theorem tendsto_burnsideFun_one_half_div_factorial :
    Filter.Tendsto (fun n : ℕ ↦ burnsideFun n (1 / 2) / (n ! : ℝ)) Filter.atTop (nhds 1) := by
  have hb : Tendsto
      (fun n : ℕ ↦
        log (burnsideProfile ((n : ℝ) + 1 / 2)) -
          (((n : ℝ) + 1 / 2) * log ((n : ℝ) + 1) - ((n : ℝ) + 1) + log (2 * π) / 2))
      atTop (𝓝 0) :=
    tendsto_log_burnsideProfile_add_half_sub_stirling.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n : ℕ ↦ log (burnsideFun n (1 / 2)) - log (n ! : ℝ))
      atTop (𝓝 0) := by
    have h := hb.sub tendsto_log_factorial_sub_stirling
    rw [sub_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [burnsideFun_eq_burnsideProfile, add_comm (1 / 2 : ℝ) (n : ℝ)]
    ring
  have hexp := (Real.continuous_exp.tendsto 0).comp hdiff
  rw [exp_zero] at hexp
  refine hexp.congr fun n ↦ ?_
  have hb_pos : 0 < burnsideFun n (1 / 2) := burnsideFun_pos (by positivity)
  have hf_pos : 0 < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Function.comp_apply, exp_sub, exp_log hb_pos, exp_log hf_pos]

/-- **Burnside's asymptotic formula**:
`n! ~ √(2 * π) * ((n + 1 / 2) / exp 1) ^ (n + 1 / 2)` as `n → ∞`. -/
theorem factorial_isEquivalent_burnside :
    (fun n : ℕ ↦ (n ! : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ √(2 * π) * (((n : ℝ) + 1 / 2) / exp 1) ^ ((n : ℝ) + 1 / 2) := by
  have heq : (fun n : ℕ ↦ burnsideFun n (1 / 2)) ~[Filter.atTop] fun n : ℕ ↦ (n ! : ℝ) :=
    Asymptotics.isEquivalent_of_tendsto_one tendsto_burnsideFun_one_half_div_factorial
  refine heq.symm.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [burnsideFun_def, add_comm]

/-! ### Endpoint bounds `f(0) < n! < f(1 / 2)` and Batir's Gamma inequality -/

/-- Strict Stirling sequence lower bound `√π < stirlingSeq n` for every `1 ≤ n`. -/
private lemma sqrt_pi_lt_stirlingSeq {n : ℕ} (hn : 1 ≤ n) : √π < stirlingSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hle : √π ≤ stirlingSeq (m + 2) := sqrt_pi_le_stirlingSeq (by omega)
  have hsum := log_stirlingSeq_sdiff_hasSum m
  have hle0 := hsum.summable.le_tsum 0 fun k _ ↦ by positivity
  rw [hsum.tsum_eq] at hle0
  have hpos_diff : 0 < log (stirlingSeq (m + 1)) - log (stirlingSeq (m + 2)) :=
    lt_of_lt_of_le (by positivity) hle0
  have hlt : stirlingSeq (m + 2) < stirlingSeq (m + 1) :=
    (log_lt_log_iff (stirlingSeq'_pos (m + 1)) (stirlingSeq'_pos m)).mp (sub_pos.mp hpos_diff)
  exact lt_of_le_of_lt hle hlt

/-- Lower endpoint inequality `burnsideFun n 0 < n!` for every `1 ≤ n`. -/
theorem burnsideFun_zero_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    burnsideFun n 0 < (n ! : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n := by positivity
  have hst : √(2 * π * n) * ((n : ℝ) / exp 1) ^ n < (n ! : ℝ) := by
    have h := sqrt_pi_lt_stirlingSeq hn
    rw [stirlingSeq, lt_div_iff₀ hden] at h
    have hmul : √π * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) =
        √(2 * π * n) * ((n : ℝ) / exp 1) ^ n := by
      rw [← mul_assoc, ← sqrt_mul pi_pos.le]
      ring_nf
    rwa [hmul] at h
  have hle : burnsideFun n 0 ≤ √(2 * π * n) * ((n : ℝ) / exp 1) ^ n := by
    rw [burnsideFun_zero_right]
    refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (by positivity)
    nlinarith [pi_pos]
  exact lt_of_le_of_lt hle hst

/-- Specialization at `n = 1` giving `burnsideProfile 1 < 1` (`√(2 * π) * exp (-1) < 1`). -/
theorem burnsideProfile_one_lt_one : burnsideProfile 1 < 1 := by
  have h := burnsideFun_zero_lt_factorial le_rfl
  simpa [burnsideFun_eq_burnsideProfile] using h

/-- Lower endpoint inequality in classical Stirling form: for every `1 ≤ n`,
`n ^ n * exp (-n) * √(2 * π) < n!`. -/
theorem pow_mul_exp_neg_mul_sqrt_two_pi_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n * exp (-(n : ℝ)) * √(2 * π) < (n ! : ℝ) := by
  rw [← burnsideFun_zero_eq_pow_mul_exp_neg]
  exact burnsideFun_zero_lt_factorial hn

/-- Upper endpoint inequality `n! < burnsideFun n (1 / 2)` for every natural number `n`. -/
theorem factorial_lt_burnsideFun_one_half (n : ℕ) :
    (n ! : ℝ) < burnsideFun n (1 / 2) := by
  have h := Real.Gamma_lt_batir (x := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rwa [Real.Gamma_nat_eq_factorial, ← burnsideProfile_def, add_comm (n : ℝ) (1 / 2),
    ← burnsideFun_eq_burnsideProfile] at h

/-- Combined two-sided endpoint inequality `burnsideFun n 0 < n! ∧ n! < burnsideFun n (1 / 2)`
for every `1 ≤ n`. -/
theorem burnsideFun_zero_lt_factorial_and_lt_one_half {n : ℕ} (hn : 1 ≤ n) :
    burnsideFun n 0 < (n ! : ℝ) ∧ (n ! : ℝ) < burnsideFun n (1 / 2) :=
  ⟨burnsideFun_zero_lt_factorial hn, factorial_lt_burnsideFun_one_half n⟩

end Papers.arxiv_1911_02824
