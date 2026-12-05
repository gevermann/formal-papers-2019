module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09299.LowFreqProfiles

import Mathlib.Analysis.Calculus.Taylor

/-!
# High-Frequency Auxiliary Functions and Asymptotic Profiles

High-frequency decay multiplier $\psi(b)$, auxiliary kernels $H_0, H_1$, Taylor expansion terms
$\mathcal{H}_0^k, \mathcal{H}_1^k$, derivative and Lagrange Taylor remainder bounds, asymptotic
profiles $D^k, C^k$, and the non-triviality/distinctness analysis of Remark 4.2(2) from
Sections 3, 4, and 5 of `main.tex` (`arXiv:1907.09299`).

## Main declarations

* `highFreqPsi`, `highFreqAux₀`, `highFreqAux₁`, `highFreqAux₀_zero_b`, `highFreqAux₁_zero_b`,
  `highFreqTerm₀`, `highFreqTerm₁`, `highFreqTerm₀_zero`, `highFreqTerm₁_zero`:
  high-frequency auxiliary kernels, smooth regularity, iterated-derivative bounds, and Lagrange
  Taylor remainder estimates (`abs_waveKernel₀_sub_sum_highFreqTerm₀_le`,
  `abs_waveKernel₁_sub_sum_highFreqTerm₁_le`).
* `highFreqProfileD`, `highFreqProfileC`, `highFreqProfileC_eq_sum`, `highFreqProfileC_zero_eq`,
  `highFreqProfileC_one_eq`: high-frequency profile hierarchy.
* `highFreqTerm₀_eq_leading_add`, `highFreqTerm₁_eq_leading_add`,
  `highFreqProfileD_even_eq_leading_add`, `highFreqProfileD_odd_eq_leading_add`,
  `exists_highFreqProfileD_ne_zero_of_even`, `exists_highFreqProfileD_ne_zero_of_odd`:
  Remark 4.2(2) leading-term polynomial decompositions and nonvanishing.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:1907.09299v1`): Section 3 (339–492),
  Section 4 (910–938), Section 5 (1870–1913).
* Formalization note: source lines 1880/1885 omit $p = 0$ and flip the $e^{\lambda_2 t}$ sign in
  the $E_1$ expansion (`waveKernel₁_sub_sum_highFreqTerm₁` formalizes the corrected identity);
  $\xi = 0$ divides by $0$ in $H_0, H_1$ (guarded with `0` at `ξ = 0`).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace Real

namespace Papers.arxiv_1907_09299

section HighFrequencyAux

private lemma sum_rec_eq {A B : ℕ → ℂ} (h0 : A 0 = B 0) (hs : ∀ k, A (k + 1) = A k + B (k + 1)) :
    ∀ k : ℕ, A k = ∑ m ∈ Finset.range (k + 1), B m
  | 0 => by simp [h0]
  | k + 1 => by rw [hs, Finset.sum_range_succ, sum_rec_eq h0 hs k]

/-- High-frequency decay multiplier $\psi(b) = \frac{2}{1 + \sqrt{1 - 4b}}$. -/
def highFreqPsi (b : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 - 4 * b))

/-- Unfolding identity for `highFreqPsi`. -/
theorem highFreqPsi_def (b : ℝ) : highFreqPsi b = 2 / (1 + Real.sqrt (1 - 4 * b)) := by rfl

@[simp] theorem highFreqPsi_zero : highFreqPsi 0 = 1 := by rw [highFreqPsi_def]; norm_num

/-- Lower bound `1 ≤ highFreqPsi b` for `0 ≤ b` (in particular on `b ∈ [0, 1 / 8]`). -/
theorem one_le_highFreqPsi {b : ℝ} (hb : 0 ≤ b) : 1 ≤ highFreqPsi b := by
  rw [highFreqPsi_def, one_le_div (by positivity)]
  linarith [Real.sqrt_le_one.mpr (by linarith : 1 - 4 * b ≤ 1)]

private lemma one_sub_four_mul_pos {b : ℝ} (hb : b ∈ Set.Iio (1 / 4 : ℝ)) : 0 < 1 - 4 * b := by
  have : b < 1 / 4 := hb; linarith

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `highFreqPsi` on `(-∞, 1 / 4)`. -/
theorem contDiffOn_highFreqPsi : ContDiffOn ℝ ⊤ highFreqPsi (Set.Iio (1 / 4)) :=
  contDiffOn_const.div (contDiffOn_const.add
    ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt fun _ hb ↦
      (one_sub_four_mul_pos hb).ne')) fun _ _ ↦ by positivity

/-- First derivative `deriv highFreqPsi 0 = 1`. -/
theorem deriv_highFreqPsi_zero : deriv highFreqPsi 0 = 1 := by
  have h0 : 1 - 4 * (0 : ℝ) = 1 := by norm_num
  have hs0 := (Real.hasDerivAt_sqrt (by rw [h0]; norm_num)).comp (0 : ℝ)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).const_sub 1 :
      HasDerivAt (fun b : ℝ ↦ 1 - 4 * b) (-4) 0)
  rw [h0, Real.sqrt_one] at hs0
  have hsq : HasDerivAt (fun b : ℝ ↦ 1 + Real.sqrt (1 - 4 * b)) (-2) 0 := by
    simpa using (hs0.congr_deriv (by norm_num : (1 / (2 * 1) * (-4) : ℝ) = -2)).const_add 1
  rw [show highFreqPsi = (fun _ : ℝ ↦ 2) / (fun b : ℝ ↦ 1 + Real.sqrt (1 - 4 * b)) from rfl,
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hsq (by norm_num)).deriv]; norm_num

variable {n : ℕ}

/-- High-frequency auxiliary kernel
$H_0(t, \xi, b) = \frac{1}{2} \exp\left(-\frac{t}{\|\xi\|^2} \psi(b)\right)$ for $\xi \ne 0$
(and $0$ at $\xi = 0$). -/
def highFreqAux₀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  if ξ = 0 then 0 else (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b)

/-- High-frequency auxiliary kernel
$H_1(t, \xi, b) = \exp\left(-\frac{t}{\|\xi\|^2} \psi(b)\right) / (\|\xi\|^4 \sqrt{1 - 4b})$
for $\xi \ne 0$ (and $0$ at $\xi = 0$). -/
def highFreqAux₁ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  if ξ = 0 then 0
  else Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) / (‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * b))

/-- Unfolding identity for `highFreqAux₀`. -/
theorem highFreqAux₀_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (b : ℝ) : highFreqAux₀ t ξ b =
    if ξ = 0 then 0 else (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) := by rfl

/-- Unfolding identity for `highFreqAux₁`. -/
theorem highFreqAux₁_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (b : ℝ) : highFreqAux₁ t ξ b =
    if ξ = 0 then 0 else Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) /
      (‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * b)) := by rfl

@[simp] theorem highFreqAux₀_zero_freq (t b : ℝ) :
    highFreqAux₀ t (0 : EuclideanSpace ℝ (Fin n)) b = 0 := by simp [highFreqAux₀_def]

@[simp] theorem highFreqAux₁_zero_freq (t b : ℝ) :
    highFreqAux₁ t (0 : EuclideanSpace ℝ (Fin n)) b = 0 := by simp [highFreqAux₁_def]

/-- Off-origin evaluation of `highFreqAux₀`. -/
theorem highFreqAux₀_of_ne (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (b : ℝ) :
    highFreqAux₀ t ξ b = (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) := by
  simp [highFreqAux₀_def, hξ]

/-- Off-origin evaluation of `highFreqAux₁`. -/
theorem highFreqAux₁_of_ne (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (b : ℝ) :
    highFreqAux₁ t ξ b = Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) /
      (‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * b)) := by simp [highFreqAux₁_def, hξ]

/-- Value of `highFreqAux₀` at `b = 0` for `ξ ≠ 0`. -/
theorem highFreqAux₀_zero_b (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    highFreqAux₀ t ξ 0 = (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2)) := by
  rw [highFreqAux₀_of_ne t hξ, highFreqPsi_zero, mul_one]

/-- Value of `highFreqAux₁` at `b = 0` for `ξ ≠ 0`. -/
theorem highFreqAux₁_zero_b (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    highFreqAux₁ t ξ 0 = Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 := by
  rw [highFreqAux₁_of_ne t hξ, highFreqPsi_zero, mul_one]; norm_num

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `highFreqAux₀ t ξ` on `(-∞, 1 / 4)`. -/
theorem contDiffOn_highFreqAux₀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (highFreqAux₀ t ξ) (Set.Iio (1 / 4)) := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [show highFreqAux₀ t (0 : EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from
      funext fun _ ↦ by simp]; exact contDiffOn_const
  · rw [show highFreqAux₀ t ξ = fun b ↦ (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) from
      funext (highFreqAux₀_of_ne t hξ)]
    exact contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_highFreqPsi).exp)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `highFreqAux₁ t ξ` on `(-∞, 1 / 4)`. -/
theorem contDiffOn_highFreqAux₁ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (highFreqAux₁ t ξ) (Set.Iio (1 / 4)) := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [show highFreqAux₁ t (0 : EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from
      funext fun _ ↦ by simp]; exact contDiffOn_const
  · rw [show highFreqAux₁ t ξ = fun b ↦ Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) /
      (‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * b)) from funext (highFreqAux₁_of_ne t hξ)]
    refine ((contDiffOn_const.mul contDiffOn_highFreqPsi).exp).div
      (contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt
        fun _ hb ↦ (one_sub_four_mul_pos hb).ne')) fun _ hb ↦ ?_
    have := norm_pos_iff.mpr hξ; have := Real.sqrt_pos.mpr (one_sub_four_mul_pos hb); positivity

private lemma sqrt_two_le_props {ξ : EuclideanSpace ℝ (Fin n)} (hξ : Real.sqrt 2 ≤ ‖ξ‖) :
    ξ ≠ 0 ∧ 8 ≤ ‖ξ‖ ^ 6 ∧ 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 ∧ (‖ξ‖ ^ 6)⁻¹ ≤ 1 / 8 := by
  have hr0 : 0 < ‖ξ‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hξ
  have hr2 : 2 ≤ ‖ξ‖ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hξ 2; rwa [Real.sq_sqrt zero_le_two] at h
  have hr6 : 8 ≤ ‖ξ‖ ^ 6 := by nlinarith [sq_nonneg (‖ξ‖ ^ 2),
    show (‖ξ‖ ^ 2) ^ 3 = ‖ξ‖ ^ 6 by ring, pow_le_pow_left₀ zero_le_two hr2 3]
  exact ⟨norm_ne_zero_iff.mp hr0.ne', hr6,
    by nlinarith [sq_pos_of_pos hr0, show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring],
    by rw [one_div]; exact inv_anti₀ (by norm_num) hr6⟩

private lemma sqrt_discr_highFreq {ξ : EuclideanSpace ℝ (Fin n)} (hξ : Real.sqrt 2 ≤ ‖ξ‖) :
    Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 4 * Real.sqrt (1 - 4 * (‖ξ‖ ^ 6)⁻¹) := by
  obtain ⟨hξ0, _⟩ := sqrt_two_le_props hξ
  rw [show ‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2 = (‖ξ‖ ^ 4) ^ 2 * (1 - 4 * (‖ξ‖ ^ 6)⁻¹) by
    field_simp [norm_ne_zero_iff.mpr hξ0], Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (norm_nonneg ξ) 4)]

private lemma neg_inv_sq_mul_highFreqPsi_eq_root₁ {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt 2 ≤ ‖ξ‖) : -(‖ξ‖ ^ 2)⁻¹ * highFreqPsi (‖ξ‖ ^ 6)⁻¹ = dampedCharRoot₁ ξ := by
  obtain ⟨hξ0, _, _, hinv⟩ := sqrt_two_le_props hξ
  set s := Real.sqrt (1 - 4 * (‖ξ‖ ^ 6)⁻¹)
  have hs2 : s ^ 2 = 1 - 4 * (‖ξ‖ ^ 6)⁻¹ := Real.sq_sqrt (by linarith)
  have hden : 1 + s ≠ 0 := by positivity
  rw [highFreqPsi_def, dampedCharRoot₁_def, sqrt_discr_highFreq hξ]
  change -(‖ξ‖ ^ 2)⁻¹ * (2 / (1 + s)) = (-(‖ξ‖ ^ 4) + ‖ξ‖ ^ 4 * s) / 2
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
    show -(‖ξ‖ ^ 2)⁻¹ * (2 / (1 + s)) * 2 = -(4 * (‖ξ‖ ^ 2)⁻¹) / (1 + s) by ring, div_eq_iff hden]
  calc -(4 * (‖ξ‖ ^ 2)⁻¹) = -(‖ξ‖ ^ 4 * (4 * (‖ξ‖ ^ 6)⁻¹)) := by
        field_simp [norm_ne_zero_iff.mpr hξ0]
    _ = -(‖ξ‖ ^ 4 * (1 - s ^ 2)) := by rw [show 4 * (‖ξ‖ ^ 6)⁻¹ = 1 - s ^ 2 by linarith]
    _ = (-(‖ξ‖ ^ 4) + ‖ξ‖ ^ 4 * s) * (1 + s) := by ring

/-- High-frequency decomposition of `waveKernel₀` for `Real.sqrt 2 ≤ ‖ξ‖`. -/
theorem waveKernel₀_eq_highFreqAux₀_add (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt 2 ≤ ‖ξ‖) : waveKernel₀ t ξ =
      highFreqAux₀ t ξ (‖ξ‖ ^ 6)⁻¹ + (1 / 2) * Real.exp (dampedCharRoot₂ ξ * t) := by
  obtain ⟨hξ0, _, h8, _⟩ := sqrt_two_le_props hξ
  rw [waveKernel₀_eq_exp_roots t h8.le, highFreqAux₀_of_ne t hξ0,
    show -(t / ‖ξ‖ ^ 2) * highFreqPsi (‖ξ‖ ^ 6)⁻¹ = dampedCharRoot₁ ξ * t by
      rw [← neg_inv_sq_mul_highFreqPsi_eq_root₁ hξ]; ring]; ring

/-- High-frequency decomposition of `waveKernel₁` for `Real.sqrt 2 ≤ ‖ξ‖`. -/
theorem waveKernel₁_eq_highFreqAux₁_sub (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt 2 ≤ ‖ξ‖) : waveKernel₁ t ξ = highFreqAux₁ t ξ (‖ξ‖ ^ 6)⁻¹ -
      Real.exp (dampedCharRoot₂ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  obtain ⟨hξ0, _, h8, _⟩ := sqrt_two_le_props hξ
  rw [waveKernel₁_eq_exp_roots t h8, highFreqAux₁_of_ne t hξ0,
    show -(t / ‖ξ‖ ^ 2) * highFreqPsi (‖ξ‖ ^ 6)⁻¹ = dampedCharRoot₁ ξ * t by
      rw [← neg_inv_sq_mul_highFreqPsi_eq_root₁ hξ]; ring, ← sqrt_discr_highFreq hξ, sub_div]

/-- $k$-th high-frequency Taylor expansion term
$\mathcal{H}_0^k(t, \xi) = \frac{1}{k!} \partial_b^k H_0(t, \xi, 0) \|\xi\|^{-6k}$. -/
def highFreqTerm₀ (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (highFreqAux₀ t ξ) 0) * (‖ξ‖ ^ (6 * k))⁻¹

/-- $k$-th high-frequency Taylor expansion term
$\mathcal{H}_1^k(t, \xi) = \frac{1}{k!} \partial_b^k H_1(t, \xi, 0) \|\xi\|^{-6k}$. -/
def highFreqTerm₁ (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (highFreqAux₁ t ξ) 0) * (‖ξ‖ ^ (6 * k))⁻¹

/-- Unfolding identity for `highFreqTerm₀`. -/
@[grind =] theorem highFreqTerm₀_def (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    highFreqTerm₀ k t ξ =
      ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (highFreqAux₀ t ξ) 0) * (‖ξ‖ ^ (6 * k))⁻¹ :=
  by rfl

/-- Unfolding identity for `highFreqTerm₁`. -/
@[grind =] theorem highFreqTerm₁_def (k : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    highFreqTerm₁ k t ξ =
      ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (highFreqAux₁ t ξ) 0) * (‖ξ‖ ^ (6 * k))⁻¹ :=
  by rfl

@[simp] theorem highFreqTerm₀_zero_freq (k : ℕ) (t : ℝ) :
    highFreqTerm₀ k t (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [highFreqTerm₀_def, show highFreqAux₀ t (0 : EuclideanSpace ℝ (Fin n)) = 0 from
    funext fun _ ↦ by simp]; simp

@[simp] theorem highFreqTerm₁_zero_freq (k : ℕ) (t : ℝ) :
    highFreqTerm₁ k t (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [highFreqTerm₁_def, show highFreqAux₁ t (0 : EuclideanSpace ℝ (Fin n)) = 0 from
    funext fun _ ↦ by simp]; simp

/-- Leading term `highFreqTerm₀ 0 t ξ` for `ξ ≠ 0`. -/
theorem highFreqTerm₀_zero (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    highFreqTerm₀ 0 t ξ = (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2)) := by
  simp [highFreqTerm₀_def, highFreqAux₀_zero_b t hξ]

/-- Leading term `highFreqTerm₁ 0 t ξ` for `ξ ≠ 0`. -/
theorem highFreqTerm₁_zero (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    highFreqTerm₁ 0 t ξ = Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 := by
  simp [highFreqTerm₁_def, highFreqAux₁_zero_b t hξ]

private def highFreqBase (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b)

private lemma hasDerivAt_highFreqBase (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) {b : ℝ}
    (hb : b ∈ Set.Iio (1 / 4 : ℝ)) : HasDerivAt (highFreqBase t ξ)
      ((t / ‖ξ‖ ^ 2) * (-deriv highFreqPsi b) * highFreqBase t ξ b) b := by
  have hexp := (((contDiffOn_highFreqPsi.contDiffAt (isOpen_Iio.mem_nhds hb)).differentiableAt
    (by simp)).hasDerivAt.const_mul (-(t / ‖ξ‖ ^ 2))).exp
  change HasDerivAt (highFreqBase t ξ) (Real.exp (-(t / ‖ξ‖ ^ 2) * highFreqPsi b) *
    (-(t / ‖ξ‖ ^ 2) * deriv highFreqPsi b)) b at hexp
  convert hexp using 1; dsimp only [highFreqBase]; ring

private lemma abs_iteratedDeriv_highFreqBase_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)) {b : ℝ},
      b ∈ Set.Icc (0 : ℝ) (1 / 8) → |iteratedDeriv j (highFreqBase t ξ) b| ≤
        C * Real.exp (-(t / ‖ξ‖ ^ 2)) * ∑ p ∈ Finset.range (j + 1), (t / ‖ξ‖ ^ 2) ^ p := by
  have hg : ContDiffOn ℝ ⊤ (fun b : ℝ ↦ -deriv highFreqPsi b) (Set.Iio (1 / 4)) :=
    (contDiffOn_highFreqPsi.deriv_of_isOpen isOpen_Iio (by simp)).neg
  have hK : Set.Icc (0 : ℝ) (1 / 8) ⊆ Set.Iio (1 / 4 : ℝ) := fun b hb ↦ by
    change b < 1 / 4; linarith [hb.2]
  obtain ⟨C, hC, hbd⟩ := norm_iteratedDeriv_le_of_hasDerivAt isOpen_Iio hg isCompact_Icc hK j
  refine ⟨C, hC, fun {t} ht ξ {b} hb ↦ ?_⟩
  have h1 := hbd (T := t / ‖ξ‖ ^ 2) (fun x hx ↦ hasDerivAt_highFreqBase t ξ hx) b hb
  have hpos : 0 < highFreqBase t ξ b := Real.exp_pos _
  have h2 : highFreqBase t ξ b ≤ Real.exp (-(t / ‖ξ‖ ^ 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [one_le_highFreqPsi hb.1, div_nonneg ht (sq_nonneg ‖ξ‖)])
  rw [Real.norm_eq_abs (iteratedDeriv j (highFreqBase t ξ) b),
    Real.norm_eq_abs (highFreqBase t ξ b), abs_of_pos hpos,
    Real.norm_of_nonneg (div_nonneg ht (sq_nonneg _))] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hC.le)
    (Finset.sum_nonneg fun p _ ↦ pow_nonneg (div_nonneg ht (sq_nonneg ‖ξ‖)) p))).trans_eq (by ring)

/-- Uniform iterated derivative bound for `highFreqAux₀` on `b ∈ [0, 1 / 8]`. -/
theorem abs_iteratedDeriv_highFreqAux₀_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)) {b : ℝ},
      b ∈ Set.Icc (0 : ℝ) (1 / 8) → |iteratedDeriv j (highFreqAux₀ t ξ) b| ≤
        C * Real.exp (-(t / ‖ξ‖ ^ 2)) * ∑ p ∈ Finset.range (j + 1), (t / ‖ξ‖ ^ 2) ^ p := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_highFreqBase_le (n := n) j
  refine ⟨C / 2, by positivity, fun {t} ht ξ {b} hb ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; rw [show highFreqAux₀ t (0 : EuclideanSpace ℝ (Fin n)) = 0 from
      funext fun _ ↦ by simp, iteratedDeriv_const_zero, abs_zero]; positivity
  · rw [show highFreqAux₀ t ξ = fun x ↦ (1 / 2) * highFreqBase t ξ x from
      funext (highFreqAux₀_of_ne t hξ), iteratedDeriv_const_mul_field, abs_mul,
      abs_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (hbd ht ξ hb) (by norm_num)).trans_eq (by ring)

/-- Uniform iterated derivative bound for `highFreqAux₁` on `b ∈ [0, 1 / 8]`. -/
theorem abs_iteratedDeriv_highFreqAux₁_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ (ξ : EuclideanSpace ℝ (Fin n)) {b : ℝ},
      b ∈ Set.Icc (0 : ℝ) (1 / 8) → |iteratedDeriv j (highFreqAux₁ t ξ) b| ≤
        (C / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) *
          ∑ p ∈ Finset.range (j + 1), (t / ‖ξ‖ ^ 2) ^ p := by
  have hK : Set.Icc (0 : ℝ) (1 / 8) ⊆ Set.Iio (1 / 4 : ℝ) := fun b hb ↦ by
    change b < 1 / 4; linarith [hb.2]
  have hw : ContDiffOn ℝ ⊤ (fun b : ℝ ↦ (Real.sqrt (1 - 4 * b))⁻¹) (Set.Iio (1 / 4)) :=
    ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sqrt fun _ hb ↦
      (one_sub_four_mul_pos hb).ne').inv fun _ hb ↦
        (Real.sqrt_pos.mpr (one_sub_four_mul_pos hb)).ne'
  choose Cb hCb_pos hCb using fun m ↦ abs_iteratedDeriv_highFreqBase_le (n := n) m
  obtain ⟨C, hC, hmul⟩ := abs_iteratedDeriv_mul_weight_le isOpen_Iio hw isCompact_Icc hK hCb_pos j
  refine ⟨C, hC, fun {t} ht ξ {b} hb ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; rw [show highFreqAux₁ t (0 : EuclideanSpace ℝ (Fin n)) = 0 from
      funext fun _ ↦ by simp, iteratedDeriv_const_zero, abs_zero]; simp
  · have hres := hmul (contDiffOn_const.mul contDiffOn_highFreqPsi).exp
      (div_nonneg ht (sq_nonneg _)) (Real.exp_pos _).le (fun m _ x hx ↦ hCb m ht ξ hx) b hb
    rw [show highFreqAux₁ t ξ = fun x ↦ (‖ξ‖ ^ 4)⁻¹ * ((Real.sqrt (1 - 4 * x))⁻¹ *
        highFreqBase t ξ x) from funext fun x ↦ by rw [highFreqAux₁_of_ne t hξ, highFreqBase]; ring,
      iteratedDeriv_const_mul_field, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg ξ) 4))]
    exact (mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr (pow_nonneg (norm_nonneg ξ) 4))).trans_eq
      (by ring)

private lemma highFreq_taylor_sub_aux {H : ℝ → ℝ} (hH : ContDiffOn ℝ ⊤ H (Set.Iio (1 / 4)))
    (j : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : Real.sqrt 2 ≤ ‖ξ‖) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, H (‖ξ‖ ^ 6)⁻¹ - ∑ p ∈ Finset.range (j + 1),
        ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p H 0) * (‖ξ‖ ^ (6 * p))⁻¹ =
      ((Nat.factorial (j + 1) : ℝ)⁻¹ * iteratedDeriv (j + 1) H (θ * (‖ξ‖ ^ 6)⁻¹)) *
        (‖ξ‖ ^ (6 * (j + 1)))⁻¹ := by
  obtain ⟨_, _, _, hinv⟩ := sqrt_two_le_props hξ
  obtain ⟨θ, hθ, hrem⟩ := taylor_lagrange_zero isOpen_Iio hH (by norm_num)
    (inv_pos.mpr (by linarith : (0 : ℝ) < ‖ξ‖ ^ 6))
    (fun _ hb ↦ lt_of_le_of_lt hb.2 (by linarith : (‖ξ‖ ^ 6)⁻¹ < 1 / 4)) j
  exact ⟨θ, hθ, by rw [show ∑ p ∈ Finset.range (j + 1), ((Nat.factorial p : ℝ)⁻¹ *
    iteratedDeriv p H 0) * (‖ξ‖ ^ (6 * p))⁻¹ = ∑ p ∈ Finset.range (j + 1),
    ((Nat.factorial p : ℝ)⁻¹ * iteratedDeriv p H 0) * ((‖ξ‖ ^ 6)⁻¹) ^ p from
    Finset.sum_congr rfl fun p _ ↦ by rw [inv_pow, pow_mul], hrem, inv_pow, pow_mul]⟩

/-- Lagrange Taylor remainder identity for `waveKernel₀` on `Real.sqrt 2 ≤ ‖ξ‖`
(source line 1874). -/
theorem waveKernel₀_sub_sum_highFreqTerm₀ (j : ℕ) (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt 2 ≤ ‖ξ‖) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      waveKernel₀ t ξ - ∑ p ∈ Finset.range (j + 1), highFreqTerm₀ p t ξ =
        ((Nat.factorial (j + 1) : ℝ)⁻¹ *
          iteratedDeriv (j + 1) (highFreqAux₀ t ξ) (θ * (‖ξ‖ ^ 6)⁻¹)) *
          (‖ξ‖ ^ (6 * (j + 1)))⁻¹ + (1 / 2) * Real.exp (dampedCharRoot₂ ξ * t) := by
  obtain ⟨θ, hθ, hrem⟩ := highFreq_taylor_sub_aux (contDiffOn_highFreqAux₀ t ξ) j hξ
  exact ⟨θ, hθ, by rw [waveKernel₀_eq_highFreqAux₀_add t hξ, add_sub_right_comm]; congr 1⟩

/-- Lagrange Taylor remainder identity for `waveKernel₁` on `Real.sqrt 2 ≤ ‖ξ‖`
(corrected source line 1880). -/
theorem waveKernel₁_sub_sum_highFreqTerm₁ (j : ℕ) (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : Real.sqrt 2 ≤ ‖ξ‖) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      waveKernel₁ t ξ - ∑ p ∈ Finset.range (j + 1), highFreqTerm₁ p t ξ =
        ((Nat.factorial (j + 1) : ℝ)⁻¹ *
          iteratedDeriv (j + 1) (highFreqAux₁ t ξ) (θ * (‖ξ‖ ^ 6)⁻¹)) *
          (‖ξ‖ ^ (6 * (j + 1)))⁻¹ -
          Real.exp (dampedCharRoot₂ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  obtain ⟨θ, hθ, hrem⟩ := highFreq_taylor_sub_aux (contDiffOn_highFreqAux₁ t ξ) j hξ
  exact ⟨θ, hθ, by rw [waveKernel₁_eq_highFreqAux₁_sub t hξ, sub_right_comm]; congr 1⟩

private lemma highFreq_rem_le_aux {j : ℕ} {t r D E S : ℝ} {R : ℝ → ℝ}
    (hrem : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (D = ((Nat.factorial (j + 1) : ℝ)⁻¹ * R θ) *
      (r ^ (6 * (j + 1)))⁻¹ + E) ∨ (D = ((Nat.factorial (j + 1) : ℝ)⁻¹ * R θ) *
      (r ^ (6 * (j + 1)))⁻¹ - E))
    (hR : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, |R θ| ≤ S * Real.exp (-(t / r ^ 2)) *
      ∑ p ∈ Finset.range (j + 2), (t / r ^ 2) ^ p) (hE : 0 ≤ E) (hr : 0 ≤ r) :
    |D| ≤ (S / (Nat.factorial (j + 1) : ℝ)) * Real.exp (-(t / r ^ 2)) * (r ^ (6 * (j + 1)))⁻¹ *
      ∑ p ∈ Finset.range (j + 2), (t / r ^ 2) ^ p + E := by
  obtain ⟨θ, hθ, h1 | h1⟩ := hrem <;> rw [h1] <;>
    [refine (abs_add_le _ _).trans ?_; refine (abs_sub _ _).trans ?_] <;>
    · rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr _)), abs_of_nonneg hE]
      have hbd := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR θ hθ) (by positivity))
        (inv_nonneg.mpr (pow_nonneg hr (6 * (j + 1))))).trans_eq
        (show (Nat.factorial (j + 1) : ℝ)⁻¹ * (S * Real.exp (-(t / r ^ 2)) *
          ∑ p ∈ Finset.range (j + 2), (t / r ^ 2) ^ p) * (r ^ (6 * (j + 1)))⁻¹ =
          (S / (Nat.factorial (j + 1) : ℝ)) * Real.exp (-(t / r ^ 2)) * (r ^ (6 * (j + 1)))⁻¹ *
            ∑ p ∈ Finset.range (j + 2), (t / r ^ 2) ^ p by ring)
      linarith

/-- Pointwise bound on the high-frequency remainder of `waveKernel₀` for `Real.sqrt 2 ≤ ‖ξ‖`. -/
theorem abs_waveKernel₀_sub_sum_highFreqTerm₀_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, Real.sqrt 2 ≤ ‖ξ‖ →
      |waveKernel₀ t ξ - ∑ p ∈ Finset.range (j + 1), highFreqTerm₀ p t ξ| ≤
        C * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * (j + 1)))⁻¹ *
          ∑ p ∈ Finset.range (j + 2), (t / ‖ξ‖ ^ 2) ^ p +
          (1 / 2) * Real.exp (dampedCharRoot₂ ξ * t) := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_highFreqAux₀_le (n := n) (j + 1)
  refine ⟨C / (Nat.factorial (j + 1) : ℝ), by positivity, fun {t} ht {ξ} hξ ↦ ?_⟩
  obtain ⟨_, _, _, hinv⟩ := sqrt_two_le_props hξ
  obtain ⟨θ, hθ, hrem⟩ := waveKernel₀_sub_sum_highFreqTerm₀ j t hξ
  exact (highFreq_rem_le_aux (R := fun θ ↦ iteratedDeriv (j + 1) (highFreqAux₀ t ξ)
    (θ * (‖ξ‖ ^ 6)⁻¹)) ⟨θ, hθ, Or.inl hrem⟩ (fun θ' hθ' ↦ hbd ht ξ
      ⟨mul_nonneg hθ'.1.le (by positivity), (mul_le_mul hθ'.2.le hinv (by positivity)
        zero_le_one).trans_eq (one_mul _)⟩) (by positivity) (norm_nonneg ξ)).trans_eq (by ring)

/-- Pointwise bound on the high-frequency remainder of `waveKernel₁` for `Real.sqrt 2 ≤ ‖ξ‖`. -/
theorem abs_waveKernel₁_sub_sum_highFreqTerm₁_le (j : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, Real.sqrt 2 ≤ ‖ξ‖ →
      |waveKernel₁ t ξ - ∑ p ∈ Finset.range (j + 1), highFreqTerm₁ p t ξ| ≤
        (C / ‖ξ‖ ^ 4) * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * (j + 1)))⁻¹ *
          ∑ p ∈ Finset.range (j + 2), (t / ‖ξ‖ ^ 2) ^ p +
          Real.exp (dampedCharRoot₂ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_highFreqAux₁_le (n := n) (j + 1)
  refine ⟨C / (Nat.factorial (j + 1) : ℝ), by positivity, fun {t} ht {ξ} hξ ↦ ?_⟩
  obtain ⟨_, _, _, hinv⟩ := sqrt_two_le_props hξ
  obtain ⟨θ, hθ, hrem⟩ := waveKernel₁_sub_sum_highFreqTerm₁ j t hξ
  exact (highFreq_rem_le_aux (S := C / ‖ξ‖ ^ 4) (R := fun θ ↦ iteratedDeriv (j + 1)
    (highFreqAux₁ t ξ) (θ * (‖ξ‖ ^ 6)⁻¹)) ⟨θ, hθ, Or.inr hrem⟩ (fun θ' hθ' ↦ hbd ht ξ
      ⟨mul_nonneg hθ'.1.le (by positivity), (mul_le_mul hθ'.2.le hinv (by positivity)
        zero_le_one).trans_eq (one_mul _)⟩)
    (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (norm_nonneg ξ)).trans_eq (by ring)

/-- High-frequency profile increment $D^k(t, \xi)$ (source lines 451–467). -/
def highFreqProfileD (k : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if k % 2 = 0 then
    ((highFreqTerm₀ (k / 2) t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ (k / 2) t ξ : ℝ) : ℂ) * u₀hat ξ
  else (highFreqTerm₁ ((k - 1) / 2) t ξ : ℂ) * u₁hat ξ

/-- Unfolding identity for `highFreqProfileD`. -/
theorem highFreqProfileD_def (k : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : highFreqProfileD k u₀hat u₁hat t ξ =
      if k % 2 = 0 then ((highFreqTerm₀ (k / 2) t ξ + (‖ξ‖ ^ 4 / 2) *
        highFreqTerm₁ (k / 2) t ξ : ℝ) : ℂ) * u₀hat ξ
      else (highFreqTerm₁ ((k - 1) / 2) t ξ : ℂ) * u₁hat ξ := by rfl

/-- Even-index evaluation of `highFreqProfileD`. -/
theorem highFreqProfileD_even (k' : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : highFreqProfileD (2 * k') u₀hat u₁hat t ξ =
      ((highFreqTerm₀ k' t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ k' t ξ : ℝ) : ℂ) * u₀hat ξ := by
  simp [highFreqProfileD_def]

/-- Odd-index evaluation of `highFreqProfileD`. -/
theorem highFreqProfileD_odd (k' : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : highFreqProfileD (2 * k' + 1) u₀hat u₁hat t ξ =
      (highFreqTerm₁ k' t ξ : ℂ) * u₁hat ξ := by simp [highFreqProfileD_def]

/-- High-frequency asymptotic profile $C^k(t, \xi)$ (source lines 444–449). -/
def highFreqProfileC :
    ℕ → (EuclideanSpace ℝ (Fin n) → ℂ) → (EuclideanSpace ℝ (Fin n) → ℂ) → ℝ →
      EuclideanSpace ℝ (Fin n) → ℂ
  | 0, u₀hat, u₁hat, t, ξ => highFreqProfileD 0 u₀hat u₁hat t ξ
  | k + 1, u₀hat, u₁hat, t, ξ =>
      highFreqProfileC k u₀hat u₁hat t ξ + highFreqProfileD (k + 1) u₀hat u₁hat t ξ

@[simp] theorem highFreqProfileC_zero_deg (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    highFreqProfileC 0 u₀hat u₁hat t ξ = highFreqProfileD 0 u₀hat u₁hat t ξ := by rfl

@[simp] theorem highFreqProfileC_succ (k : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : highFreqProfileC (k + 1) u₀hat u₁hat t ξ =
      highFreqProfileC k u₀hat u₁hat t ξ + highFreqProfileD (k + 1) u₀hat u₁hat t ξ := by rfl

/-- Summation identity $C^k = \sum_{m=0}^k D^m$. -/
theorem highFreqProfileC_eq_sum_D (k : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : highFreqProfileC k u₀hat u₁hat t ξ =
      ∑ m ∈ Finset.range (k + 1), highFreqProfileD m u₀hat u₁hat t ξ := by
  exact sum_rec_eq (A := fun m ↦ highFreqProfileC m u₀hat u₁hat t ξ)
    (B := fun m ↦ highFreqProfileD m u₀hat u₁hat t ξ) rfl (fun _ ↦ rfl) k

/-- Closed-form split of `highFreqProfileC` into even (`u₀hat`) and odd (`u₁hat`)
parts (source lines 470–492). -/
theorem highFreqProfileC_eq_sum (k : ℕ) (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : highFreqProfileC k u₀hat u₁hat t ξ =
      (∑ p ∈ Finset.range (k / 2 + 1),
        ((highFreqTerm₀ p t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ p t ξ : ℝ) : ℂ) * u₀hat ξ) +
      (∑ p ∈ Finset.range ((k + 1) / 2), (highFreqTerm₁ p t ξ : ℂ) * u₁hat ξ) := by
  induction k with
  | zero => simp [highFreqProfileD_def]
  | succ k ih =>
      rw [highFreqProfileC_succ, ih, highFreqProfileD_def]
      by_cases he : (k + 1) % 2 = 0
      · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
        simp only [he, ↓reduceIte, show (k + 1 + 1) / 2 = (k + 1) / 2 by omega]
        rw [show (k + 1) / 2 + 1 = (k / 2 + 1) + 1 by omega, Finset.sum_range_succ (fun p ↦
          ((highFreqTerm₀ p t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ p t ξ : ℝ) : ℂ) * u₀hat ξ)
          (k / 2 + 1), ← h1]; ring
      · have h1 : (k + 1) / 2 = k / 2 := by omega
        simp only [he, ↓reduceIte, h1, show (k + 1 - 1) / 2 = k / 2 by omega]
        rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega,
          Finset.sum_range_succ (fun p ↦ (highFreqTerm₁ p t ξ : ℂ) * u₁hat ξ) (k / 2)]; ring

/-- Source lines 470–492 piecewise closed form for `highFreqProfileC` when $k \ge 1$. -/
theorem highFreqProfileC_eq_sum_of_pos {k : ℕ} (hk : 1 ≤ k)
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    highFreqProfileC k u₀hat u₁hat t ξ = (∑ p ∈ Finset.range (k / 2 + 1),
        ((highFreqTerm₀ p t ξ + (‖ξ‖ ^ 4 / 2) * highFreqTerm₁ p t ξ : ℝ) : ℂ) * u₀hat ξ) +
      (∑ p ∈ Finset.range ((k - 1) / 2 + 1), (highFreqTerm₁ p t ξ : ℂ) * u₁hat ξ) := by
  rw [highFreqProfileC_eq_sum, show (k + 1) / 2 = (k - 1) / 2 + 1 by omega]

/-- Leading high-frequency profile $C^0(t, \xi) = e^{-t/\|\xi\|^2} \widehat{u_0}(\xi)$ for
$\xi \ne 0$. -/
theorem highFreqProfileC_zero_eq (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    highFreqProfileC 0 u₀hat u₁hat t ξ = (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * u₀hat ξ := by
  have hr4 : ‖ξ‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hξ)
  rw [highFreqProfileC_zero_deg, show (0 : ℕ) = 2 * 0 from rfl, highFreqProfileD_even,
    highFreqTerm₀_zero t hξ, highFreqTerm₁_zero t hξ, show (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2)) +
      (‖ξ‖ ^ 4 / 2) * (Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4) = Real.exp (-(t / ‖ξ‖ ^ 2)) by
      field_simp [hr4]; ring]

/-- First-order high-frequency profile $C^1(t, \xi)$ for $\xi \ne 0$. -/
theorem highFreqProfileC_one_eq (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) : highFreqProfileC 1 u₀hat u₁hat t ξ =
      (Real.exp (-(t / ‖ξ‖ ^ 2)) : ℂ) * u₀hat ξ +
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) / ‖ξ‖ ^ 4 : ℝ) : ℂ) * u₁hat ξ := by
  rw [highFreqProfileC_succ, highFreqProfileC_zero_eq u₀hat u₁hat t hξ,
    show (0 + 1 : ℕ) = 2 * 0 + 1 from rfl, highFreqProfileD_odd, highFreqTerm₁_zero t hξ]

private lemma sum_poly_coeff (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (k : ℕ) :
    (∑ m ∈ s, f m).coeff k = ∑ m ∈ s, (f m).coeff k := by
  induction s using Finset.induction_on <;> simp [Finset.sum_insert, *]

private lemma sum_poly_eval (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (x : ℝ) :
    (∑ m ∈ s, f m).eval x = ∑ m ∈ s, (f m).eval x := by
  induction s using Finset.induction_on <;> simp [Finset.sum_insert, *]

private lemma poly_of_leading_add (k : ℕ) (lead : ℝ) (c : ℕ → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧ P.coeff k = lead ∧
      ∀ x : ℝ, P.eval x = lead * x ^ k + ∑ p ∈ Finset.range k, c p * x ^ p := by
  refine ⟨Polynomial.C lead * Polynomial.X ^ k +
    ∑ p ∈ Finset.range k, Polynomial.C (c p) * Polynomial.X ^ p,
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      le_rfl) ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun p hp ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Finset.mem_range.mp hp).le))), ?_, fun x ↦ ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦
      absurd rfl h, sum_poly_coeff, Finset.sum_eq_zero fun p hp ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_range.mp hp).ne'], add_zero]
  · simp [Polynomial.eval_add, sum_poly_eval]

private lemma iteratedDeriv_mul_highFreqBase_eq {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ ⊤ w (Set.Iio (1 / 4))) (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)),
      iteratedDeriv j (fun b ↦ w b * highFreqBase t ξ b) 0 = Real.exp (-(t / ‖ξ‖ ^ 2)) *
        (w 0 * (-(t / ‖ξ‖ ^ 2)) ^ j + ∑ p ∈ Finset.range j, c p * (t / ‖ξ‖ ^ 2) ^ p) := by
  let g : ℝ → ℝ := fun b ↦ -deriv highFreqPsi b
  have hg : ContDiffOn ℝ ⊤ g (Set.Iio (1 / 4)) :=
    (contDiffOn_highFreqPsi.deriv_of_isOpen isOpen_Iio (by simp)).neg
  choose Pbase hPbase_deg hPbase_coeff hPbase_eval using fun m ↦
    poly_of_leading_add m ((-1 : ℝ) ^ m) (fun p ↦ odeIterCoeff g m p 0)
  let P : Polynomial ℝ := ∑ m ∈ Finset.range (j + 1),
    Polynomial.C ((j.choose m : ℝ) * iteratedDeriv m w 0) * Pbase (j - m)
  have hdeg : P.natDegree ≤ j := (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ((hPbase_deg (j - m)).trans (Nat.sub_le _ _)))
  have hlead : P.coeff j = w 0 * (-1) ^ j := by
    have hsum0 : ∑ m ∈ Finset.range j, (j.choose (m + 1) : ℝ) * iteratedDeriv (m + 1) w 0 *
        (Pbase (j - (m + 1))).coeff j = 0 := Finset.sum_eq_zero fun m hm ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hPbase_deg _).trans_lt
        (by have := Finset.mem_range.mp hm; omega)), mul_zero]
    rw [show P.coeff j = ∑ m ∈ Finset.range (j + 1), (Polynomial.C ((j.choose m : ℝ) *
      iteratedDeriv m w 0) * Pbase (j - m)).coeff j from sum_poly_coeff _ _ j]
    simp only [Polynomial.coeff_C_mul, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one,
      one_mul, iteratedDeriv_zero, Nat.sub_zero, hPbase_coeff j, hsum0, zero_add]
  refine ⟨fun p ↦ P.coeff p, fun t ξ ↦ ?_⟩
  have hbase : ∀ m, iteratedDeriv m (highFreqBase t ξ) 0 =
      Real.exp (-(t / ‖ξ‖ ^ 2)) * (Pbase m).eval (t / ‖ξ‖ ^ 2) := fun m ↦ by
    rw [iteratedDeriv_eq_sum_odeIterCoeff isOpen_Iio hg (fun x hx ↦ hasDerivAt_highFreqBase t ξ hx)
      m (by norm_num), highFreqBase, highFreqPsi_zero, mul_one, Finset.sum_range_succ,
      odeIterCoeff_diag g 0 m, show g 0 = -1 by simp [g, deriv_highFreqPsi_zero], hPbase_eval,
      ← mul_pow, show ∑ p ∈ Finset.range m, (t / ‖ξ‖ ^ 2) ^ p * odeIterCoeff g m p 0 =
      ∑ p ∈ Finset.range m, odeIterCoeff g m p 0 * (t / ‖ξ‖ ^ 2) ^ p from
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _]; ring
  have hbase_cd : ContDiffOn ℝ ⊤ (highFreqBase t ξ) (Set.Iio (1 / 4)) :=
    (contDiffOn_const.mul contDiffOn_highFreqPsi).exp
  rw [show (fun b ↦ w b * highFreqBase t ξ b) = w * highFreqBase t ξ from rfl,
    iteratedDeriv_mul ((hw.contDiffAt (isOpen_Iio.mem_nhds (by norm_num))).of_le (by simp))
      ((hbase_cd.contDiffAt (isOpen_Iio.mem_nhds (by norm_num))).of_le (by simp))]
  simp only [hbase]; simp_rw [mul_left_comm _ (Real.exp _), ← Finset.mul_sum]
  rw [show (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * iteratedDeriv m w 0 *
      (Pbase (j - m)).eval (t / ‖ξ‖ ^ 2)) = P.eval (t / ‖ξ‖ ^ 2) by
      rw [show P.eval (t / ‖ξ‖ ^ 2) = _ from sum_poly_eval _ _ _]; simp,
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self j)), Finset.sum_range_succ,
    add_comm, hlead, show w 0 * (-1 : ℝ) ^ j * (t / ‖ξ‖ ^ 2) ^ j = w 0 * (-(t / ‖ξ‖ ^ 2)) ^ j by
      rw [mul_assoc, ← mul_pow]; ring]

/-- Leading-term decomposition of `highFreqTerm₀` in powers of `t / ‖ξ‖²`
(Remark 4.2(2)). -/
theorem highFreqTerm₀_eq_leading_add (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      highFreqTerm₀ j t ξ = (1 / 2) * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * j))⁻¹ *
        ((Nat.factorial j : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ j +
          ∑ p ∈ Finset.range j, c p * (t / ‖ξ‖ ^ 2) ^ p) := by
  obtain ⟨c₀, hc₀⟩ := iteratedDeriv_mul_highFreqBase_eq (n := n)
    (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Iio (1 / 4))) j
  refine ⟨fun p ↦ 2 * (Nat.factorial j : ℝ)⁻¹ * c₀ p, fun t {ξ} hξ ↦ ?_⟩
  rw [highFreqTerm₀_def, show highFreqAux₀ t ξ = fun b ↦ (1 / 2 : ℝ) * highFreqBase t ξ b from
    funext (highFreqAux₀_of_ne t hξ), hc₀ t ξ,
    show ∑ p ∈ Finset.range j, (2 * (Nat.factorial j : ℝ)⁻¹ * c₀ p) * (t / ‖ξ‖ ^ 2) ^ p =
      2 * (Nat.factorial j : ℝ)⁻¹ * ∑ p ∈ Finset.range j, c₀ p * (t / ‖ξ‖ ^ 2) ^ p by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Leading-term decomposition of `highFreqTerm₁` in powers of `t / ‖ξ‖²`
(Remark 4.2(2)). -/
theorem highFreqTerm₁_eq_leading_add (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      highFreqTerm₁ j t ξ = Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * j + 4))⁻¹ *
        ((Nat.factorial j : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ j +
          ∑ p ∈ Finset.range j, c p * (t / ‖ξ‖ ^ 2) ^ p) := by
  let w : ℝ → ℝ := fun b ↦ (Real.sqrt (1 - 4 * b))⁻¹
  have hw : ContDiffOn ℝ ⊤ w (Set.Iio (1 / 4)) := ((contDiffOn_const.sub
    (contDiffOn_const.mul contDiffOn_id)).sqrt fun _ hb ↦ (one_sub_four_mul_pos hb).ne').inv
      fun _ hb ↦ (Real.sqrt_pos.mpr (one_sub_four_mul_pos hb)).ne'
  obtain ⟨c₁, hc₁⟩ := iteratedDeriv_mul_highFreqBase_eq (n := n) hw j
  refine ⟨fun p ↦ (Nat.factorial j : ℝ)⁻¹ * c₁ p, fun t {ξ} hξ ↦ ?_⟩
  have hsum : ∑ p ∈ Finset.range j, ((Nat.factorial j : ℝ)⁻¹ * c₁ p) * (t / ‖ξ‖ ^ 2) ^ p =
      (Nat.factorial j : ℝ)⁻¹ * ∑ p ∈ Finset.range j, c₁ p * (t / ‖ξ‖ ^ 2) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpow : (‖ξ‖ ^ 4)⁻¹ * (‖ξ‖ ^ (6 * j))⁻¹ = (‖ξ‖ ^ (6 * j + 4))⁻¹ := by
    rw [← mul_inv, pow_add, mul_comm (‖ξ‖ ^ (6 * j))]
  rw [highFreqTerm₁_def, show highFreqAux₁ t ξ = fun b ↦ (‖ξ‖ ^ 4)⁻¹ * (w b * highFreqBase t ξ b)
      from funext fun b ↦ by rw [highFreqAux₁_of_ne t hξ, highFreqBase]; ring,
    iteratedDeriv_const_mul_field, hc₁ t ξ, show w 0 = 1 by simp [w], one_mul, hsum]
  calc (Nat.factorial j : ℝ)⁻¹ * ((‖ξ‖ ^ 4)⁻¹ * (Real.exp (-(t / ‖ξ‖ ^ 2)) *
          ((-(t / ‖ξ‖ ^ 2)) ^ j + ∑ p ∈ Finset.range j, c₁ p * (t / ‖ξ‖ ^ 2) ^ p))) *
        (‖ξ‖ ^ (6 * j))⁻¹
      = Real.exp (-(t / ‖ξ‖ ^ 2)) * ((‖ξ‖ ^ 4)⁻¹ * (‖ξ‖ ^ (6 * j))⁻¹) *
          ((Nat.factorial j : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ j +
            (Nat.factorial j : ℝ)⁻¹ * ∑ p ∈ Finset.range j, c₁ p * (t / ‖ξ‖ ^ 2) ^ p) := by ring
    _ = _ := by rw [hpow]

/-- Leading-term decomposition of `highFreqProfileD (2 * k')` (Remark 4.2(2)). -/
theorem highFreqProfileD_even_eq_leading_add (k' : ℕ) :
    ∃ c : ℕ → ℝ, ∀ (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
      {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      highFreqProfileD (2 * k') u₀hat u₁hat t ξ =
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * k'))⁻¹ *
          ((Nat.factorial k' : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ k' +
            ∑ p ∈ Finset.range k', c p * (t / ‖ξ‖ ^ 2) ^ p) : ℝ) : ℂ) * u₀hat ξ := by
  obtain ⟨c₀, hc₀⟩ := highFreqTerm₀_eq_leading_add (n := n) k'
  obtain ⟨c₁, hc₁⟩ := highFreqTerm₁_eq_leading_add (n := n) k'
  refine ⟨fun p ↦ (c₀ p + c₁ p) / 2, fun u₀hat u₁hat t {ξ} hξ ↦ ?_⟩
  have hpow : ‖ξ‖ ^ 4 * (‖ξ‖ ^ (6 * k' + 4))⁻¹ = (‖ξ‖ ^ (6 * k'))⁻¹ := by
    rw [pow_add, mul_inv, mul_comm (‖ξ‖ ^ (6 * k'))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 4 (norm_ne_zero_iff.mpr hξ)), one_mul]
  rw [highFreqProfileD_even, hc₀ t hξ, hc₁ t hξ]; congr 1; apply congrArg ((↑) : ℝ → ℂ)
  rw [show ‖ξ‖ ^ 4 / 2 * (Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * k' + 4))⁻¹ *
      ((Nat.factorial k' : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ k' +
        ∑ p ∈ Finset.range k', c₁ p * (t / ‖ξ‖ ^ 2) ^ p)) =
      1 / 2 * Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ 4 * (‖ξ‖ ^ (6 * k' + 4))⁻¹) *
      ((Nat.factorial k' : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ k' +
        ∑ p ∈ Finset.range k', c₁ p * (t / ‖ξ‖ ^ 2) ^ p) by ring, hpow,
    show ∑ p ∈ Finset.range k', ((c₀ p + c₁ p) / 2) * (t / ‖ξ‖ ^ 2) ^ p =
      (∑ p ∈ Finset.range k', c₀ p * (t / ‖ξ‖ ^ 2) ^ p +
        ∑ p ∈ Finset.range k', c₁ p * (t / ‖ξ‖ ^ 2) ^ p) / 2 by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Leading-term decomposition of `highFreqProfileD (2 * k' + 1)` (Remark 4.2(2)). -/
theorem highFreqProfileD_odd_eq_leading_add (k' : ℕ) :
    ∃ c : ℕ → ℝ, ∀ (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
      {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
      highFreqProfileD (2 * k' + 1) u₀hat u₁hat t ξ =
        ((Real.exp (-(t / ‖ξ‖ ^ 2)) * (‖ξ‖ ^ (6 * k' + 4))⁻¹ *
          ((Nat.factorial k' : ℝ)⁻¹ * (-(t / ‖ξ‖ ^ 2)) ^ k' +
            ∑ p ∈ Finset.range k', c p * (t / ‖ξ‖ ^ 2) ^ p) : ℝ) : ℂ) * u₁hat ξ := by
  obtain ⟨c₁, hc₁⟩ := highFreqTerm₁_eq_leading_add (n := n) k'
  exact ⟨c₁, fun u₀hat u₁hat t {ξ} hξ ↦ by rw [highFreqProfileD_odd, hc₁ t hξ]⟩

private lemma exists_highFreqProfileD_ne_zero_aux {k' : ℕ} {val : ℝ → ℂ} {c : ℕ → ℝ}
    {r r' : ℝ} {u : ℂ} (hr : r ≠ 0) (hr' : r' ≠ 0) (hu : u ≠ 0)
    (hval : ∀ t : ℝ, val t = ((Real.exp (-(t / r ^ 2)) * r' * ((Nat.factorial k' : ℝ)⁻¹ *
      (-(t / r ^ 2)) ^ k' + ∑ p ∈ Finset.range k', c p * (t / r ^ 2) ^ p) : ℝ) : ℂ) * u) :
    ∃ t ≥ 0, val t ≠ 0 := by
  obtain ⟨P, hdeg, hlead, hP⟩ := poly_of_leading_add k' ((Nat.factorial k' : ℝ)⁻¹ * (-1 : ℝ) ^ k') c
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have := congrArg (fun q : Polynomial ℝ ↦ q.coeff k') h0
    rw [hlead, Polynomial.coeff_zero] at this
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (pow_ne_zero k' (by norm_num)) this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.eval (m : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    have hle := ((Finset.card_image_of_injective (Finset.range (k' + 1)) Nat.cast_injective).symm
      |>.trans_le ((Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_image, Finset.mem_range] at hx; obtain ⟨m, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]; exact h m).trans
        (Multiset.toFinset_card_le _))).trans ((Polynomial.card_roots' P).trans hdeg)
    rw [Finset.card_range] at hle; omega
  rw [hP, mul_assoc, ← mul_pow, show (-1 : ℝ) * (m : ℝ) = -(m : ℝ) by ring] at hm
  refine ⟨(m : ℝ) * r ^ 2, mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
  rw [hval ((m : ℝ) * r ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hr)]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (Real.exp_pos _).ne' hr') hm)) hu

/-- Nonvanishing of `highFreqProfileD (2 * k')` (Remark 4.2(2)). -/
theorem exists_highFreqProfileD_ne_zero_of_even (k' : ℕ)
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ≠ 0) (hu₀ : u₀hat ξ ≠ 0) :
    ∃ t ≥ 0, highFreqProfileD (2 * k') u₀hat u₁hat t ξ ≠ 0 := by
  obtain ⟨c, hc⟩ := highFreqProfileD_even_eq_leading_add (n := n) k'
  exact exists_highFreqProfileD_ne_zero_aux (norm_ne_zero_iff.mpr hξ)
    (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ))) hu₀ fun t ↦ hc u₀hat u₁hat t hξ

/-- Nonvanishing of `highFreqProfileD (2 * k' + 1)` (Remark 4.2(2)). -/
theorem exists_highFreqProfileD_ne_zero_of_odd (k' : ℕ)
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ≠ 0) (hu₁ : u₁hat ξ ≠ 0) :
    ∃ t ≥ 0, highFreqProfileD (2 * k' + 1) u₀hat u₁hat t ξ ≠ 0 := by
  obtain ⟨c, hc⟩ := highFreqProfileD_odd_eq_leading_add (n := n) k'
  exact exists_highFreqProfileD_ne_zero_aux (norm_ne_zero_iff.mpr hξ)
    (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ))) hu₁ fun t ↦ hc u₀hat u₁hat t hξ

end HighFrequencyAux

end Papers.arxiv_1907_09299
