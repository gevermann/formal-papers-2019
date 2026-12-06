module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New integral
   transform: Shehu transform a generalization of Sumudu and Laplace transform for solving
   differential equations", arXiv:1904.11370 (v1), https://arxiv.org/abs/1904.11370v1, DOI:
   https://doi.org/10.28924/2291-8639-17-2019-167. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_11370.ElementaryTransforms

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Appendix Table 1: Elementary Shehu Transform Entries

Closed-form Shehu transforms for the remaining elementary entries in Appendix Table 1 of
`arXiv:1904.11370v1` (Rows 9–10, 13–21, and 25–30), complementing Section 3 Properties 3–18
in `Papers/arxiv_1904_11370/ElementaryTransforms.lean`.

## Main declarations

* `Papers.arxiv_1904_11370.shehuTransform_cos_one`, `shehuTransform_sin_one`: Table 1 Rows
  9–10.
* `Papers.arxiv_1904_11370.shehuTransform_exp_mul_cosh`, `shehuTransform_exp_mul_sinh_div`:
  Table 1 Rows 13–14.
* `Papers.arxiv_1904_11370.shehuTransform_mul_sin_div`, `shehuTransform_mul_cos`,
  `shehuTransform_sin_add_mul_cos_div`, `shehuTransform_cos_sub_half_mul_sin`,
  `shehuTransform_sin_sub_mul_cos_div`: Table 1 Rows 15–19.
* `Papers.arxiv_1904_11370.shehuTransform_mul_sinh_add_cosh`, `shehuTransform_mul_sinh_div`:
  Table 1 Rows 20–21.
* `Papers.arxiv_1904_11370.shehuTransform_table1_row25`, `shehuTransform_table1_row26`,
  `shehuTransform_table1_row27`, `shehuTransform_sq_mul_sin_div`, `shehuTransform_sq_mul_cos_div`,
  `shehuTransform_cube_mul_sin_div`: Table 1 Rows 25–30.

## Source correspondence

Formalizes Appendix Table 1 Rows 9–10, 13–21, and 25–30 (`Template.tex` lines 1342–1363) of
`arXiv:1904.11370v1`.

## Formalization Notes

Repairs Table 1 Rows 16 and 30 (`Template.tex:1349, 1363`), with compiling counterexamples in
`Papers/arxiv_1904_11370/Errata.lean` and notes in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_11370

open MeasureTheory Set

private lemma shehuTransform_div_const_aux (v : ℝ → ℝ) (c s u : ℝ) :
    shehuTransform (fun t : ℝ ↦ v t / c) s u = shehuTransform v s u / c := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma shehuTransform_linear_two {v w : ℝ → ℝ} {a b s u : ℝ}
    (hv : ShehuIntegrable v s u) (hw : ShehuIntegrable w s u) :
    shehuTransform (fun t : ℝ ↦ a * v t + b * w t) s u =
      a * shehuTransform v s u + b * shehuTransform w s u := by
  have hiv := (shehuIntegrable_iff.mp hv).const_mul a
  have hiw := (shehuIntegrable_iff.mp hw).const_mul b
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, shehuTransform_eq_integral,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hiv hiw]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma shehuTransform_linear_three {v₁ v₂ v₃ : ℝ → ℝ} {a b c s u : ℝ}
    (h₁ : ShehuIntegrable v₁ s u) (h₂ : ShehuIntegrable v₂ s u) (h₃ : ShehuIntegrable v₃ s u) :
    shehuTransform (fun t : ℝ ↦ a * v₁ t + b * v₂ t + c * v₃ t) s u =
      a * shehuTransform v₁ s u + b * shehuTransform v₂ s u + c * shehuTransform v₃ s u := by
  have hi₁ := (shehuIntegrable_iff.mp h₁).const_mul a
  have hi₂ := (shehuIntegrable_iff.mp h₂).const_mul b
  have hi₃ := (shehuIntegrable_iff.mp h₃).const_mul c
  have hi₁₂ : IntegrableOn
      (fun t : ℝ ↦ a * (Real.exp (-s * t / u) * v₁ t) + b * (Real.exp (-s * t / u) * v₂ t))
      (Ioi 0) := hi₁.add hi₂
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, shehuTransform_eq_integral,
    shehuTransform_eq_integral, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi₁ hi₂, ← integral_add hi₁₂ hi₃]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma complex_inv_pow_two_parts {p : ℝ} (hp : 0 < p) (α : ℝ) :
    ((1 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 2).re =
      (p ^ 2 - α ^ 2) / (p ^ 2 + α ^ 2) ^ 2 ∧
    ((1 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 2).im =
      (2 * p * α) / (p ^ 2 + α ^ 2) ^ 2 := by
  have hden : (p ^ 2 + α ^ 2) ^ 2 ≠ 0 := by positivity
  have hz : (p : ℂ) - Complex.I * (α : ℂ) ≠ 0 := by
    intro hc; have hre := congr_arg Complex.re hc; simp at hre; linarith
  have hrat : (1 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 2 =
      (((p ^ 2 - α ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * p * α : ℝ) : ℂ)) /
        (((p ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hpow : (((p ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
    field_simp [hz, hpow]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hrat]
  exact ⟨by rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, add_zero],
    by rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
      Complex.ofReal_re, zero_add]⟩

private lemma complex_two_div_pow_three_parts {p : ℝ} (hp : 0 < p) (α : ℝ) :
    ((2 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 3).re =
      2 * (p ^ 3 - 3 * α ^ 2 * p) / (p ^ 2 + α ^ 2) ^ 3 ∧
    ((2 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 3).im =
      2 * α * (3 * p ^ 2 - α ^ 2) / (p ^ 2 + α ^ 2) ^ 3 := by
  have hden : (p ^ 2 + α ^ 2) ^ 3 ≠ 0 := by positivity
  have hz : (p : ℂ) - Complex.I * (α : ℂ) ≠ 0 := by
    intro hc; have hre := congr_arg Complex.re hc; simp at hre; linarith
  have hrat : (2 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 3 =
      (((2 * (p ^ 3 - 3 * α ^ 2 * p) : ℝ) : ℂ) +
        Complex.I * ((2 * α * (3 * p ^ 2 - α ^ 2) : ℝ) : ℂ)) /
        (((p ^ 2 + α ^ 2) ^ 3 : ℝ) : ℂ) := by
    have hpow : (((p ^ 2 + α ^ 2) ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
    field_simp [hz, hpow]
    push_cast
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_three]
    ring
  rw [hrat]
  exact ⟨by rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, add_zero],
    by rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
      Complex.ofReal_re, zero_add]⟩

private lemma complex_six_div_pow_four_im {p : ℝ} (hp : 0 < p) (α : ℝ) :
    ((6 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 4).im =
      24 * α * p * (p ^ 2 - α ^ 2) / (p ^ 2 + α ^ 2) ^ 4 := by
  have hden : (p ^ 2 + α ^ 2) ^ 4 ≠ 0 := by positivity
  have hz : (p : ℂ) - Complex.I * (α : ℂ) ≠ 0 := by
    intro hc; have hre := congr_arg Complex.re hc; simp at hre; linarith
  have hrat : (6 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) ^ 4 =
      (((6 * (p ^ 4 - 6 * p ^ 2 * α ^ 2 + α ^ 4) : ℝ) : ℂ) +
        Complex.I * ((24 * α * p * (p ^ 2 - α ^ 2) : ℝ) : ℂ)) /
        (((p ^ 2 + α ^ 2) ^ 4 : ℝ) : ℂ) := by
    have hpow : (((p ^ 2 + α ^ 2) ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
    field_simp [hz, hpow]
    push_cast
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    ring
  rw [hrat, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
    Complex.ofReal_re, zero_add]

private lemma shehuTransform_mul_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ t * Real.sin (α * t)) s u =
      2 * α * u ^ 3 * s / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  have h := shehuTransform_pow_mul_exp_sin_im hu (β := 0) (by simpa using hs) α 1
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one, sub_zero, Nat.factorial_one,
    Nat.cast_one] at h
  rw [h, (complex_inv_pow_two_parts (div_pos hs hu) α).2]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hden]

private lemma shehuTransform_sq_mul_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (α * t)) s u =
      2 * α * u ^ 4 * (3 * s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  have h := shehuTransform_pow_mul_exp_sin_im hu (β := 0) (by simpa using hs) α 2
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero, Nat.factorial_two, Nat.cast_ofNat] at h
  rw [h, (complex_two_div_pow_three_parts (div_pos hs hu) α).2]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hden]

private lemma shehuTransform_sq_mul_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ t ^ 2 * Real.cos (α * t)) s u =
      2 * u ^ 3 * (s ^ 3 - 3 * α ^ 2 * u ^ 2 * s) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  have h := shehuTransform_pow_mul_exp_cos_re hu (β := 0) (by simpa using hs) α 2
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero, Nat.factorial_two, Nat.cast_ofNat] at h
  rw [h, (complex_two_div_pow_three_parts (div_pos hs hu) α).1]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hden]

/-! ### Appendix Table 1: Elementary transform entries -/

/-- Table 1 Row 9: $\mathbb{S}[\cos(t)](s, u) = u s / (s^2 + u^2)$ for $s > 0$, $u > 0$. -/
theorem shehuTransform_cos_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    shehuTransform (fun t : ℝ ↦ Real.cos t) s u = u * s / (s ^ 2 + u ^ 2) := by
  simpa using shehuTransform_cos hs hu 1

/-- Table 1 Row 10: $\mathbb{S}[\sin(t)](s, u) = u^2 / (s^2 + u^2)$ for $s > 0$, $u > 0$. -/
theorem shehuTransform_sin_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    shehuTransform (fun t : ℝ ↦ Real.sin t) s u = u ^ 2 / (s ^ 2 + u ^ 2) := by
  simpa using shehuTransform_sin hs hu 1

/-- Table 1 Row 13: Shehu transform of $t \mapsto e^{\beta t} \cosh(\alpha t)$ for $u > 0$,
$(\beta + |\alpha|) u < s$. -/
theorem shehuTransform_exp_mul_cosh {s u α β : ℝ} (hu : 0 < u) (hsu : (β + |α|) * u < s) :
    shehuTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.cosh (α * t)) s u =
      u * (s - β * u) / ((s - β * u) ^ 2 - α ^ 2 * u ^ 2) := by
  have h := shehuTransform_cosh (s := s - β * u) hu (by linarith)
  rw [shehuTransform_eq_integral] at h ⊢
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : Real.exp (-(s - β * u) * t / u) = Real.exp (-s * t / u) * Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; field_simp [hu.ne']; ring
  rw [hexp]; ring

/-- Table 1 Row 14: Shehu transform of $t \mapsto e^{\beta t} \sinh(\alpha t) / \alpha$ for
$u > 0$, $(\beta + |\alpha|) u < s$, $\alpha \neq 0$. -/
theorem shehuTransform_exp_mul_sinh_div {s u α β : ℝ} (hu : 0 < u) (hsu : (β + |α|) * u < s)
    (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.sinh (α * t) / α) s u =
      u ^ 2 / ((s - β * u) ^ 2 - α ^ 2 * u ^ 2) := by
  have h := shehuTransform_sinh_div (s := s - β * u) hu (by linarith) hα
  rw [shehuTransform_eq_integral] at h ⊢
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : Real.exp (-(s - β * u) * t / u) = Real.exp (-s * t / u) * Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; field_simp [hu.ne']; ring
  rw [hexp]; ring

/-- Table 1 Row 15: Shehu transform of $t \mapsto t \sin(\alpha t) / (2\alpha)$ for $s > 0$,
$u > 0$, $\alpha \neq 0$. -/
theorem shehuTransform_mul_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ t * Real.sin (α * t) / (2 * α)) s u =
      u ^ 3 * s / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  rw [shehuTransform_div_const_aux, shehuTransform_mul_sin hs hu α]
  field_simp [hα]

/-- Table 1 Row 16 (repaired): Shehu transform of $t \mapsto t \cos(\alpha t)$ for $s > 0$,
$u > 0$ (the numerator is $u^2 (s^2 - \alpha^2 u^2)$, without squaring $s^2 - \alpha^2 u^2$). -/
theorem shehuTransform_mul_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ t * Real.cos (α * t)) s u =
      u ^ 2 * (s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  have h := shehuTransform_pow_mul_exp_cos_re hu (β := 0) (by simpa using hs) α 1
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one, sub_zero, Nat.factorial_one,
    Nat.cast_one] at h
  rw [h, (complex_inv_pow_two_parts (div_pos hs hu) α).1]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hden]

/-- Table 1 Row 17: Shehu transform of
$t \mapsto (\sin(\alpha t) + \alpha t \cos(\alpha t)) / (2\alpha)$ for $s > 0$, $u > 0$,
$\alpha \neq 0$. -/
theorem shehuTransform_sin_add_mul_cos_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ (Real.sin (α * t) + α * t * Real.cos (α * t)) / (2 * α)) s u =
      u ^ 2 * s ^ 2 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  have hlin := shehuTransform_linear_two (a := 1) (b := α)
    (shehuIntegrable_sin hs hu α) (by simpa using shehuIntegrable_pow_mul_cos hs hu α 1)
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦ Real.sin (α * t) + α * t * Real.cos (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ 1 * Real.sin (α * t) + α * (t * Real.cos (α * t))) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, hlin, shehuTransform_sin hs hu α, shehuTransform_mul_cos hs hu α]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hα, hden]
  ring

/-- Table 1 Row 18: Shehu transform of
$t \mapsto \cos(\alpha t) - \alpha t \sin(\alpha t) / 2$ for $s > 0$, $u > 0$. -/
theorem shehuTransform_cos_sub_half_mul_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.cos (α * t) - α * t * Real.sin (α * t) / 2) s u =
      u * s ^ 3 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  have hlin := shehuTransform_linear_two (a := 1) (b := -(α / 2))
    (shehuIntegrable_cos hs hu α) (by simpa using shehuIntegrable_pow_mul_sin hs hu α 1)
  have hcongr : shehuTransform (fun t : ℝ ↦ Real.cos (α * t) - α * t * Real.sin (α * t) / 2) s u =
      shehuTransform (fun t : ℝ ↦ 1 * Real.cos (α * t) + (-(α / 2)) * (t * Real.sin (α * t)))
        s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, hlin, shehuTransform_cos hs hu α, shehuTransform_mul_sin hs hu α]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Table 1 Row 19: Shehu transform of
$t \mapsto (\sin(\alpha t) - \alpha t \cos(\alpha t)) / (2\alpha^3)$ for $s > 0$, $u > 0$,
$\alpha \neq 0$. -/
theorem shehuTransform_sin_sub_mul_cos_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ (Real.sin (α * t) - α * t * Real.cos (α * t)) / (2 * α ^ 3)) s u =
      u ^ 4 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 2 := by
  have hlin := shehuTransform_linear_two (a := 1) (b := -α)
    (shehuIntegrable_sin hs hu α) (by simpa using shehuIntegrable_pow_mul_cos hs hu α 1)
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦ Real.sin (α * t) - α * t * Real.cos (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ 1 * Real.sin (α * t) + (-α) * (t * Real.cos (α * t))) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, hlin, shehuTransform_sin hs hu α, shehuTransform_mul_cos hs hu α]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hα, hden]
  ring

/-- Table 1 Row 20: Shehu transform of $t \mapsto t\sinh(\alpha t) + t\cosh(\alpha t)$ for
$u > 0$, $\alpha u < s$. -/
theorem shehuTransform_mul_sinh_add_cosh {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) :
    shehuTransform (fun t : ℝ ↦ t * Real.sinh (α * t) + t * Real.cosh (α * t)) s u =
      u ^ 2 / (s - α * u) ^ 2 := by
  rw [← shehuTransform_mul_exp hu hsu]
  refine shehuTransform_congr fun t _ ↦ ?_
  rw [Real.sinh_eq, Real.cosh_eq]; ring

/-- Table 1 Row 21: Shehu transform of $t \mapsto t \sinh(\alpha t) / (2\alpha)$ for $u > 0$,
$|\alpha| u < s$, $\alpha \neq 0$. -/
theorem shehuTransform_mul_sinh_div {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ t * Real.sinh (α * t) / (2 * α)) s u =
      u ^ 3 * s / (s ^ 2 - α ^ 2 * u ^ 2) ^ 2 := by
  have h1 : α * u < s := (mul_le_mul_of_nonneg_right (le_abs_self α) hu.le).trans_lt hsu
  have h2 : (-α) * u < s := (mul_le_mul_of_nonneg_right (neg_le_abs α) hu.le).trans_lt hsu
  have hi1 : ShehuIntegrable (fun t : ℝ ↦ t * Real.exp (α * t)) s u := by
    simpa only [pow_one] using shehuIntegrable_pow_mul_exp hu h1 1
  have hi2 : ShehuIntegrable (fun t : ℝ ↦ t * Real.exp ((-α) * t)) s u := by
    simpa only [pow_one] using shehuIntegrable_pow_mul_exp hu h2 1
  have hlin := shehuTransform_linear_two (a := (1 : ℝ)) (b := (-1 : ℝ)) hi1 hi2
  have hcongr : shehuTransform (fun t : ℝ ↦ t * Real.sinh (α * t) / (2 * α)) s u =
      shehuTransform (fun t : ℝ ↦
        (1 * (t * Real.exp (α * t)) + (-1) * (t * Real.exp ((-α) * t))) / (4 * α)) s u :=
    shehuTransform_congr fun t _ ↦ by rw [Real.sinh_eq]; simp only [neg_mul]; ring
  rw [hcongr, shehuTransform_div_const_aux, hlin, shehuTransform_mul_exp hu h1,
    shehuTransform_mul_exp hu h2]
  have hd1 : s - α * u ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hd2 : s + α * u ≠ 0 := by linarith
  have hd3 : (s ^ 2 - α ^ 2 * u ^ 2) ^ 2 ≠ 0 := by
    have : s ^ 2 - α ^ 2 * u ^ 2 = (s - α * u) * (s + α * u) := by ring
    rw [this]; exact pow_ne_zero 2 (mul_ne_zero hd1 hd2)
  have h4α : 4 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  simp only [neg_mul, sub_neg_eq_add]
  rw [div_eq_div_iff h4α hd3]
  have hsq : (s ^ 2 - α ^ 2 * u ^ 2) ^ 2 = (s - α * u) ^ 2 * (s + α * u) ^ 2 := by ring
  rw [hsq]
  have ha : u ^ 2 / (s - α * u) ^ 2 * ((s - α * u) ^ 2 * (s + α * u) ^ 2) =
      u ^ 2 * (s + α * u) ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hd1)]
  have hb : u ^ 2 / (s + α * u) ^ 2 * ((s - α * u) ^ 2 * (s + α * u) ^ 2) =
      u ^ 2 * (s - α * u) ^ 2 := by
    rw [mul_comm ((s - α * u) ^ 2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hd2)]
  linear_combination ha - hb

/-- Table 1 Row 28: Shehu transform of $t \mapsto t^2 \sin(\alpha t) / (2\alpha)$ for $s > 0$,
$u > 0$, $\alpha \neq 0$. -/
theorem shehuTransform_sq_mul_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (α * t) / (2 * α)) s u =
      u ^ 4 * (3 * s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [shehuTransform_div_const_aux, shehuTransform_sq_mul_sin hs hu α]
  field_simp [hα]

/-- Table 1 Row 29: Shehu transform of $t \mapsto t^2 \cos(\alpha t) / 2$ for $s > 0$, $u > 0$. -/
theorem shehuTransform_sq_mul_cos_div {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ t ^ 2 * Real.cos (α * t) / 2) s u =
      u ^ 3 * (s ^ 3 - 3 * α ^ 2 * u ^ 2 * s) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  rw [shehuTransform_div_const_aux, shehuTransform_sq_mul_cos hs hu α]
  ring

/-- Table 1 Row 25: Shehu transform of
$t \mapsto ((3 - \alpha^2 t^2)\sin(\alpha t) - 3\alpha t\cos(\alpha t)) / (8\alpha^5)$ for
$s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem shehuTransform_table1_row25 {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) - 3 * α * t * Real.cos (α * t)) / (8 * α ^ 5))
        s u =
      u ^ 6 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  have hlin := shehuTransform_linear_three (a := 3) (b := -(α ^ 2)) (c := -(3 * α))
    (shehuIntegrable_sin hs hu α) (shehuIntegrable_pow_mul_sin hs hu α 2)
    (by simpa using shehuIntegrable_pow_mul_cos hs hu α 1)
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦
        (3 - α ^ 2 * t ^ 2) * Real.sin (α * t) - 3 * α * t * Real.cos (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ 3 * Real.sin (α * t) + -(α ^ 2) * (t ^ 2 * Real.sin (α * t)) +
        -(3 * α) * (t * Real.cos (α * t))) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, hlin, shehuTransform_sin hs hu α, shehuTransform_sq_mul_sin hs hu α,
    shehuTransform_mul_cos hs hu α]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hα, hden]
  ring

/-- Table 1 Row 26: Shehu transform of
$t \mapsto ((3 - \alpha^2 t^2)\sin(\alpha t) + 5\alpha t\cos(\alpha t)) / (8\alpha)$ for
$s > 0$, $u > 0$, $\alpha \neq 0$. -/
theorem shehuTransform_table1_row26 {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform
        (fun t : ℝ ↦
          ((3 - α ^ 2 * t ^ 2) * Real.sin (α * t) + 5 * α * t * Real.cos (α * t)) / (8 * α))
        s u =
      u ^ 2 * s ^ 4 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  have hlin := shehuTransform_linear_three (a := 3) (b := -(α ^ 2)) (c := 5 * α)
    (shehuIntegrable_sin hs hu α) (shehuIntegrable_pow_mul_sin hs hu α 2)
    (by simpa using shehuIntegrable_pow_mul_cos hs hu α 1)
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦
        (3 - α ^ 2 * t ^ 2) * Real.sin (α * t) + 5 * α * t * Real.cos (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ 3 * Real.sin (α * t) + -(α ^ 2) * (t ^ 2 * Real.sin (α * t)) +
        5 * α * (t * Real.cos (α * t))) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, hlin, shehuTransform_sin hs hu α, shehuTransform_sq_mul_sin hs hu α,
    shehuTransform_mul_cos hs hu α]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hα, hden]
  ring

/-- Table 1 Row 27: Shehu transform of
$t \mapsto ((8 - \alpha^2 t^2)\cos(\alpha t) - 7\alpha t\sin(\alpha t)) / 8$ for $s > 0$,
$u > 0$. -/
theorem shehuTransform_table1_row27 {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform
        (fun t : ℝ ↦
          ((8 - α ^ 2 * t ^ 2) * Real.cos (α * t) - 7 * α * t * Real.sin (α * t)) / 8)
        s u =
      u * s ^ 5 / (s ^ 2 + α ^ 2 * u ^ 2) ^ 3 := by
  have hlin := shehuTransform_linear_three (a := 8) (b := -(α ^ 2)) (c := -(7 * α))
    (shehuIntegrable_cos hs hu α) (shehuIntegrable_pow_mul_cos hs hu α 2)
    (by simpa using shehuIntegrable_pow_mul_sin hs hu α 1)
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦
        (8 - α ^ 2 * t ^ 2) * Real.cos (α * t) - 7 * α * t * Real.sin (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ 8 * Real.cos (α * t) + -(α ^ 2) * (t ^ 2 * Real.cos (α * t)) +
        -(7 * α) * (t * Real.sin (α * t))) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, hlin, shehuTransform_cos hs hu α, shehuTransform_sq_mul_cos hs hu α,
    shehuTransform_mul_sin hs hu α]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Table 1 Row 30 (repaired): Shehu transform of $t \mapsto t^3 \sin(\alpha t) / (24\alpha)$
for $s > 0$, $u > 0$, $\alpha \neq 0$ (the numerator factor is $s^2 - \alpha^2 u^2$, not
$(s - \alpha u)^2$). -/
theorem shehuTransform_cube_mul_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (α * t) / (24 * α)) s u =
      s * u ^ 5 * (s ^ 2 - α ^ 2 * u ^ 2) / (s ^ 2 + α ^ 2 * u ^ 2) ^ 4 := by
  have h := shehuTransform_pow_mul_exp_sin_im hu (β := 0) (by simpa using hs) α 3
  have h3 : (3 : ℕ).factorial = 6 := by decide
  rw [h3] at h
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero, Nat.cast_ofNat] at h
  rw [complex_six_div_pow_four_im (div_pos hs hu) α] at h
  rw [shehuTransform_div_const_aux, h]
  have hden : s ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hα, hden]

end Papers.arxiv_1904_11370

end
