module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa H. El-Qadeem, Mohamed A. Mamon, "Upper
   bound of second Hankel determinant of subclass of bi-univalent functions defined by
   subordination", arXiv:1908.07350v1, https://arxiv.org/abs/1908.07350. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_07350.Defs

import Papers.arxiv_1908_07350.MainTheorem
import Papers.arxiv_1908_07350.SchwarzLemmas

/-!
# Special Subclass Corollaries and Non-Vacuity Witnesses for `arXiv:1908.07350v1`

This module formalizes Corollaries 3.1–3.7 (`main.tex:493-545`) of Section 3, covering the
specialized subclasses from Remark 1 (Corollaries 3.1–3.6), the consistent-parameter statement and
parameter-typo check for Corollary 3.7, and concrete nonzero-Hankel non-vacuity witnesses via
`negLogScaled (1 / 2)`.

## Main declarations

- `corollary_1`, `corollary_1_eq`: Corollary 3.1 (`IsClassRSigma lam φ f`).
- `corollary_2`: Corollary 3.2 (`IsClassBSigmaPower α lam f`).
- `corollary_3`: Corollary 3.3 (`IsClassHSigmaPower α β f`).
- `corollary_4`: Corollary 3.4 (`IsClassNSigmaPower α f`).
- `corollary_5`: Corollary 3.5 (`IsClassNSigmaThree α lam δ f`).
- `corollary_6`: Corollary 3.6 (`IsClassHSigmaOrder α δ f`).
- `not_corollary_7_mismatched_var`: witness verifying that treating `α` as independent of `β` in
  the printed variable-typo form of Corollary 3.7 (`main.tex:540-545`) does not hold in general.
- `corollary_7`: intended Corollary 3.7 (`IsClassNSigmaOrder β f`) with consistent `β`.
- `negLogScaled_half_witnesses`: nontrivial nonzero-Hankel (`1 / 1152`) witness inhabiting
  every Section 2 and Section 3 class simultaneously.

## Source correspondence

- `main.tex` lines 490–553 (Corollaries 3.1–3.7, Remark 2).

## Formalization notes

- Corollary 3.7 (`main.tex:540-545`) contains a one-letter variable typo writing `f ∈ N_σ(β)` in
  the hypothesis and `α` in the upper bound; `corollary_7` proves the intended bound with `β`
  throughout, while `not_corollary_7_mismatched_var` confirms that an independent `α` fails in
  general (see `README.md`).
- In Corollaries 3.3 (`main.tex:512`) and 3.6 (`main.tex:535`), the terms `α³/(4(1+β)⁴)` and
  `(1-α)²/(2(1+δ)²)` differ from direct substitution into Theorem 2.1, yet both printed
  inequalities hold literally when derived from `norm_hankelTwoTwo_le_schur`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_07350

/-! ### Corollaries 3.1–3.6 -/

/-- Corollary 3.1 (`main.tex:493-499`) with explicit real coefficients `B₁, B₂, B₃` of
the standing target symbol `φ ∈ IsSymmetricCaratheodorySymbol`. -/
theorem corollary_1_eq {lam : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ) (hf : IsClassRSigma lam φ f)
    {B₁ B₂ B₃ : ℝ}
    (h1 : Complex.taylorCoeffZero φ 1 = (B₁ : ℂ))
    (h2 : Complex.taylorCoeffZero φ 2 = (B₂ : ℂ))
    (h3 : Complex.taylorCoeffZero φ 3 = (B₃ : ℂ)) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      B₁ * (‖(B₃ : ℂ) / (((1 + lam) * (1 + 3 * lam) : ℝ) : ℂ) -
            (B₁ : ℂ) ^ 3 / (((1 + lam) ^ 4 : ℝ) : ℂ)‖ +
          4 * B₁ / (1 + 2 * lam) ^ 2 +
          B₁ ^ 2 / ((1 + lam) ^ 2 * (1 + 2 * lam)) +
          (2 * B₁ + 4 * |B₂|) / ((1 + lam) * (1 + 3 * lam))) := by
  have hsub : IsBiUnivalentSubord 1 lam 0 φ f := isClassRSigma_iff.mp hf
  have hlam : 1 ≤ lam := (isBiUnivalentSubord_iff.mp hsub).2.1
  have hk1 : 1 + lam ≠ 0 := by linarith
  have hk2 : 1 + 2 * lam ≠ 0 := by linarith
  have hk3 : 1 + 3 * lam ≠ 0 := by linarith
  have hthm := theorem_1_eq hφ hsub h1 h2 h3
  rw [hankelP_def, hankelQ_def, hankelR_def] at hthm
  simp only [norm_one, one_pow, mul_one, mul_zero, add_zero] at hthm
  exact hthm.trans_eq (by field_simp [hk1, hk2, hk3]; ring)

/-- Corollary 3.1 (`main.tex:493-499`): upper bound on `‖Complex.taylorHankelDet f 2 2‖`
for `f ∈ IsClassRSigma lam φ` (`\mathcal{R}_\sigma(\lambda, \varphi)`). -/
theorem corollary_1 {lam : ℝ} {φ f : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ) (hf : IsClassRSigma lam φ f) :
    let B₁ : ℝ := (Complex.taylorCoeffZero φ 1).re
    let B₂ : ℝ := (Complex.taylorCoeffZero φ 2).re
    let B₃ : ℝ := (Complex.taylorCoeffZero φ 3).re
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      B₁ * (‖(B₃ : ℂ) / (((1 + lam) * (1 + 3 * lam) : ℝ) : ℂ) -
            (B₁ : ℂ) ^ 3 / (((1 + lam) ^ 4 : ℝ) : ℂ)‖ +
          4 * B₁ / (1 + 2 * lam) ^ 2 +
          B₁ ^ 2 / ((1 + lam) ^ 2 * (1 + 2 * lam)) +
          (2 * B₁ + 4 * |B₂|) / ((1 + lam) * (1 + 3 * lam))) := by
  have h1 : Complex.taylorCoeffZero φ 1 = ((Complex.taylorCoeffZero φ 1).re : ℂ) :=
    Complex.ext rfl (hφ.taylorCoeffZero_im_eq_zero 1)
  have h2 : Complex.taylorCoeffZero φ 2 = ((Complex.taylorCoeffZero φ 2).re : ℂ) :=
    Complex.ext rfl (hφ.taylorCoeffZero_im_eq_zero 2)
  have h3 : Complex.taylorCoeffZero φ 3 = ((Complex.taylorCoeffZero φ 3).re : ℂ) :=
    Complex.ext rfl (hφ.taylorCoeffZero_im_eq_zero 3)
  exact corollary_1_eq hφ hf h1 h2 h3

/-- Corollary 3.2 (`main.tex:501-507`): upper bound on `‖Complex.taylorHankelDet f 2 2‖`
for `f ∈ IsClassBSigmaPower α lam` (`\mathcal{B}_\Sigma(\alpha, \lambda)`). -/
theorem corollary_2 {α lam : ℝ} {f : ℂ → ℂ} (hf : IsClassBSigmaPower α lam f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      2 * α * (|(4 * α ^ 3 + 2 * α) / (3 * (1 + lam) * (1 + 3 * lam)) -
            8 * α ^ 3 / (1 + lam) ^ 4| +
          8 * α / (1 + 2 * lam) ^ 2 +
          4 * α ^ 2 / ((1 + lam) ^ 2 * (1 + 2 * lam)) +
          (4 * α + 8 * α ^ 2) / ((1 + lam) * (1 + 3 * lam))) := by
  obtain ⟨hα0, hα1, hsub⟩ := isClassBSigmaPower_iff.mp hf
  have hlam : 1 ≤ lam := (isBiUnivalentSubord_iff.mp hsub).2.1
  have hk1 : (1 + (lam : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + lam).ne'
  have hk3 : (1 + 3 * (lam : ℂ)) ≠ 0 := by
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + 3 * lam).ne'
  have hφ := isSymmetricCaratheodorySymbol_cayleyPowSymbol hα0 hα1
  obtain ⟨hB1, hB2, hB3⟩ := taylorCoeffZero_cayleyPowSymbol_one_two_three α
  have h1 : Complex.taylorCoeffZero (cayleyPowSymbol α) 1 = ((2 * α : ℝ) : ℂ) := by
    rw [hB1]
    push_cast
    ring
  have h2 : Complex.taylorCoeffZero (cayleyPowSymbol α) 2 = ((2 * α ^ 2 : ℝ) : ℂ) := by
    rw [hB2]
    push_cast
    ring
  have h3 : Complex.taylorCoeffZero (cayleyPowSymbol α) 3 =
      (((4 * α ^ 3 + 2 * α) / 3 : ℝ) : ℂ) := by
    rw [hB3]
    push_cast
    ring
  have hco1 := corollary_1_eq hφ (isClassRSigma_iff.mpr hsub) h1 h2 h3
  have hnorm :
      ‖(((4 * α ^ 3 + 2 * α) / 3 : ℝ) : ℂ) / (((1 + lam) * (1 + 3 * lam) : ℝ) : ℂ) -
          ((2 * α : ℝ) : ℂ) ^ 3 / (((1 + lam) ^ 4 : ℝ) : ℂ)‖ =
        |(4 * α ^ 3 + 2 * α) / (3 * (1 + lam) * (1 + 3 * lam)) -
          8 * α ^ 3 / (1 + lam) ^ 4| := by
    have heq :
        (((4 * α ^ 3 + 2 * α) / 3 : ℝ) : ℂ) / (((1 + lam) * (1 + 3 * lam) : ℝ) : ℂ) -
            ((2 * α : ℝ) : ℂ) ^ 3 / (((1 + lam) ^ 4 : ℝ) : ℂ) =
          (((4 * α ^ 3 + 2 * α) / (3 * (1 + lam) * (1 + 3 * lam)) -
            8 * α ^ 3 / (1 + lam) ^ 4 : ℝ) : ℂ) := by
      push_cast
      field_simp [hk1, hk3]
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, abs_of_nonneg (by positivity : 0 ≤ 2 * α ^ 2)] at hco1
  exact hco1.trans_eq (by ring)

/-- Corollary 3.3 (`main.tex:509-515`): upper bound on `‖Complex.taylorHankelDet f 2 2‖`
for `f ∈ IsClassHSigmaPower α β` (`\mathcal{H}_\Sigma(\alpha, \beta)`). Proved directly from
`norm_hankelTwoTwo_le_schur`. -/
theorem corollary_3 {α β : ℝ} {f : ℂ → ℂ} (hf : IsClassHSigmaPower α β f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      2 * α * (|(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) -
            α ^ 3 / (4 * (1 + β) ^ 4)| +
          8 * α / (9 * (1 + 2 * β) ^ 2) +
          α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β)) +
          (α + 2 * α ^ 2) / (2 * (1 + β) * (1 + 3 * β))) := by
  obtain ⟨hα0, hα1, hsub⟩ := isClassHSigmaPower_iff.mp hf
  have hβ0 : 0 ≤ β := (isBiUnivalentSubord_iff.mp hsub).2.2.1
  have hβ1_r : 1 + β ≠ 0 := by linarith
  have hβ2_r : 1 + 2 * β ≠ 0 := by linarith
  have hβ3_r : 1 + 3 * β ≠ 0 := by linarith
  have hβ1 : (1 + (β : ℂ)) ≠ 0 := by exact_mod_cast hβ1_r
  have hβ3 : (1 + 3 * (β : ℂ)) ≠ 0 := by exact_mod_cast hβ3_r
  have hφ := isSymmetricCaratheodorySymbol_cayleyPowSymbol hα0 hα1
  obtain ⟨hB1, hB2, hB3⟩ := taylorCoeffZero_cayleyPowSymbol_one_two_three α
  have h1 : Complex.taylorCoeffZero (cayleyPowSymbol α) 1 = ((2 * α : ℝ) : ℂ) := by
    rw [hB1]; push_cast; ring
  have h2 : Complex.taylorCoeffZero (cayleyPowSymbol α) 2 = ((2 * α ^ 2 : ℝ) : ℂ) := by
    rw [hB2]; push_cast; ring
  have h3 : Complex.taylorCoeffZero (cayleyPowSymbol α) 3 =
      (((4 * α ^ 3 + 2 * α) / 3 : ℝ) : ℂ) := by
    rw [hB3]; push_cast; ring
  obtain ⟨c, hc0, hc1, hle⟩ := norm_hankelTwoTwo_le_schur hsub hφ.differentiableOn
    (by linarith) h1 h2 h3
  rw [schurHankelBound_def] at hle
  have hnorm :
      ‖(((4 * α ^ 3 + 2 * α) / 3 : ℝ) : ℂ) /
            (((1 + 1 + 2 * β) * (1 + 3 * 1 + 12 * β) : ℝ) : ℂ) -
          ((2 * α : ℝ) : ℂ) ^ 3 * (1 : ℂ) ^ 2 / (((1 + 1 + 2 * β) ^ 4 : ℝ) : ℂ)‖ =
        |(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (2 * (1 + β) ^ 4)| := by
    have heq :
        (((4 * α ^ 3 + 2 * α) / 3 : ℝ) : ℂ) /
              (((1 + 1 + 2 * β) * (1 + 3 * 1 + 12 * β) : ℝ) : ℂ) -
            ((2 * α : ℝ) : ℂ) ^ 3 * (1 : ℂ) ^ 2 / (((1 + 1 + 2 * β) ^ 4 : ℝ) : ℂ) =
          (((2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) -
            α ^ 3 / (2 * (1 + β) ^ 4) : ℝ) : ℂ) := by
      push_cast
      rw [show (1 + 1 + 2 * (β : ℂ)) = 2 * (1 + (β : ℂ)) by ring,
        show (1 + 3 * 1 + 12 * (β : ℂ)) = 4 * (1 + 3 * (β : ℂ)) by ring]
      field_simp [hβ1, hβ3]
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  simp only [norm_one, one_pow, mul_one] at hnorm hle
  rw [hnorm, abs_of_nonneg (by positivity : 0 ≤ 2 * α ^ 2)] at hle
  have hs0 : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have hc4_le : c ^ 4 ≤ 1 := pow_le_one₀ hc0 hc1
  have hc1s_le : c * (1 - c ^ 2) ≤ 1 :=
    (mul_le_mul hc1 (by nlinarith only [hc0]) hs0 zero_le_one).trans_eq (mul_one 1)
  have hc2s_le : c ^ 2 * (1 - c ^ 2) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hc0 hc1) (by nlinarith only [hc0]) hs0 zero_le_one).trans_eq
      (mul_one 1)
  have hs2_le : (1 - c ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hs0 (by nlinarith only [hc0])
  have hterm1 :
      |(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (2 * (1 + β) ^ 4)| * c ^ 4 ≤
        |(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (4 * (1 + β) ^ 4)| +
          α / (4 * (1 + β) * (1 + 3 * β)) := by
    have htri :
        |(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (2 * (1 + β) ^ 4)| ≤
          |(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (4 * (1 + β) ^ 4)| +
            α ^ 3 / (4 * (1 + β) ^ 4) := by
      have hsplit :
          (2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (2 * (1 + β) ^ 4) =
            ((2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (4 * (1 + β) ^ 4)) +
              (-(α ^ 3 / (4 * (1 + β) ^ 4))) := by
        field_simp [hβ1_r, hβ3_r]
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_of_nonneg (div_nonneg (pow_nonneg hα0.le 3)
        (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 4)))]
    have hpow : α ^ 3 ≤ α := by
      have hsq : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
      calc α ^ 3 = α * α ^ 2 := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hsq hα0.le
        _ = α := mul_one α
    have hcub : 1 + 3 * β ≤ (1 + β) ^ 3 := by
      have hnn : 0 ≤ 3 * β ^ 2 + β ^ 3 := by positivity
      linarith [show (1 + β) ^ 3 = 1 + 3 * β + (3 * β ^ 2 + β ^ 3) by ring]
    have hfrac : α ^ 3 / (4 * (1 + β) ^ 4) ≤ α / (4 * (1 + β) * (1 + 3 * β)) := by
      rw [show 4 * (1 + β) ^ 4 = 4 * (1 + β) * (1 + β) ^ 3 by ring]
      refine div_le_div₀ hα0.le hpow (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hcub (by positivity)
    exact (mul_le_of_le_one_right (abs_nonneg _) hc4_le).trans (by linarith)
  have hterm2 :
      2 * α * c * (1 - c ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β)) ≤
        α / (4 * (1 + β) * (1 + 3 * β)) := by
    have heq : 2 * α * c * (1 - c ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β)) =
        (c * (1 - c ^ 2)) * (α / (4 * (1 + β) * (1 + 3 * β))) := by
      field_simp [hβ1_r, hβ3_r]
      ring
    rw [heq]
    exact mul_le_of_le_one_left (by positivity) hc1s_le
  have hterm3 :
      c ^ 2 * (1 - c ^ 2) *
          ((2 * α) ^ 2 / (2 * (1 + 1 + 2 * β) ^ 2 * (1 + 2 + 6 * β)) +
            2 * (2 * α ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β))) ≤
        α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β)) +
          2 * α ^ 2 / (2 * (1 + β) * (1 + 3 * β)) := by
    have hle1 :
        c ^ 2 * (1 - c ^ 2) *
            ((2 * α) ^ 2 / (2 * (1 + 1 + 2 * β) ^ 2 * (1 + 2 + 6 * β)) +
              2 * (2 * α ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β))) ≤
          (2 * α) ^ 2 / (2 * (1 + 1 + 2 * β) ^ 2 * (1 + 2 + 6 * β)) +
            2 * (2 * α ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β)) :=
      mul_le_of_le_one_left (by positivity) hc2s_le
    have hcmp1 : (2 * α) ^ 2 / (2 * (1 + 1 + 2 * β) ^ 2 * (1 + 2 + 6 * β)) ≤
        α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β)) := by
      calc (2 * α) ^ 2 / (2 * (1 + 1 + 2 * β) ^ 2 * (1 + 2 + 6 * β))
          = (1 / 2 : ℝ) * (α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β))) := by
            field_simp [hβ1_r, hβ2_r]
            ring
        _ ≤ 1 * (α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β)) := one_mul _
    have hcmp2 : 2 * (2 * α ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β)) ≤
        2 * α ^ 2 / (2 * (1 + β) * (1 + 3 * β)) := by
      have heq : 2 * (2 * α ^ 2) / ((1 + 1 + 2 * β) * (1 + 3 + 12 * β)) =
          α ^ 2 / (2 * (1 + β) * (1 + 3 * β)) := by
        field_simp [hβ1_r, hβ3_r]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg α]) (by positivity)
    linarith
  have hterm4 :
      2 * α * (1 - c ^ 2) ^ 2 / (1 + 2 + 6 * β) ^ 2 ≤ 8 * α / (9 * (1 + 2 * β) ^ 2) := by
    have heq1 : 2 * α * (1 - c ^ 2) ^ 2 / (1 + 2 + 6 * β) ^ 2 =
        (1 - c ^ 2) ^ 2 * (2 * α / (9 * (1 + 2 * β) ^ 2)) := by
      field_simp [hβ2_r]
      ring
    rw [heq1]
    have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ 2 * α / (9 * (1 + 2 * β) ^ 2)) hs2_le
    have h2 : 2 * α / (9 * (1 + 2 * β) ^ 2) ≤ 8 * α / (9 * (1 + 2 * β) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have hsum :
      |(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (4 * (1 + β) ^ 4)| +
          8 * α / (9 * (1 + 2 * β) ^ 2) +
          α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β)) +
          (α + 2 * α ^ 2) / (2 * (1 + β) * (1 + 3 * β)) =
        (|(2 * α ^ 3 + α) / (12 * (1 + β) * (1 + 3 * β)) - α ^ 3 / (4 * (1 + β) ^ 4)| +
            α / (4 * (1 + β) * (1 + 3 * β))) +
          α / (4 * (1 + β) * (1 + 3 * β)) +
          (α ^ 2 / (3 * (1 + β) ^ 2 * (1 + 2 * β)) +
            2 * α ^ 2 / (2 * (1 + β) * (1 + 3 * β))) +
          8 * α / (9 * (1 + 2 * β) ^ 2) := by
    field_simp [hβ1_r, hβ3_r]
    ring
  rw [hsum]
  linarith [hterm1, hterm2, hterm3, hterm4]

/-- Corollary 3.4 (`main.tex:517-522`): upper bound on `‖Complex.taylorHankelDet f 2 2‖`
for `f ∈ IsClassNSigmaPower α` (`\mathcal{N}_\sigma^\alpha`), specializing Corollary 3.2
at `λ = 1`. -/
theorem corollary_4 {α : ℝ} {f : ℂ → ℂ} (hf : IsClassNSigmaPower α f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      2 * α * (|(4 * α ^ 3 - α) / 12| + 25 * α / 18 + 4 * α ^ 2 / 3) := by
  obtain ⟨hα0, hα1, hsub⟩ := isClassNSigmaPower_iff.mp hf
  have hco2 := corollary_2 (isClassBSigmaPower_iff.mpr ⟨hα0, hα1, hsub⟩)
  have heq :
      |(4 * α ^ 3 + 2 * α) / (3 * (1 + (1 : ℝ)) * (1 + 3 * 1)) -
            8 * α ^ 3 / (1 + (1 : ℝ)) ^ 4| +
          8 * α / (1 + 2 * (1 : ℝ)) ^ 2 +
          4 * α ^ 2 / ((1 + (1 : ℝ)) ^ 2 * (1 + 2 * 1)) +
          (4 * α + 8 * α ^ 2) / ((1 + (1 : ℝ)) * (1 + 3 * 1)) =
        |(4 * α ^ 3 - α) / 12| + 25 * α / 18 + 4 * α ^ 2 / 3 := by
    have habs :
        |(4 * α ^ 3 + 2 * α) / (3 * (1 + (1 : ℝ)) * (1 + 3 * 1)) -
            8 * α ^ 3 / (1 + (1 : ℝ)) ^ 4| =
          |(4 * α ^ 3 - α) / 12| := by
      rw [show (4 * α ^ 3 + 2 * α) / (3 * (1 + (1 : ℝ)) * (1 + 3 * 1)) -
            8 * α ^ 3 / (1 + (1 : ℝ)) ^ 4 = -((4 * α ^ 3 - α) / 12) by field_simp; ring,
        abs_neg]
    rw [habs]
    field_simp
    ring
  rw [heq] at hco2
  exact hco2

/-- Corollary 3.5 (`main.tex:524-530`): upper bound on `‖Complex.taylorHankelDet f 2 2‖`
for `f ∈ IsClassNSigmaThree α lam δ` (`\mathcal{N}_\Sigma(\alpha, \lambda, \delta)`). -/
theorem corollary_5 {α lam δ : ℝ} {f : ℂ → ℂ} (hf : IsClassNSigmaThree α lam δ f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      2 * (1 - α) ^ 2 *
        (8 / (1 + 2 * lam + 6 * δ) ^ 2 +
          |2 / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) -
            8 * (1 - α) ^ 2 / (1 + lam + 2 * δ) ^ 4| +
          4 * (1 - α) / ((1 + lam + 2 * δ) ^ 2 * (1 + 2 * lam + 6 * δ)) +
          12 / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ))) := by
  obtain ⟨_, hα1, hsub⟩ := isClassNSigmaThree_iff.mp hf
  have hlam : 1 ≤ lam := (isBiUnivalentSubord_iff.mp hsub).2.1
  have hδ : 0 ≤ δ := (isBiUnivalentSubord_iff.mp hsub).2.2.1
  have hd1 : 1 + lam + 2 * δ ≠ 0 := by linarith
  have hd2 : 1 + 2 * lam + 6 * δ ≠ 0 := by linarith
  have hd3 : 1 + 3 * lam + 12 * δ ≠ 0 := by linarith
  have hφ := isSymmetricCaratheodorySymbol_cayleyCaratheodoryKernel
  have h1 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1 = ((2 : ℝ) : ℂ) :=
    by simpa using taylorCoeffZero_cayleyCaratheodoryKernel (n := 1) (by decide)
  have h2 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 2 = ((2 : ℝ) : ℂ) :=
    by simpa using taylorCoeffZero_cayleyCaratheodoryKernel (n := 2) (by decide)
  have h3 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 3 = ((2 : ℝ) : ℂ) :=
    by simpa using taylorCoeffZero_cayleyCaratheodoryKernel (n := 3) (by decide)
  have hsub' : IsBiUnivalentSubord ((1 - α : ℝ) : ℂ) lam δ Complex.cayleyCaratheodoryKernel f := by
    simpa [Complex.ofReal_sub] using hsub
  have hthm := theorem_1_eq hφ hsub' h1 h2 h3
  rw [hankelP_def, hankelQ_def, hankelR_def] at hthm
  have hτ_norm : ‖((1 - α : ℝ) : ℂ)‖ = 1 - α := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have habs_2 : |(2 : ℝ)| = 2 := by norm_num
  have hnorm :
      ‖((2 : ℝ) : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
          ((2 : ℝ) : ℂ) ^ 3 * ((1 - α : ℝ) : ℂ) ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ)‖ =
        |2 / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) -
          8 * (1 - α) ^ 2 / (1 + lam + 2 * δ) ^ 4| := by
    have heq :
        ((2 : ℝ) : ℂ) / (((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ) : ℝ) : ℂ) -
            ((2 : ℝ) : ℂ) ^ 3 * ((1 - α : ℝ) : ℂ) ^ 2 / (((1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ) =
          ((2 / ((1 + lam + 2 * δ) * (1 + 3 * lam + 12 * δ)) -
            8 * (1 - α) ^ 2 / (1 + lam + 2 * δ) ^ 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hτ_norm, habs_2, hnorm] at hthm
  exact hthm.trans_eq (by field_simp [hd1, hd2, hd3]; ring)

/-- Corollary 3.6 (`main.tex:532-538`): upper bound on `‖Complex.taylorHankelDet f 2 2‖`
for `f ∈ IsClassHSigmaOrder α δ` (`\mathcal{H}_\Sigma(\alpha, \delta)`). Proved directly from
`norm_hankelTwoTwo_le_schur`. -/
theorem corollary_6 {α δ : ℝ} {f : ℂ → ℂ} (hf : IsClassHSigmaOrder α δ f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      2 * (1 - α) ^ 2 *
        (8 / (9 * (1 + 2 * δ) ^ 2) +
          |1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 2)| +
          (1 - α) / (3 * (1 + δ) ^ 2 * (1 + 2 * δ)) +
          3 / (2 * (1 + δ) * (1 + 3 * δ))) := by
  obtain ⟨hα0, hα1, hsub⟩ := isClassHSigmaOrder_iff.mp hf
  have hδ0 : 0 ≤ δ := (isBiUnivalentSubord_iff.mp hsub).2.2.1
  have hδ1 : δ ≤ 1 := (isBiUnivalentSubord_iff.mp hsub).2.2.2.1
  have hδ1_r : 1 + δ ≠ 0 := by linarith
  have hδ2_r : 1 + 2 * δ ≠ 0 := by linarith
  have hδ3_r : 1 + 3 * δ ≠ 0 := by linarith
  have hδ1_c : (1 + (δ : ℂ)) ≠ 0 := by exact_mod_cast hδ1_r
  have hδ3_c : (1 + 3 * (δ : ℂ)) ≠ 0 := by exact_mod_cast hδ3_r
  have hφ := isSymmetricCaratheodorySymbol_cayleyCaratheodoryKernel
  have h1 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1 = ((2 : ℝ) : ℂ) :=
    by simpa using taylorCoeffZero_cayleyCaratheodoryKernel (n := 1) (by decide)
  have h2 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 2 = ((2 : ℝ) : ℂ) :=
    by simpa using taylorCoeffZero_cayleyCaratheodoryKernel (n := 2) (by decide)
  have h3 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 3 = ((2 : ℝ) : ℂ) :=
    by simpa using taylorCoeffZero_cayleyCaratheodoryKernel (n := 3) (by decide)
  have hsub' : IsBiUnivalentSubord ((1 - α : ℝ) : ℂ) 1 δ Complex.cayleyCaratheodoryKernel f := by
    simpa [Complex.ofReal_sub] using hsub
  obtain ⟨c, hc0, hc1, hle⟩ := norm_hankelTwoTwo_le_schur hsub' hφ.differentiableOn
    (by norm_num) h1 h2 h3
  rw [schurHankelBound_def] at hle
  have hτ_norm : ‖((1 - α : ℝ) : ℂ)‖ = 1 - α := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have habs_2 : |(2 : ℝ)| = 2 := by norm_num
  have hnorm :
      ‖((2 : ℝ) : ℂ) / (((1 + 1 + 2 * δ) * (1 + 3 * 1 + 12 * δ) : ℝ) : ℂ) -
          ((2 : ℝ) : ℂ) ^ 3 * ((1 - α : ℝ) : ℂ) ^ 2 / (((1 + 1 + 2 * δ) ^ 4 : ℝ) : ℂ)‖ =
        |1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4)| := by
    have heq :
        ((2 : ℝ) : ℂ) / (((1 + 1 + 2 * δ) * (1 + 3 * 1 + 12 * δ) : ℝ) : ℂ) -
            ((2 : ℝ) : ℂ) ^ 3 * ((1 - α : ℝ) : ℂ) ^ 2 / (((1 + 1 + 2 * δ) ^ 4 : ℝ) : ℂ) =
          ((1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) : ℝ) : ℂ) := by
      push_cast
      rw [show (1 + 1 + 2 * (δ : ℂ)) = 2 * (1 + (δ : ℂ)) by ring,
        show (1 + 3 * 1 + 12 * (δ : ℂ)) = 4 * (1 + 3 * (δ : ℂ)) by ring]
      field_simp [hδ1_c, hδ3_c]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hτ_norm, habs_2, hnorm] at hle
  have hs0 : 0 ≤ 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have hc4_le : c ^ 4 ≤ 1 := pow_le_one₀ hc0 hc1
  have hc1s_le : c * (1 - c ^ 2) ≤ 1 :=
    (mul_le_mul hc1 (by nlinarith only [hc0]) hs0 zero_le_one).trans_eq (mul_one 1)
  have hc2s_le : c ^ 2 * (1 - c ^ 2) ≤ 1 / 4 := by
    nlinarith only [sq_nonneg (2 * c ^ 2 - 1)]
  have hc2s_le1 : c ^ 2 * (1 - c ^ 2) ≤ 1 := hc2s_le.trans (by norm_num)
  have hs2_le : (1 - c ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hs0 (by nlinarith only [hc0])
  have h1α : (1 - α) ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
  have hterm1 :
      |1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4)| * c ^ 4 ≤
        |1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 2)| +
          1 / ((1 + δ) * (1 + 3 * δ)) := by
    have hsplit :
        1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) =
          (1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 2)) +
            ((1 - α) ^ 2 / (2 * (1 + δ) ^ 2) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4)) := by ring
    have hdiff_nn : 0 ≤ (1 - α) ^ 2 / (2 * (1 + δ) ^ 2) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) := by
      have h1_le : 1 ≤ (1 + δ) ^ 2 := by nlinarith only [hδ0]
      have hsq : (1 + δ) ^ 2 ≤ (1 + δ) ^ 4 := by nlinarith only [h1_le, sq_nonneg (1 + δ)]
      have hsub_le : (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) ≤ (1 - α) ^ 2 / (2 * (1 + δ) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith
    have hdiff_le : (1 - α) ^ 2 / (2 * (1 + δ) ^ 2) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) ≤
        1 / ((1 + δ) * (1 + 3 * δ)) := by
      have h1 : (1 - α) ^ 2 / (2 * (1 + δ) ^ 2) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) ≤
          (1 - α) ^ 2 / (2 * (1 + δ) ^ 2) := by
        linarith [show 0 ≤ (1 - α) ^ 2 / (2 * (1 + δ) ^ 4) by positivity]
      have h2 : (1 - α) ^ 2 / (2 * (1 + δ) ^ 2) ≤ 1 / (2 * (1 + δ) ^ 2) :=
        div_le_div_of_nonneg_right h1α (by positivity)
      have h3 : 1 / (2 * (1 + δ) ^ 2) ≤ 1 / ((1 + δ) * (1 + 3 * δ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hδ0, hδ1]
      exact h1.trans (h2.trans h3)
    have htri : |1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4)| ≤
        |1 / (4 * (1 + δ) * (1 + 3 * δ)) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 2)| +
          ((1 - α) ^ 2 / (2 * (1 + δ) ^ 2) - (1 - α) ^ 2 / (2 * (1 + δ) ^ 4)) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_nonneg hdiff_nn]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc4_le).trans (by linarith)
  have hterm2 :
      2 * c * (1 - c ^ 2) / ((1 + 1 + 2 * δ) * (1 + 3 * 1 + 12 * δ)) ≤
        1 / (4 * (1 + δ) * (1 + 3 * δ)) := by
    have heq : 2 * c * (1 - c ^ 2) / ((1 + 1 + 2 * δ) * (1 + 3 * 1 + 12 * δ)) =
        (c * (1 - c ^ 2)) * (1 / (4 * (1 + δ) * (1 + 3 * δ))) := by
      field_simp [hδ1_r, hδ3_r]
      ring
    rw [heq]
    exact mul_le_of_le_one_left (by positivity) hc1s_le
  have hterm3 :
      c ^ 2 * (1 - c ^ 2) *
          (2 ^ 2 * (1 - α) / (2 * (1 + 1 + 2 * δ) ^ 2 * (1 + 2 * 1 + 6 * δ)) +
            2 * 2 / ((1 + 1 + 2 * δ) * (1 + 3 * 1 + 12 * δ))) ≤
        (1 - α) / (3 * (1 + δ) ^ 2 * (1 + 2 * δ)) +
          1 / (8 * (1 + δ) * (1 + 3 * δ)) := by
    have hsplit : c ^ 2 * (1 - c ^ 2) *
          (2 ^ 2 * (1 - α) / (2 * (1 + 1 + 2 * δ) ^ 2 * (1 + 2 * 1 + 6 * δ)) +
            2 * 2 / ((1 + 1 + 2 * δ) * (1 + 3 * 1 + 12 * δ))) =
        c ^ 2 * (1 - c ^ 2) * ((1 - α) / (6 * (1 + δ) ^ 2 * (1 + 2 * δ))) +
          c ^ 2 * (1 - c ^ 2) * (1 / (2 * (1 + δ) * (1 + 3 * δ))) := by
      field_simp [hδ1_r, hδ2_r, hδ3_r]
      ring
    rw [hsplit]
    have ha1 : c ^ 2 * (1 - c ^ 2) * ((1 - α) / (6 * (1 + δ) ^ 2 * (1 + 2 * δ))) ≤
        (1 - α) / (6 * (1 + δ) ^ 2 * (1 + 2 * δ)) :=
      mul_le_of_le_one_left (by positivity : 0 ≤ (1 - α) / (6 * (1 + δ) ^ 2 * (1 + 2 * δ)))
        hc2s_le1
    have ha2 : (1 - α) / (6 * (1 + δ) ^ 2 * (1 + 2 * δ)) ≤
        (1 - α) / (3 * (1 + δ) ^ 2 * (1 + 2 * δ)) := by
      calc (1 - α) / (6 * (1 + δ) ^ 2 * (1 + 2 * δ))
          = (1 / 2 : ℝ) * ((1 - α) / (3 * (1 + δ) ^ 2 * (1 + 2 * δ))) := by
            field_simp [hδ1_r, hδ2_r]
            ring
        _ ≤ 1 * ((1 - α) / (3 * (1 + δ) ^ 2 * (1 + 2 * δ))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 - α) / (3 * (1 + δ) ^ 2 * (1 + 2 * δ)) := one_mul _
    have hb : c ^ 2 * (1 - c ^ 2) * (1 / (2 * (1 + δ) * (1 + 3 * δ))) ≤
        1 / (8 * (1 + δ) * (1 + 3 * δ)) := by
      have h := mul_le_mul_of_nonneg_right hc2s_le
        (by positivity : 0 ≤ 1 / (2 * (1 + δ) * (1 + 3 * δ)))
      exact h.trans_eq (by field_simp [hδ1_r, hδ3_r]; ring)
    linarith [ha1.trans ha2, hb]
  have hterm4 :
      2 * (1 - c ^ 2) ^ 2 / (1 + 2 * 1 + 6 * δ) ^ 2 ≤ 8 / (9 * (1 + 2 * δ) ^ 2) := by
    have heq : 2 * (1 - c ^ 2) ^ 2 / (1 + 2 * 1 + 6 * δ) ^ 2 =
        (1 - c ^ 2) ^ 2 * (2 / (9 * (1 + 2 * δ) ^ 2)) := by
      field_simp [hδ2_r]
      ring
    rw [heq]
    have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ 2 / (9 * (1 + 2 * δ) ^ 2)) hs2_le
    have h2 : 2 / (9 * (1 + 2 * δ) ^ 2) ≤ 8 / (9 * (1 + 2 * δ) ^ 2) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans h2
  have hfrac_sum :
      1 / ((1 + δ) * (1 + 3 * δ)) + 1 / (4 * (1 + δ) * (1 + 3 * δ)) +
          1 / (8 * (1 + δ) * (1 + 3 * δ)) ≤
        3 / (2 * (1 + δ) * (1 + 3 * δ)) := by
    rw [show 1 / ((1 + δ) * (1 + 3 * δ)) + 1 / (4 * (1 + δ) * (1 + 3 * δ)) +
          1 / (8 * (1 + δ) * (1 + 3 * δ)) =
        (11 / 8 : ℝ) / ((1 + δ) * (1 + 3 * δ)) by field_simp [hδ1_r, hδ3_r]; ring,
      show 3 / (2 * (1 + δ) * (1 + 3 * δ)) = (12 / 8 : ℝ) / ((1 + δ) * (1 + 3 * δ)) by
        field_simp [hδ1_r, hδ3_r]; ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [hterm1, hterm2, hterm3, hterm4, hfrac_sum]

/-! ### Corollary 3.7: parameter-typo check and intended statement -/

/-- Counterexample confirming that treating `α` as independent of `β` in the printed variable-typo
form of Corollary 3.7 (`main.tex:540-545`), which assumes `f ∈ N_σ(β)` while writing `α` on the
right-hand side, does not hold in general: with `β = 0`, `α = 127 / 128`, and
`f = negLogScaled (1 / 2)`, `‖H₂(2)(f)‖ = 1 / 1152` exceeds the printed right-hand side. -/
theorem not_corollary_7_mismatched_var :
    ¬ ∀ (β α : ℝ) (f : ℂ → ℂ), 0 ≤ α → α < 1 → IsClassNSigmaOrder β f →
      ‖Complex.taylorHankelDet f 2 2‖ ≤
        2 * (1 - α) ^ 2 * (49 / 18 - α / 3 + |1 / 4 - (1 - α) ^ 2 / 2|) := by
  intro hall
  obtain ⟨hf_mem, hf_norm⟩ := negLogScaled_half_mem_isClassNSigmaOrder_zero
  have hle := hall 0 (127 / 128) (negLogScaled (1 / 2)) (by norm_num) (by norm_num) hf_mem
  rw [hf_norm] at hle
  norm_num at hle

/-- Corollary 3.7 (`main.tex:540-545`) with unified parameter `β`: for `f ∈ IsClassNSigmaOrder β`
(`\mathcal{N}_\sigma(\beta)`), replacing the copy-paste typo `α` on the right-hand side with the
consistent order parameter `β` gives a valid bound specializing Corollary 3.5 at
`λ = 1, δ = 0`. -/
theorem corollary_7 {β : ℝ} {f : ℂ → ℂ} (hf : IsClassNSigmaOrder β f) :
    ‖Complex.taylorHankelDet f 2 2‖ ≤
      2 * (1 - β) ^ 2 * (49 / 18 - β / 3 + |1 / 4 - (1 - β) ^ 2 / 2|) := by
  obtain ⟨hβ0, hβ1, hsub⟩ := isClassNSigmaOrder_iff.mp hf
  have hco5 := corollary_5 (isClassNSigmaThree_iff.mpr ⟨hβ0, hβ1, hsub⟩)
  have heq :
      8 / (1 + 2 * (1 : ℝ) + 6 * 0) ^ 2 +
          |2 / ((1 + (1 : ℝ) + 2 * 0) * (1 + 3 * 1 + 12 * 0)) -
            8 * (1 - β) ^ 2 / (1 + (1 : ℝ) + 2 * 0) ^ 4| +
          4 * (1 - β) / ((1 + (1 : ℝ) + 2 * 0) ^ 2 * (1 + 2 * 1 + 6 * 0)) +
          12 / ((1 + (1 : ℝ) + 2 * 0) * (1 + 3 * 1 + 12 * 0)) =
        49 / 18 - β / 3 + |1 / 4 - (1 - β) ^ 2 / 2| := by
    have habs :
        |2 / ((1 + (1 : ℝ) + 2 * 0) * (1 + 3 * 1 + 12 * 0)) -
            8 * (1 - β) ^ 2 / (1 + (1 : ℝ) + 2 * 0) ^ 4| =
          |1 / 4 - (1 - β) ^ 2 / 2| := by
      congr 1
      field_simp
      ring
    rw [habs]
    field_simp
    ring
  rw [heq] at hco5
  exact hco5

/-! ### Nontrivial non-vacuity witnesses across all Section 2 and Section 3 classes -/

/-- `negLogScaled (1 / 2)` is a concrete non-identity bi-univalent function with nonzero second
Hankel determinant `1 / 1152` simultaneously inhabiting `IsBiUnivalentSubord 1 1 0 _`,
`IsClassSigma 1 0 _`, `IsClassRSigma 1 _`, `IsClassBSigmaPower 1 1`, `IsClassBSigmaOrder 0 1`,
`IsClassHSigmaPower 1 0`, `IsClassHSigmaOrder 0 0`, `IsClassNSigmaPower 1`,
`IsClassNSigmaOrder 0`, `IsClassNSigmaThree 0 1 0`, and `IsClassRSigmaJanowski 1 0 1 (-1)`. -/
theorem negLogScaled_half_witnesses :
    let f := negLogScaled (1 / 2)
    ‖Complex.taylorHankelDet f 2 2‖ = 1 / 1152 ∧
      IsBiUnivalentSubord 1 1 0 Complex.cayleyCaratheodoryKernel f ∧
      IsClassSigma 1 0 Complex.cayleyCaratheodoryKernel f ∧
      IsClassRSigma 1 Complex.cayleyCaratheodoryKernel f ∧
      IsClassBSigmaPower 1 1 f ∧
      IsClassBSigmaOrder 0 1 f ∧
      IsClassHSigmaPower 1 0 f ∧
      IsClassHSigmaOrder 0 0 f ∧
      IsClassNSigmaPower 1 f ∧
      IsClassNSigmaOrder 0 f ∧
      IsClassNSigmaThree 0 1 0 f ∧
      IsClassRSigmaJanowski 1 0 1 (-1) f := by
  obtain ⟨hf_mem, hf_norm⟩ := negLogScaled_half_mem_isClassNSigmaOrder_zero
  obtain ⟨_, _, hsub⟩ := isClassNSigmaOrder_iff.mp hf_mem
  have hsub1 :
      IsBiUnivalentSubord 1 1 0 Complex.cayleyCaratheodoryKernel (negLogScaled (1 / 2)) := by
    simpa using hsub
  have hsub_pow : IsBiUnivalentSubord 1 1 0 (cayleyPowSymbol 1) (negLogScaled (1 / 2)) := by
    obtain ⟨hτ, hlam, hδ0, hδ1, hbi, hf_s, hg_s⟩ := isBiUnivalentSubord_iff.mp hsub1
    have heq : Set.EqOn Complex.cayleyCaratheodoryKernel (cayleyPowSymbol 1) (Metric.ball 0 1) :=
      fun z _ ↦ (cayleyPowSymbol_one z).symm
    exact isBiUnivalentSubord_iff.mpr
      ⟨hτ, hlam, hδ0, hδ1, hbi, hf_s.congr_right heq, hg_s.congr_right heq⟩
  have hsub_jan :
      IsBiUnivalentSubord 1 1 0 (janowskiSymbol 1 (-1)) (negLogScaled (1 / 2)) := by
    obtain ⟨hτ, hlam, hδ0, hδ1, hbi, hf_s, hg_s⟩ := isBiUnivalentSubord_iff.mp hsub1
    have heq :
        Set.EqOn Complex.cayleyCaratheodoryKernel (janowskiSymbol 1 (-1)) (Metric.ball 0 1) := by
      intro z _
      rw [Complex.cayleyCaratheodoryKernel_apply, janowskiSymbol_apply]
      push_cast
      ring
    exact isBiUnivalentSubord_iff.mpr
      ⟨hτ, hlam, hδ0, hδ1, hbi, hf_s.congr_right heq, hg_s.congr_right heq⟩
  refine ⟨hf_norm, hsub1, isClassSigma_iff.mpr hsub1, isClassRSigma_iff.mpr hsub1,
    isClassBSigmaPower_iff.mpr ⟨zero_lt_one, le_rfl, hsub_pow⟩,
    isClassBSigmaOrder_iff.mpr ⟨le_rfl, zero_lt_one, hsub⟩,
    isClassHSigmaPower_iff.mpr ⟨zero_lt_one, le_rfl, hsub_pow⟩,
    isClassHSigmaOrder_iff.mpr ⟨le_rfl, zero_lt_one, hsub⟩,
    isClassNSigmaPower_iff.mpr ⟨zero_lt_one, le_rfl, hsub_pow⟩,
    hf_mem,
    isClassNSigmaThree_iff.mpr ⟨le_rfl, zero_lt_one, hsub⟩,
    isClassRSigmaJanowski_iff.mpr ⟨le_rfl, by norm_num, le_rfl, hsub_jan⟩⟩

end Papers.arxiv_1908_07350
