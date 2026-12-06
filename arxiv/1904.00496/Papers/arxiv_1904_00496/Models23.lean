module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
   with Polynomial Interactions", arXiv:1904.00496 (arXiv:1904.00496v1),
   https://arxiv.org/abs/1904.00496v1, DOI: https://doi.org/10.1063/1.5082249. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1904_00496.QuarticDoubleRoots
public import Papers.arxiv_1904_00496.QuarticTripleRoot

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Solvable Planar Quartic Models for Pair `(2, 3)` (`arXiv:1904.00496v1`)

Subsections 4.25–4.30 (all 6 solvable dynamical models for coefficient pair $(y_2, y_3)$) of
`arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- Models `4.(i)2.3a`..`4.(ii)2.3c` (`Papers.arxiv_1904_00496.model4i23a_ode_iff` through
  `Papers.arxiv_1904_00496.model4ii23c_ode_iff`).
- `Papers.arxiv_1904_00496.model4i23c_printed_beta3_counterexample`: smooth trajectory witness
  refuting `β₃ = 3 c`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Subsections 4.25–4.30, `main.tex:1437–1556`:
Eqs. (52a)–(57), including Eq. (54) (`4i23b`, `main.tex:1490`), Eq. (55) (`4ii23b`,
`main.tex:1508`), Eq. (56) (`4i23cc`, `main.tex:1525`), and Eq. (57) (`4ii23c`, `main.tex:1542`)).

## Formalization Notes

- Subsection 4.29, Model `4.(i)2.3c`, line 1536 (`arXiv:1904.00496v1`): `β₃ = 2 c` rather than
  `3 c` (`model4i23c_printed_beta3_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma case1_y2_y3_of_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₂ rhs₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (h₂ : 3 * ((2 * x₁ t + x₂ t) * dx₁ + x₁ t * dx₂) = rhs₂)
    (h₃ : -3 * x₁ t * ((x₁ t + 2 * x₂ t) * dx₁ + x₁ t * dx₂) = rhs₃) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) rhs₂ t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) rhs₃ t :=
  ⟨h₂ ▸ hasDerivAt_y2Case1 hx₁ hx₂, h₃ ▸ hasDerivAt_y3Case1 hx₁ hx₂⟩

private lemma case1_x_of_y2_y3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ rhs₁ rhs₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (h₁ : x₁ t * dy₂ + dy₃ = 3 * x₁ t * (x₁ t - x₂ t) * rhs₁)
    (h₂ : -(x₁ t * (x₁ t + 2 * x₂ t) * dy₂ + (2 * x₁ t + x₂ t) * dy₃) =
      3 * x₁ t ^ 2 * (x₁ t - x₂ t) * rhs₂) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  obtain ⟨hd₁, hd₂⟩ := case1_dx1_dx2_of_dy2_dy3 hx₁ hx₂ hy₂ hy₃ hx₁_ne hx_ne
  have hd1 : 3 * x₁ t * (x₁ t - x₂ t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hx₁_ne) hsub
  have hd2 : 3 * x₁ t ^ 2 * (x₁ t - x₂ t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁_ne)) hsub
  rw [hd₁, hd₂, h₁, h₂]
  exact ⟨mul_div_cancel_left₀ _ hd1, mul_div_cancel_left₀ _ hd2⟩

private lemma case2_y2_y3_of_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₂ rhs₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (h₂ : 2 * ((x₁ t + 2 * x₂ t) * dx₁ + (2 * x₁ t + x₂ t) * dx₂) = rhs₂)
    (h₃ : -2 * (x₂ t * (2 * x₁ t + x₂ t) * dx₁ + x₁ t * (x₁ t + 2 * x₂ t) * dx₂) = rhs₃) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) rhs₂ t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) rhs₃ t :=
  ⟨h₂ ▸ hasDerivAt_y2Case2 hx₁ hx₂, h₃ ▸ hasDerivAt_y3Case2 hx₁ hx₂⟩

private lemma case2_x_of_y2_y3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ rhs₁ rhs₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (h₁ : x₁ t * (x₁ t + 2 * x₂ t) * dy₂ + (2 * x₁ t + x₂ t) * dy₃ =
      2 * (x₁ t ^ 3 - x₂ t ^ 3) * rhs₁)
    (h₂ : -(x₂ t * (x₂ t + 2 * x₁ t) * dy₂ + (2 * x₂ t + x₁ t) * dy₃) =
      2 * (x₁ t ^ 3 - x₂ t ^ 3) * rhs₂) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  have hsub : x₁ t ^ 3 - x₂ t ^ 3 ≠ 0 := sub_ne_zero.mpr hcub_ne
  obtain ⟨hd₁, hd₂⟩ := case2_dx1_dx2_of_dy2_dy3 hx₁ hx₂ hy₂ hy₃ hcub_ne
  have hden : 2 * (x₁ t ^ 3 - x₂ t ^ 3) ≠ 0 := mul_ne_zero (by norm_num) hsub
  rw [hd₁, hd₂, h₁, h₂]
  exact ⟨mul_div_cancel_left₀ _ hden, mul_div_cancel_left₀ _ hden⟩

private lemma hasDerivAt_one_sub_mul_rpow {c : ℝ} {k : ℕ} (hk : k ≠ 0) {t : ℝ}
    (ht : 0 < 1 - c * t) :
    HasDerivAt (fun s : ℝ ↦ (((1 - c * s) ^ (-(1 / (k : ℝ))) : ℝ) : ℂ))
      (((c / k : ℝ) * ((1 - c * t) ^ (-(1 / (k : ℝ)))) ^ (k + 1) : ℝ) : ℂ) t := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
  have hrpow := hlin.rpow_const (p := -(1 / (k : ℝ))) (Or.inl ht.ne')
  have heq : -c * -(1 / (k : ℝ)) * (1 - c * t) ^ (-(1 / (k : ℝ)) - 1) =
      (c / k : ℝ) * ((1 - c * t) ^ (-(1 / (k : ℝ)))) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((1 - c * t) ^ (-(1 / (k : ℝ)))) (k + 1),
      ← Real.rpow_mul ht.le]
    have hpow : -(1 / (k : ℝ)) * (k + 1 : ℕ) = -(1 / (k : ℝ)) - 1 := by
      push_cast; field_simp; ring
    rw [hpow]
    ring
  rw [heq] at hrpow
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hrpow

/-! ### Pair `(2, 3)` models (Subsections 4.25–4.30) -/

/-- Forward ODE reduction for Model `4.(i)2.3a` to Case `A.1` (`m₁ = 2, m₂ = 3, L = 1`,
`α₀ = 2 a, α₁ = (4 / 27) b, β₀ = 3 a, β₁ = 3 b`). -/
theorem model4i23a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * x₁ t ^ 3 *
        (3 * x₁ t ^ 3 + 10 * x₁ t ^ 2 * x₂ t + 7 * x₁ t * x₂ t ^ 2 - 4 * x₂ t ^ 3))) t)
    (hx₂ : HasDerivAt x₂
      (a * x₂ t - b * x₁ t ^ 3 *
        (2 * x₁ t ^ 4 + 7 * x₁ t ^ 3 * x₂ t - 17 * x₁ t * x₂ t ^ 3 - 8 * x₂ t ^ 4)) t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (2 * a * y2Case1 (x₁ t) (x₂ t) + (4 / 27 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 4) t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (3 * a * y3Case1 (x₁ t) (x₂ t) + 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 3) t := by
  refine case1_y2_y3_of_eq hx₁ hx₂ ?_ ?_ <;> · simp only [y2Case1_def, y3Case1_def]; ring

/-- Converse ODE recovery for Model `4.(i)2.3a` under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i23a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (2 * a * y2Case1 (x₁ t) (x₂ t) + (4 / 27 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 4) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (3 * a * y3Case1 (x₁ t) (x₂ t) + 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = x₁ t * (a + b * x₁ t ^ 3 *
        (3 * x₁ t ^ 3 + 10 * x₁ t ^ 2 * x₂ t + 7 * x₁ t * x₂ t ^ 2 - 4 * x₂ t ^ 3)) ∧
      dx₂ = a * x₂ t - b * x₁ t ^ 3 *
        (2 * x₁ t ^ 4 + 7 * x₁ t ^ 3 * x₂ t - 17 * x₁ t * x₂ t ^ 3 - 8 * x₂ t ^ 4) := by
  refine case1_x_of_y2_y3 hx₁ hx₂ hy₂ hy₃ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y2Case1_def, y3Case1_def]; ring

/-- Pointwise equivalence between Model `4.(i)2.3a` and its Case `A.1` system under
`x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i23a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * x₁ t ^ 3 *
          (3 * x₁ t ^ 3 + 10 * x₁ t ^ 2 * x₂ t + 7 * x₁ t * x₂ t ^ 2 - 4 * x₂ t ^ 3)) ∧
        dx₂ = a * x₂ t - b * x₁ t ^ 3 *
          (2 * x₁ t ^ 4 + 7 * x₁ t ^ 3 * x₂ t - 17 * x₁ t * x₂ t ^ 3 - 8 * x₂ t ^ 4)) ↔
      (HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) + (4 / 27 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 4) t ∧
        HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (3 * a * y3Case1 (x₁ t) (x₂ t) + 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i23a_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₂, hy₃⟩ ↦ model4i23a_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₃⟩

/-- Forward ODE reduction for Model `4.(ii)2.3a` to Case `A.1` (`m₁ = 2, m₂ = 3, L = 1`,
`α₀ = 2 a, α₁ = 2 b, β₀ = 3 a, β₁ = (81 / 2) b`) under `x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2 ≠ 0`. -/
theorem model4ii23a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hq_ne : x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2 ≠ 0)
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ *
        (x₁ t ^ 8 + 19 * x₁ t ^ 7 * x₂ t + 151 * x₁ t ^ 6 * x₂ t ^ 2 +
          331 * x₁ t ^ 5 * x₂ t ^ 3 + 259 * (x₁ t * x₂ t) ^ 4 + 13 * x₁ t ^ 3 * x₂ t ^ 5 -
          89 * x₁ t ^ 2 * x₂ t ^ 6 - 35 * x₁ t * x₂ t ^ 7 - 2 * x₂ t ^ 8))) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ *
        (x₂ t ^ 8 + 19 * x₂ t ^ 7 * x₁ t + 151 * x₂ t ^ 6 * x₁ t ^ 2 +
          331 * x₂ t ^ 5 * x₁ t ^ 3 + 259 * (x₁ t * x₂ t) ^ 4 + 13 * x₂ t ^ 3 * x₁ t ^ 5 -
          89 * x₂ t ^ 2 * x₁ t ^ 6 - 35 * x₂ t * x₁ t ^ 7 - 2 * x₁ t ^ 8))) t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 4) t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (3 * a * y3Case2 (x₁ t) (x₂ t) + (81 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 3) t := by
  have hinv : (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) = 1 :=
    inv_mul_cancel₀ hq_ne
  refine case2_y2_y3_of_eq hx₁ hx₂ ?_ ?_
  · simp only [y2Case2_def]
    linear_combination (2 * b * (x₁ t ^ 2 + x₂ t ^ 2 + 4 * x₁ t * x₂ t) ^ 4) * hinv
  · simp only [y3Case2_def]
    linear_combination ((81 / 2 : ℂ) * b * (-2 * x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 3) * hinv

/-- Converse ODE recovery for Model `4.(ii)2.3a` under `x₁ t ^ 3 ≠ x₂ t ^ 3`. -/
theorem model4ii23a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 4) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (3 * a * y3Case2 (x₁ t) (x₂ t) + (81 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ *
        (x₁ t ^ 8 + 19 * x₁ t ^ 7 * x₂ t + 151 * x₁ t ^ 6 * x₂ t ^ 2 +
          331 * x₁ t ^ 5 * x₂ t ^ 3 + 259 * (x₁ t * x₂ t) ^ 4 + 13 * x₁ t ^ 3 * x₂ t ^ 5 -
          89 * x₁ t ^ 2 * x₂ t ^ 6 - 35 * x₁ t * x₂ t ^ 7 - 2 * x₂ t ^ 8)) ∧
      dx₂ = x₂ t * (a + b * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ *
        (x₂ t ^ 8 + 19 * x₂ t ^ 7 * x₁ t + 151 * x₂ t ^ 6 * x₁ t ^ 2 +
          331 * x₂ t ^ 5 * x₁ t ^ 3 + 259 * (x₁ t * x₂ t) ^ 4 + 13 * x₂ t ^ 3 * x₁ t ^ 5 -
          89 * x₂ t ^ 2 * x₁ t ^ 6 - 35 * x₂ t * x₁ t ^ 7 - 2 * x₁ t ^ 8)) := by
  have hq_ne : x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2 ≠ 0 :=
    fun hq ↦ hcub_ne (by linear_combination (x₁ t - x₂ t) * hq)
  have hinv : (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) = 1 :=
    inv_mul_cancel₀ hq_ne
  let dy2b : ℂ := 2 * b * (x₁ t ^ 2 + x₂ t ^ 2 + 4 * x₁ t * x₂ t) ^ 4
  let dy3b : ℂ := (81 / 2 : ℂ) * b * (-2 * x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 3
  refine case2_x_of_y2_y3 hx₁ hx₂ hy₂ hy₃ hcub_ne ?_ ?_
  · simp only [y2Case2_def, y3Case2_def]
    linear_combination -(x₁ t * (x₁ t + 2 * x₂ t) * dy2b + (2 * x₁ t + x₂ t) * dy3b) * hinv
  · simp only [y2Case2_def, y3Case2_def]
    linear_combination (x₂ t * (x₂ t + 2 * x₁ t) * dy2b + (2 * x₂ t + x₁ t) * dy3b) * hinv

/-- Pointwise equivalence between Model `4.(ii)2.3a` and its Case `A.1` system under
`x₁ t ^ 3 ≠ x₂ t ^ 3`. -/
theorem model4ii23a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ *
          (x₁ t ^ 8 + 19 * x₁ t ^ 7 * x₂ t + 151 * x₁ t ^ 6 * x₂ t ^ 2 +
            331 * x₁ t ^ 5 * x₂ t ^ 3 + 259 * (x₁ t * x₂ t) ^ 4 + 13 * x₁ t ^ 3 * x₂ t ^ 5 -
            89 * x₁ t ^ 2 * x₂ t ^ 6 - 35 * x₁ t * x₂ t ^ 7 - 2 * x₂ t ^ 8)) ∧
        dx₂ = x₂ t * (a + b * (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2)⁻¹ *
          (x₂ t ^ 8 + 19 * x₂ t ^ 7 * x₁ t + 151 * x₂ t ^ 6 * x₁ t ^ 2 +
            331 * x₂ t ^ 5 * x₁ t ^ 3 + 259 * (x₁ t * x₂ t) ^ 4 + 13 * x₂ t ^ 3 * x₁ t ^ 5 -
            89 * x₂ t ^ 2 * x₁ t ^ 6 - 35 * x₂ t * x₁ t ^ 7 - 2 * x₁ t ^ 8))) ↔
      (HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 4) t ∧
        HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (3 * a * y3Case2 (x₁ t) (x₂ t) + (81 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 3) t) := by
  have hq_ne : x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2 ≠ 0 :=
    fun hq ↦ hcub_ne (by linear_combination (x₁ t - x₂ t) * hq)
  exact ⟨fun ⟨h₁, h₂⟩ ↦ model4ii23a_y_ode_of_x_ode hq_ne (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₂, hy₃⟩ ↦ model4ii23a_x_ode_of_y_ode hcub_ne hx₁ hx₂ hy₂ hy₃⟩

/-- Forward ODE reduction for Model `4.(i)2.3b` to Case `A.2` (`m₁ = 2, m₂ = 3, L = 3`,
`α₁ = 2 a, α₂ = (2 / 3) b, α₃ = (2 / 9) c, β₁ = 3 a, β₂ = b, β₃ = c / 3, γ = 0`). -/
theorem model4i23b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2)) t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (2 * a * y2Case1 (x₁ t) (x₂ t) + (2 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2 +
          (2 / 9 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (y3Case1 (x₁ t) (x₂ t) *
          (3 * a + b * y2Case1 (x₁ t) (x₂ t) + (c / 3) * y2Case1 (x₁ t) (x₂ t) ^ 2)) t := by
  refine case1_y2_y3_of_eq hx₁ hx₂ ?_ ?_ <;> · simp only [y2Case1_def, y3Case1_def]; ring

/-- Converse ODE recovery for Model `4.(i)2.3b` under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i23b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (2 * a * y2Case1 (x₁ t) (x₂ t) + (2 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2 +
        (2 / 9 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (y3Case1 (x₁ t) (x₂ t) *
        (3 * a + b * y2Case1 (x₁ t) (x₂ t) + (c / 3) * y2Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2) := by
  refine case1_x_of_y2_y3 hx₁ hx₂ hy₂ hy₃ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y2Case1_def, y3Case1_def]; ring

/-- Pointwise equivalence between Model `4.(i)2.3b` and its Case `A.2` system under
`x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i23b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) + (2 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2 +
            (2 / 9 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (y3Case1 (x₁ t) (x₂ t) *
            (3 * a + b * y2Case1 (x₁ t) (x₂ t) + (c / 3) * y2Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i23b_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₂, hy₃⟩ ↦ model4i23b_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₃⟩

/-- Forward ODE reduction for Model `4.(ii)2.3b` to Case `A.2` (`m₁ = 2, m₂ = 3, L = 3`,
`α₁ = 2 a, α₂ = 2 b, α₃ = 2 c, β₁ = 3 a, β₂ = 3 b, β₃ = 3 c, γ = 0`). -/
theorem model4ii23b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
        c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
        c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2)) t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 2 +
          2 * c * y2Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (y3Case2 (x₁ t) (x₂ t) *
          (3 * a + 3 * b * y2Case2 (x₁ t) (x₂ t) + 3 * c * y2Case2 (x₁ t) (x₂ t) ^ 2)) t := by
  refine case2_y2_y3_of_eq hx₁ hx₂ ?_ ?_ <;> · simp only [y2Case2_def, y3Case2_def]; ring

/-- Converse ODE recovery for Model `4.(ii)2.3b` under `x₁ t ^ 3 ≠ x₂ t ^ 3`. -/
theorem model4ii23b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 2 +
        2 * c * y2Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (y3Case2 (x₁ t) (x₂ t) *
        (3 * a + 3 * b * y2Case2 (x₁ t) (x₂ t) + 3 * c * y2Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
        c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
        c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2) := by
  refine case2_x_of_y2_y3 hx₁ hx₂ hy₂ hy₃ hcub_ne ?_ ?_ <;>
    · simp only [y2Case2_def, y3Case2_def]; ring

/-- Pointwise equivalence between Model `4.(ii)2.3b` and its Case `A.2` system under
`x₁ t ^ 3 ≠ x₂ t ^ 3`. -/
theorem model4ii23b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
          c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
          c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 2 +
            2 * c * y2Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (y3Case2 (x₁ t) (x₂ t) *
            (3 * a + 3 * b * y2Case2 (x₁ t) (x₂ t) + 3 * c * y2Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4ii23b_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₂, hy₃⟩ ↦ model4ii23b_x_ode_of_y_ode hcub_ne hx₁ hx₂ hy₂ hy₃⟩

/-- Forward ODE reduction for Model `4.(i)2.3c` to Case `A.2` (`m₁ = 3, m₂ = 2, L = 3`,
`α₁ = 3 a, α₂ = -3 b, α₃ = 3 c, β₁ = 2 a, β₂ = -2 b`, repaired `β₃ = 2 c`, `γ = 0`). -/
theorem model4i23c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t) :
    HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
          3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (y2Case1 (x₁ t) (x₂ t) *
          (2 * a - 2 * b * y3Case1 (x₁ t) (x₂ t) + 2 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case1_y2_y3_of_eq hx₁ hx₂ ?_ ?_).symm <;> · simp only [y2Case1_def, y3Case1_def]; ring

/-- Converse ODE recovery for Model `4.(i)2.3c` (with repaired `β₃ = 2 c`) under `x₁ t ≠ 0` and
`x₁ t ≠ x₂ t`. -/
theorem model4i23c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
        3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (y2Case1 (x₁ t) (x₂ t) *
        (2 * a - 2 * b * y3Case1 (x₁ t) (x₂ t) + 2 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2) := by
  refine case1_x_of_y2_y3 hx₁ hx₂ hy₂ hy₃ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y2Case1_def, y3Case1_def]; ring

/-- Pointwise equivalence between Model `4.(i)2.3c` and its Case `A.2` system (with repaired
`β₃ = 2 c`) under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i23c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
          c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
          c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
            3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (y2Case1 (x₁ t) (x₂ t) *
            (2 * a - 2 * b * y3Case1 (x₁ t) (x₂ t) + 2 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i23c_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₃, hy₂⟩ ↦ model4i23c_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₂⟩

/-- Counterexample on an explicit smooth solution trajectory `t < 1 / 294` with distinct nonzero
zeros showing that the printed value `β₃ = 3 c` for Model `4.(i)2.3c` fails when `c = 1`. -/
theorem model4i23c_printed_beta3_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a b c : ℂ),
      c = 1 ∧
      (∀ t : ℝ, t < (1 / 294 : ℝ) → x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ≠ x₂ t) ∧
      (∀ t : ℝ, t < (1 / 294 : ℝ) →
        HasDerivAt x₁ (x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
          c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t ∧
        HasDerivAt x₂ (x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
          c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t) ∧
      (∀ t : ℝ, t < (1 / 294 : ℝ) →
        ¬ HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (y2Case1 (x₁ t) (x₂ t) *
            (2 * a - 2 * b * y3Case1 (x₁ t) (x₂ t) + 3 * c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) := by
  let uR : ℝ → ℝ := fun s ↦ (1 - 294 * s) ^ (-(1 / 6 : ℝ))
  let x₁ : ℝ → ℂ := fun s ↦ (uR s : ℂ)
  let x₂ : ℝ → ℂ := fun s ↦ (2 : ℂ) * (uR s : ℂ)
  have hu_pos : ∀ t : ℝ, t < (1 / 294 : ℝ) → 0 < uR t := fun t ht ↦
    Real.rpow_pos_of_pos (by linarith) _
  have hu_ne : ∀ t : ℝ, t < (1 / 294 : ℝ) → x₁ t ≠ 0 := fun t ht ↦
    Complex.ofReal_ne_zero.mpr (hu_pos t ht).ne'
  have hu_deriv : ∀ t : ℝ, t < (1 / 294 : ℝ) → HasDerivAt x₁ (49 * x₁ t ^ 7) t := by
    intro t ht
    have h := hasDerivAt_one_sub_mul_rpow (c := 294) (k := 6) (by decide) (t := t) (by linarith)
    convert h using 1
    simp only [x₁, uR, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    norm_num
  have hode : ∀ t : ℝ, t < (1 / 294 : ℝ) →
      HasDerivAt x₁ (x₁ t * (0 + 0 * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        1 * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t ∧
      HasDerivAt x₂ (x₂ t * (0 + 0 * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        1 * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt x₁ (x₁ t * (0 + 0 * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        1 * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t := by
      convert hu_deriv t ht using 1
      simp only [x₂, x₁]; ring
    refine ⟨h1, ?_⟩
    convert h1.const_mul (2 : ℂ) using 1
    simp only [x₂, x₁]; ring
  refine ⟨x₁, x₂, 0, 0, 1, rfl, fun t ht ↦ ?_, hode, ?_⟩
  · refine ⟨hu_ne t ht, mul_ne_zero (by norm_num) (hu_ne t ht), ?_⟩
    intro heq
    apply hu_ne t ht
    linear_combination -heq
  · intro t ht hbad
    have hgood := (model4i23c_y_ode_of_x_ode (hode t ht).1 (hode t ht).2).2
    have heq := hgood.unique hbad
    have hmul : y2Case1 (x₁ t) (x₂ t) * y3Case1 (x₁ t) (x₂ t) ^ 2 = 0 := by
      linear_combination -heq
    have hval : y2Case1 (x₁ t) (x₂ t) * y3Case1 (x₁ t) (x₂ t) ^ 2 = 441 * x₁ t ^ 8 := by
      simp only [y2Case1_def, y3Case1_def, x₂]; ring
    rw [hval] at hmul
    have hx8 : x₁ t ^ 8 = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    exact absurd hx8 (pow_ne_zero 8 (hu_ne t ht))

/-- Forward ODE reduction for Model `4.(ii)2.3c` to Case `A.2` (`m₁ = 3, m₂ = 2, L = 3`,
`α₁ = 3 a, α₂ = -(3 / 2) b, α₃ = (3 / 4) c, β₁ = 2 a, β₂ = -b, β₃ = c / 2, γ = 0`). -/
theorem model4ii23c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
        c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
        c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2)) t) :
    HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
          (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (y2Case2 (x₁ t) (x₂ t) *
          (2 * a - b * y3Case2 (x₁ t) (x₂ t) + (c / 2) * y3Case2 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case2_y2_y3_of_eq hx₁ hx₂ ?_ ?_).symm <;> · simp only [y2Case2_def, y3Case2_def]; ring

/-- Converse ODE recovery for Model `4.(ii)2.3c` under `x₁ t ^ 3 ≠ x₂ t ^ 3`. -/
theorem model4ii23c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
        (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (y2Case2 (x₁ t) (x₂ t) *
        (2 * a - b * y3Case2 (x₁ t) (x₂ t) + (c / 2) * y3Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
        c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
        c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2) := by
  refine case2_x_of_y2_y3 hx₁ hx₂ hy₂ hy₃ hcub_ne ?_ ?_ <;>
    · simp only [y2Case2_def, y3Case2_def]; ring

/-- Pointwise equivalence between Model `4.(ii)2.3c` and its Case `A.2` system under
`x₁ t ^ 3 ≠ x₂ t ^ 3`. -/
theorem model4ii23c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
          c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
          c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
            (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (y2Case2 (x₁ t) (x₂ t) *
            (2 * a - b * y3Case2 (x₁ t) (x₂ t) + (c / 2) * y3Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4ii23c_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₃, hy₂⟩ ↦ model4ii23c_x_ode_of_y_ode hcub_ne hx₁ hx₂ hy₃ hy₂⟩

end Papers.arxiv_1904_00496

end

