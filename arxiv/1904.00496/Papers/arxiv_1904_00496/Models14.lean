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
# Solvable Planar Quartic Models for Pair `(1, 4)` (`arXiv:1904.00496v1`)

Subsections 4.17–4.24 (all 8 solvable dynamical models for coefficient pair $(y_1, y_4)$) of
`arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- Models `4.(i)1.4a`..`4.(ii)1.4d` (`Papers.arxiv_1904_00496.model4i14a_ode_iff` through
  `Papers.arxiv_1904_00496.model4ii14d_ode_iff`).
- `Papers.arxiv_1904_00496.model4i14d_printed_1638_counterexample`: smooth trajectory witness
  refuting `2^{14} b = 1638 b`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Subsections 4.17–4.24, `main.tex:1233–1435`:
Eqs. (44a)–(51), including Eq. (44a) (`4i14a`, `main.tex:1237`), Eq. (46a) (`4i14b`,
`main.tex:1283`), Eq. (47) (`4i14bb`, `main.tex:1316`), Eq. (48) (`4i14c`, `main.tex:1340`),
Eq. (49) (`4ii14c`, `main.tex:1357`), Eq. (50a) (`4i14d`, `main.tex:1376`), and Eq. (51) (`4ii14d`,
`main.tex:1413`)).

## Formalization Notes

- Subsection 4.23, Model `4.(i)1.4d`, line 1404 (`arXiv:1904.00496v1`): `2^{14} b = 16384 b`
  rather than `1638 b` (`model4i14d_printed_1638_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma case1_y1_y4_of_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₁ rhs₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (h₁ : -(3 * dx₁ + dx₂) = rhs₁)
    (h₄ : x₁ t ^ 2 * (3 * x₂ t * dx₁ + x₁ t * dx₂) = rhs₄) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) rhs₁ t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) rhs₄ t :=
  ⟨h₁ ▸ hasDerivAt_y1Case1 hx₁ hx₂, h₄ ▸ hasDerivAt_y4Case1 hx₁ hx₂⟩

private lemma case1_x_of_y1_y4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₄ rhs₁ rhs₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (h₁ : -(x₁ t ^ 3 * dy₁ + dy₄) = 3 * x₁ t ^ 2 * (x₁ t - x₂ t) * rhs₁)
    (h₂ : x₁ t ^ 2 * x₂ t * dy₁ + dy₄ = x₁ t ^ 2 * (x₁ t - x₂ t) * rhs₂) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  obtain ⟨hd₁, hd₂⟩ := case1_dx1_dx2_of_dy1_dy4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx_ne
  rw [hd₁, hd₂, h₁, h₂]
  have hd1 : 3 * x₁ t ^ 2 * (x₁ t - x₂ t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁_ne)) hsub
  exact ⟨mul_div_cancel_left₀ _ hd1,
    mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 2 hx₁_ne) hsub)⟩

private lemma case2_y1_y4_of_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₁ rhs₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (h₁ : -2 * (dx₁ + dx₂) = rhs₁)
    (h₄ : 2 * x₁ t * x₂ t * (x₂ t * dx₁ + x₁ t * dx₂) = rhs₄) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) rhs₁ t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) rhs₄ t :=
  ⟨h₁ ▸ hasDerivAt_y1Case2 hx₁ hx₂, h₄ ▸ hasDerivAt_y4Case2 hx₁ hx₂⟩

private lemma case2_x_of_y1_y4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₄ rhs₁ rhs₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (h₁ : -(x₁ t ^ 2 * x₂ t * dy₁ + dy₄) = 2 * x₁ t * x₂ t * (x₁ t - x₂ t) * rhs₁)
    (h₂ : x₁ t * x₂ t ^ 2 * dy₁ + dy₄ = 2 * x₁ t * x₂ t * (x₁ t - x₂ t) * rhs₂) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  obtain ⟨hd₁, hd₂⟩ := case2_dx1_dx2_of_dy1_dy4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx₂_ne hx_ne
  have hden : 2 * x₁ t * x₂ t * (x₁ t - x₂ t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx₁_ne) hx₂_ne) hsub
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

/-! ### Pair `(1, 4)` models (Subsections 4.17–4.24) -/

/-- Forward ODE reduction for Model `4.(i)1.4a` to Case `A.1` (`m₁ = 1, m₂ = 4, L = 1`,
`α₀ = a, α₁ = b, β₀ = 4 a, β₁ = 1024 b`). -/
theorem model4i14a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + (b / 3) * (243 * x₁ t ^ 4 + 648 * x₁ t ^ 3 * x₂ t -
        106 * (x₁ t * x₂ t) ^ 2 - 16 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4))) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a - b * (243 * x₁ t ^ 4 - 376 * x₁ t ^ 3 * x₂ t -
        106 * (x₁ t * x₂ t) ^ 2 - 16 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4))) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (a * y1Case1 (x₁ t) (x₂ t) + b * y1Case1 (x₁ t) (x₂ t) ^ 5) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (4 * a * y4Case1 (x₁ t) (x₂ t) + 1024 * b * y4Case1 (x₁ t) (x₂ t) ^ 2) t := by
  refine case1_y1_y4_of_eq hx₁ hx₂ ?_ ?_ <;> · simp only [y1Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model `4.(i)1.4a` under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (a * y1Case1 (x₁ t) (x₂ t) + b * y1Case1 (x₁ t) (x₂ t) ^ 5) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (4 * a * y4Case1 (x₁ t) (x₂ t) + 1024 * b * y4Case1 (x₁ t) (x₂ t) ^ 2) t) :
    dx₁ = x₁ t * (a + (b / 3) * (243 * x₁ t ^ 4 + 648 * x₁ t ^ 3 * x₂ t -
        106 * (x₁ t * x₂ t) ^ 2 - 16 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4)) ∧
      dx₂ = x₂ t * (a - b * (243 * x₁ t ^ 4 - 376 * x₁ t ^ 3 * x₂ t -
        106 * (x₁ t * x₂ t) ^ 2 - 16 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4)) := by
  refine case1_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case1_def, y4Case1_def]; ring

/-- Pointwise equivalence between Model `4.(i)1.4a` and its Case `A.1` system under
`x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + (b / 3) * (243 * x₁ t ^ 4 + 648 * x₁ t ^ 3 * x₂ t -
          106 * (x₁ t * x₂ t) ^ 2 - 16 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4)) ∧
        dx₂ = x₂ t * (a - b * (243 * x₁ t ^ 4 - 376 * x₁ t ^ 3 * x₂ t -
          106 * (x₁ t * x₂ t) ^ 2 - 16 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4))) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (a * y1Case1 (x₁ t) (x₂ t) + b * y1Case1 (x₁ t) (x₂ t) ^ 5) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) + 1024 * b * y4Case1 (x₁ t) (x₂ t) ^ 2) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i14a_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₁, hy₄⟩ ↦ model4i14a_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₄⟩

/-- Forward ODE reduction for Model `4.(ii)1.4a` to Case `A.1` (`m₁ = 1, m₂ = 4, L = 1`,
`α₀ = a, α₁ = b / 16, β₀ = 4 a, β₁ = 64 b`). -/
theorem model4ii14a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t ^ 4 + 6 * x₁ t ^ 3 * x₂ t + 16 * (x₁ t * x₂ t) ^ 2 -
        6 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4))) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₂ t ^ 4 + 6 * x₂ t ^ 3 * x₁ t + 16 * (x₁ t * x₂ t) ^ 2 -
        6 * x₂ t * x₁ t ^ 3 - x₁ t ^ 4))) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (a * y1Case2 (x₁ t) (x₂ t) + (b / 16) * y1Case2 (x₁ t) (x₂ t) ^ 5) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (4 * a * y4Case2 (x₁ t) (x₂ t) + 64 * b * y4Case2 (x₁ t) (x₂ t) ^ 2) t := by
  refine case2_y1_y4_of_eq hx₁ hx₂ ?_ ?_ <;> · simp only [y1Case2_def, y4Case2_def]; ring

/-- Converse ODE recovery for Model `4.(ii)1.4a` under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii14a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (a * y1Case2 (x₁ t) (x₂ t) + (b / 16) * y1Case2 (x₁ t) (x₂ t) ^ 5) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (4 * a * y4Case2 (x₁ t) (x₂ t) + 64 * b * y4Case2 (x₁ t) (x₂ t) ^ 2) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 4 + 6 * x₁ t ^ 3 * x₂ t + 16 * (x₁ t * x₂ t) ^ 2 -
        6 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4)) ∧
      dx₂ = x₂ t * (a + b * (x₂ t ^ 4 + 6 * x₂ t ^ 3 * x₁ t + 16 * (x₁ t * x₂ t) ^ 2 -
        6 * x₂ t * x₁ t ^ 3 - x₁ t ^ 4)) := by
  refine case2_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx₂_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case2_def, y4Case2_def]; ring

/-- Pointwise equivalence between Model `4.(ii)1.4a` and its Case `A.1` system under
`x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii14a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 4 + 6 * x₁ t ^ 3 * x₂ t + 16 * (x₁ t * x₂ t) ^ 2 -
          6 * x₁ t * x₂ t ^ 3 - x₂ t ^ 4)) ∧
        dx₂ = x₂ t * (a + b * (x₂ t ^ 4 + 6 * x₂ t ^ 3 * x₁ t + 16 * (x₁ t * x₂ t) ^ 2 -
          6 * x₂ t * x₁ t ^ 3 - x₁ t ^ 4))) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (a * y1Case2 (x₁ t) (x₂ t) + (b / 16) * y1Case2 (x₁ t) (x₂ t) ^ 5) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) + 64 * b * y4Case2 (x₁ t) (x₂ t) ^ 2) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4ii14a_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₁, hy₄⟩ ↦ model4ii14a_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₁ hy₄⟩

/-- Forward ODE reduction for Model `4.(i)1.4b` to Case `A.2` (`m₁ = 1, m₂ = 4, L = 3`) under
`x₁ t ≠ 0`. -/
theorem model4i14b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0)
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) -
        (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) / (3 * x₁ t ^ 2) *
          (b₀ + b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 +
            b₃ * (3 * x₁ t + x₂ t) ^ 3)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) -
        (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) / x₁ t ^ 2 *
          (b₀ + b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 +
            b₃ * (3 * x₁ t + x₂ t) ^ 3)) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (64 * b₀ + (a₀ - 64 * b₁) * y1Case1 (x₁ t) (x₂ t) -
          (a₁ - 64 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
          (a₂ - 64 * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (y4Case1 (x₁ t) (x₂ t) *
            (4 * a₀ - 4 * a₁ * y1Case1 (x₁ t) (x₂ t) + 4 * a₂ * y1Case1 (x₁ t) (x₂ t) ^ 2) +
          b₀ * y1Case1 (x₁ t) (x₂ t) ^ 3 - b₁ * y1Case1 (x₁ t) (x₂ t) ^ 4 +
          b₂ * y1Case1 (x₁ t) (x₂ t) ^ 5 - b₃ * y1Case1 (x₁ t) (x₂ t) ^ 6) t := by
  refine case1_y1_y4_of_eq hx₁ hx₂ ?_ ?_ <;>
    · simp only [y1Case1_def, y4Case1_def]; field_simp; ring

/-- Converse ODE recovery for Model `4.(i)1.4b` under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (64 * b₀ + (a₀ - 64 * b₁) * y1Case1 (x₁ t) (x₂ t) -
        (a₁ - 64 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
        (a₂ - 64 * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (y4Case1 (x₁ t) (x₂ t) *
          (4 * a₀ - 4 * a₁ * y1Case1 (x₁ t) (x₂ t) + 4 * a₂ * y1Case1 (x₁ t) (x₂ t) ^ 2) +
        b₀ * y1Case1 (x₁ t) (x₂ t) ^ 3 - b₁ * y1Case1 (x₁ t) (x₂ t) ^ 4 +
        b₂ * y1Case1 (x₁ t) (x₂ t) ^ 5 - b₃ * y1Case1 (x₁ t) (x₂ t) ^ 6) t) :
    dx₁ = x₁ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) -
        (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) / (3 * x₁ t ^ 2) *
          (b₀ + b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 +
            b₃ * (3 * x₁ t + x₂ t) ^ 3) ∧
      dx₂ = x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) -
        (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) / x₁ t ^ 2 *
          (b₀ + b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 +
            b₃ * (3 * x₁ t + x₂ t) ^ 3) := by
  refine case1_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case1_def, y4Case1_def]; field_simp; ring

/-- Pointwise equivalence between Model `4.(i)1.4b` and its Case `A.2` system under
`x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) -
          (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) / (3 * x₁ t ^ 2) *
            (b₀ + b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 +
              b₃ * (3 * x₁ t + x₂ t) ^ 3) ∧
        dx₂ = x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) -
          (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) / x₁ t ^ 2 *
            (b₀ + b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 +
              b₃ * (3 * x₁ t + x₂ t) ^ 3)) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (64 * b₀ + (a₀ - 64 * b₁) * y1Case1 (x₁ t) (x₂ t) -
            (a₁ - 64 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
            (a₂ - 64 * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (y4Case1 (x₁ t) (x₂ t) *
              (4 * a₀ - 4 * a₁ * y1Case1 (x₁ t) (x₂ t) + 4 * a₂ * y1Case1 (x₁ t) (x₂ t) ^ 2) +
            b₀ * y1Case1 (x₁ t) (x₂ t) ^ 3 - b₁ * y1Case1 (x₁ t) (x₂ t) ^ 4 +
            b₂ * y1Case1 (x₁ t) (x₂ t) ^ 5 - b₃ * y1Case1 (x₁ t) (x₂ t) ^ 6) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i14b_y_ode_of_x_ode hx₁_ne (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₁, hy₄⟩ ↦ model4i14b_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₄⟩

/-- Forward ODE reduction for Model `4.(ii)1.4b` to Case `A.2` (`m₁ = 1, m₂ = 4, L = 3`) under
`x₁ t ≠ 0` and `x₂ t ≠ 0`. -/
theorem model4ii14b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a₀ + a₁ * (x₁ t + x₂ t) + a₂ * (x₁ t + x₂ t) ^ 2) +
        (x₁ t ^ 2 - 4 * x₁ t * x₂ t - x₂ t ^ 2) / (x₁ t * x₂ t) *
          (b₀ + b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 +
            b₃ * (x₁ t + x₂ t) ^ 3)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a₀ + a₁ * (x₁ t + x₂ t) + a₂ * (x₁ t + x₂ t) ^ 2) +
        (x₂ t ^ 2 - 4 * x₁ t * x₂ t - x₁ t ^ 2) / (x₁ t * x₂ t) *
          (b₀ + b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 +
            b₃ * (x₁ t + x₂ t) ^ 3)) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (16 * b₀ + (a₀ - 8 * b₁) * y1Case2 (x₁ t) (x₂ t) +
          (-a₁ / 2 + 4 * b₂) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
          (a₂ / 4 - 2 * b₃) * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (y4Case2 (x₁ t) (x₂ t) *
            (4 * a₀ - 2 * a₁ * y1Case2 (x₁ t) (x₂ t) + a₂ * y1Case2 (x₁ t) (x₂ t) ^ 2) +
          (b₀ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3 - (b₁ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 4 +
          (b₂ / 16) * y1Case2 (x₁ t) (x₂ t) ^ 5 - (b₃ / 32) * y1Case2 (x₁ t) (x₂ t) ^ 6) t := by
  refine case2_y1_y4_of_eq hx₁ hx₂ ?_ ?_ <;>
    · simp only [y1Case2_def, y4Case2_def]; field_simp; ring

/-- Converse ODE recovery for Model `4.(ii)1.4b` under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii14b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (16 * b₀ + (a₀ - 8 * b₁) * y1Case2 (x₁ t) (x₂ t) +
        (-a₁ / 2 + 4 * b₂) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
        (a₂ / 4 - 2 * b₃) * y1Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (y4Case2 (x₁ t) (x₂ t) *
          (4 * a₀ - 2 * a₁ * y1Case2 (x₁ t) (x₂ t) + a₂ * y1Case2 (x₁ t) (x₂ t) ^ 2) +
        (b₀ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3 - (b₁ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 4 +
        (b₂ / 16) * y1Case2 (x₁ t) (x₂ t) ^ 5 - (b₃ / 32) * y1Case2 (x₁ t) (x₂ t) ^ 6) t) :
    dx₁ = x₁ t * (a₀ + a₁ * (x₁ t + x₂ t) + a₂ * (x₁ t + x₂ t) ^ 2) +
        (x₁ t ^ 2 - 4 * x₁ t * x₂ t - x₂ t ^ 2) / (x₁ t * x₂ t) *
          (b₀ + b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 +
            b₃ * (x₁ t + x₂ t) ^ 3) ∧
      dx₂ = x₂ t * (a₀ + a₁ * (x₁ t + x₂ t) + a₂ * (x₁ t + x₂ t) ^ 2) +
        (x₂ t ^ 2 - 4 * x₁ t * x₂ t - x₁ t ^ 2) / (x₁ t * x₂ t) *
          (b₀ + b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 +
            b₃ * (x₁ t + x₂ t) ^ 3) := by
  refine case2_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx₂_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case2_def, y4Case2_def]; field_simp; ring

/-- Pointwise equivalence between Model `4.(ii)1.4b` and its Case `A.2` system under
`x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii14b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a₀ + a₁ * (x₁ t + x₂ t) + a₂ * (x₁ t + x₂ t) ^ 2) +
          (x₁ t ^ 2 - 4 * x₁ t * x₂ t - x₂ t ^ 2) / (x₁ t * x₂ t) *
            (b₀ + b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 +
              b₃ * (x₁ t + x₂ t) ^ 3) ∧
        dx₂ = x₂ t * (a₀ + a₁ * (x₁ t + x₂ t) + a₂ * (x₁ t + x₂ t) ^ 2) +
          (x₂ t ^ 2 - 4 * x₁ t * x₂ t - x₁ t ^ 2) / (x₁ t * x₂ t) *
            (b₀ + b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 +
              b₃ * (x₁ t + x₂ t) ^ 3)) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (16 * b₀ + (a₀ - 8 * b₁) * y1Case2 (x₁ t) (x₂ t) +
            (-a₁ / 2 + 4 * b₂) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
            (a₂ / 4 - 2 * b₃) * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (y4Case2 (x₁ t) (x₂ t) *
              (4 * a₀ - 2 * a₁ * y1Case2 (x₁ t) (x₂ t) + a₂ * y1Case2 (x₁ t) (x₂ t) ^ 2) +
            (b₀ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3 - (b₁ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 4 +
            (b₂ / 16) * y1Case2 (x₁ t) (x₂ t) ^ 5 - (b₃ / 32) * y1Case2 (x₁ t) (x₂ t) ^ 6) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4ii14b_y_ode_of_x_ode hx₁_ne hx₂_ne (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₁, hy₄⟩ ↦ model4ii14b_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₁ hy₄⟩

/-- Forward ODE reduction for Model `4.(i)1.4c` to Case `A.2` (`m₁ = 4, m₂ = 1, L = 3`,
`α₁ = 4 a, α₂ = 4 b, α₃ = 4 c, β₁ = a, β₂ = b, β₃ = c, γ = 0`). -/
theorem model4i14c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t ^ 3 * x₂ t) + c * (x₁ t ^ 3 * x₂ t) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t ^ 3 * x₂ t) + c * (x₁ t ^ 3 * x₂ t) ^ 2)) t) :
    HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
          4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (y1Case1 (x₁ t) (x₂ t) *
          (a + b * y4Case1 (x₁ t) (x₂ t) + c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case1_y1_y4_of_eq hx₁ hx₂ ?_ ?_).symm <;> · simp only [y1Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model `4.(i)1.4c` under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
        4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (y1Case1 (x₁ t) (x₂ t) *
        (a + b * y4Case1 (x₁ t) (x₂ t) + c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 3 * x₂ t) + c * (x₁ t ^ 3 * x₂ t) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t ^ 3 * x₂ t) + c * (x₁ t ^ 3 * x₂ t) ^ 2) := by
  refine case1_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case1_def, y4Case1_def]; ring

/-- Pointwise equivalence between Model `4.(i)1.4c` and its Case `A.2` system under
`x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 3 * x₂ t) + c * (x₁ t ^ 3 * x₂ t) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t ^ 3 * x₂ t) + c * (x₁ t ^ 3 * x₂ t) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
            4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (y1Case1 (x₁ t) (x₂ t) *
            (a + b * y4Case1 (x₁ t) (x₂ t) + c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i14c_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₄, hy₁⟩ ↦ model4i14c_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₄ hy₁⟩

/-- Forward ODE reduction for Model `4.(ii)1.4c` to Case `A.2` (`m₁ = 4, m₂ = 1, L = 3`,
`α₁ = 4 a, α₂ = 4 b, α₃ = 4 c, β₁ = a, β₂ = b, β₃ = c, γ = 0`). -/
theorem model4ii14c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t * x₂ t) ^ 2 + c * ((x₁ t * x₂ t) ^ 2) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t * x₂ t) ^ 2 + c * ((x₁ t * x₂ t) ^ 2) ^ 2)) t) :
    HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
          4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (y1Case2 (x₁ t) (x₂ t) *
          (a + b * y4Case2 (x₁ t) (x₂ t) + c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case2_y1_y4_of_eq hx₁ hx₂ ?_ ?_).symm <;> · simp only [y1Case2_def, y4Case2_def]; ring

/-- Converse ODE recovery for Model `4.(ii)1.4c` under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii14c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
        4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (y1Case2 (x₁ t) (x₂ t) *
        (a + b * y4Case2 (x₁ t) (x₂ t) + c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t * x₂ t) ^ 2 + c * ((x₁ t * x₂ t) ^ 2) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t * x₂ t) ^ 2 + c * ((x₁ t * x₂ t) ^ 2) ^ 2) := by
  refine case2_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx₂_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case2_def, y4Case2_def]; ring

/-- Pointwise equivalence between Model `4.(ii)1.4c` and its Case `A.2` system under
`x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii14c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t * x₂ t) ^ 2 + c * ((x₁ t * x₂ t) ^ 2) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t * x₂ t) ^ 2 + c * ((x₁ t * x₂ t) ^ 2) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
            4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (y1Case2 (x₁ t) (x₂ t) *
            (a + b * y4Case2 (x₁ t) (x₂ t) + c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4ii14c_y_ode_of_x_ode (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₄, hy₁⟩ ↦ model4ii14c_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₄ hy₁⟩

/-- Forward ODE reduction for Model `4.(i)1.4d` to Case `A.3.3` (`m₁ = 1, m₂ = 4`,
`α₀ = -64 a`, repaired `α₁ = 16384 b`, `β₀ = -a`, `β₁ = b`) under `x₁ t ≠ 0`. -/
theorem model4i14d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0)
    (hx₁ : HasDerivAt x₁
      ((3 * x₁ t ^ 2)⁻¹ *
        (a * (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) +
          b * (2187 * x₁ t ^ 6 - 9094 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
            1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
            22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6))) t)
    (hx₂ : HasDerivAt x₂
      ((x₁ t ^ 2)⁻¹ *
        (a * (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) -
          b * (2187 * x₁ t ^ 6 + 7290 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
            1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
            22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6))) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-64 * a + 16384 * b * y4Case1 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (-a * y1Case1 (x₁ t) (x₂ t) ^ 3 + b * y1Case1 (x₁ t) (x₂ t) ^ 7) t := by
  refine case1_y1_y4_of_eq hx₁ hx₂ ?_ ?_ <;>
    · simp only [y1Case1_def, y4Case1_def]; field_simp; ring

/-- Converse ODE recovery for Model `4.(i)1.4d` (with repaired `α₁ = 16384 b`) under
`x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (-64 * a + 16384 * b * y4Case1 (x₁ t) (x₂ t)) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (-a * y1Case1 (x₁ t) (x₂ t) ^ 3 + b * y1Case1 (x₁ t) (x₂ t) ^ 7) t) :
    dx₁ = (3 * x₁ t ^ 2)⁻¹ *
        (a * (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) +
          b * (2187 * x₁ t ^ 6 - 9094 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
            1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
            22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6)) ∧
      dx₂ = (x₁ t ^ 2)⁻¹ *
        (a * (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) -
          b * (2187 * x₁ t ^ 6 + 7290 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
            1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
            22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6)) := by
  refine case1_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case1_def, y4Case1_def]; field_simp; ring

/-- Pointwise equivalence between Model `4.(i)1.4d` and its Case `A.3.3` system (with repaired
`α₁ = 16384 b`) under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i14d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = (3 * x₁ t ^ 2)⁻¹ *
          (a * (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) +
            b * (2187 * x₁ t ^ 6 - 9094 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
              1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
              22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6)) ∧
        dx₂ = (x₁ t ^ 2)⁻¹ *
          (a * (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) -
            b * (2187 * x₁ t ^ 6 + 7290 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
              1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
              22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6))) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-64 * a + 16384 * b * y4Case1 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (-a * y1Case1 (x₁ t) (x₂ t) ^ 3 + b * y1Case1 (x₁ t) (x₂ t) ^ 7) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4i14d_y_ode_of_x_ode hx₁_ne (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₁, hy₄⟩ ↦ model4i14d_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₄⟩

/-- Counterexample on an explicit smooth solution trajectory `t < 1 / 3` with distinct nonzero
zeros showing that the printed value `α₁ = 1638 b` for Model `4.(i)1.4d` fails when `b = 1`. -/
theorem model4i14d_printed_1638_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a b : ℂ),
      b = 1 ∧
      (∀ t : ℝ, t < (1 / 3 : ℝ) → x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ≠ x₂ t) ∧
      (∀ t : ℝ, t < (1 / 3 : ℝ) →
        HasDerivAt x₁ ((3 * x₁ t ^ 2)⁻¹ *
          (a * (37 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) +
            b * (2187 * x₁ t ^ 6 - 9094 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
              1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
              22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6))) t ∧
        HasDerivAt x₂ ((x₁ t ^ 2)⁻¹ *
          (a * (27 * x₁ t ^ 2 - 10 * x₁ t * x₂ t - x₂ t ^ 2) -
            b * (2187 * x₁ t ^ 6 + 7290 * x₁ t ^ 5 * x₂ t - 3991 * x₁ t ^ 4 * x₂ t ^ 2 -
              1156 * (x₁ t * x₂ t) ^ 3 - 211 * x₁ t ^ 2 * x₂ t ^ 4 -
              22 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6))) t) ∧
      (∀ t : ℝ, t < (1 / 3 : ℝ) →
        ¬ HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-64 * a + 1638 * b * y4Case1 (x₁ t) (x₂ t)) t) := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hr2 : r ^ 2 = 2 := by
    have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h' : (((Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := congrArg Complex.ofReal h
    simpa only [r, Complex.ofReal_pow, Complex.ofReal_ofNat] using h'
  have hIr : (Complex.I * r) ^ 2 = -2 := by rw [mul_pow, Complex.I_sq, hr2]; norm_num
  let c₁ : ℂ := (1 + Complex.I * r) / 48
  let c₂ : ℂ := (-5 - Complex.I * r) / 16
  let uR : ℝ → ℝ := fun s ↦ (1 - 3 * s) ^ (-(1 / 3 : ℝ))
  let u : ℝ → ℂ := fun s ↦ (uR s : ℂ)
  let x₁ : ℝ → ℂ := fun s ↦ c₁ * u s
  let x₂ : ℝ → ℂ := fun s ↦ c₂ * u s
  have hc1_ne : c₁ ≠ 0 := by
    intro h0
    have hmul : ((1 - Complex.I * r) / 48) * c₁ = 0 := by rw [h0, mul_zero]
    have h3 : ((1 - Complex.I * r) / 48) * c₁ = 1 / 768 := by
      simp only [c₁]; linear_combination (-1 / 2304 : ℂ) * hIr
    norm_num [h3] at hmul
  have hc2_ne : c₂ ≠ 0 := by
    intro h0
    have hmul : ((-5 + Complex.I * r) / 16) * c₂ = 0 := by rw [h0, mul_zero]
    have h27 : ((-5 + Complex.I * r) / 16) * c₂ = 27 / 256 := by
      simp only [c₂]; linear_combination (-1 / 256 : ℂ) * hIr
    norm_num [h27] at hmul
  have hdiff_ne : c₁ - c₂ ≠ 0 := by
    intro h0
    have hmul : (4 - Complex.I * r) * (c₁ - c₂) = 0 := by rw [h0, mul_zero]
    have h18 : (4 - Complex.I * r) * (c₁ - c₂) = 3 / 2 := by
      simp only [c₁, c₂]; linear_combination (-1 / 12 : ℂ) * hIr
    norm_num [h18] at hmul
  have hk1 : -(3 * c₁ + c₂) = (1 / 4 : ℂ) := by simp only [c₁, c₂]; ring
  have hk4 : c₁ ^ 3 * c₂ = (1 / 65536 : ℂ) := by
    simp only [c₁, c₂]
    have hIr3 : (Complex.I * r) ^ 3 = -2 * (Complex.I * r) := by rw [pow_succ, hIr]
    have hIr4 : (Complex.I * r) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hIr]; norm_num
    have h1 : ((1 + Complex.I * r) / 48) ^ 3 * ((-5 - Complex.I * r) / 16) =
        (-5 - 16 * (Complex.I * r) - 18 * (Complex.I * r) ^ 2 - 8 * (Complex.I * r) ^ 3 -
          (Complex.I * r) ^ 4) / (48 ^ 3 * 16) := by ring
    rw [h1, hIr, hIr3, hIr4]
    ring
  have hu_pos : ∀ t : ℝ, t < (1 / 3 : ℝ) → 0 < uR t := fun t ht ↦
    Real.rpow_pos_of_pos (by linarith) _
  have hu_ne : ∀ t : ℝ, t < (1 / 3 : ℝ) → u t ≠ 0 := fun t ht ↦
    Complex.ofReal_ne_zero.mpr (hu_pos t ht).ne'
  have hu_deriv : ∀ t : ℝ, t < (1 / 3 : ℝ) → HasDerivAt u (u t ^ 4) t := by
    intro t ht
    have h := hasDerivAt_one_sub_mul_rpow (c := 3) (k := 3) (by decide) (t := t) (by linarith)
    convert h using 1
    simp only [u, uR, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    norm_num
  have hnz : ∀ t : ℝ, t < (1 / 3 : ℝ) → x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ≠ x₂ t := by
    intro t ht
    refine ⟨mul_ne_zero hc1_ne (hu_ne t ht), mul_ne_zero hc2_ne (hu_ne t ht), ?_⟩
    intro heq
    apply mul_ne_zero hdiff_ne (hu_ne t ht)
    simpa [x₁, x₂, sub_mul] using sub_eq_zero.mpr heq
  have hy1_val : ∀ s : ℝ, y1Case1 (x₁ s) (x₂ s) = (1 / 4 : ℂ) * u s := fun s ↦ by
    rw [y1Case1_def]
    calc
      -(3 * (c₁ * u s) + c₂ * u s) = -(3 * c₁ + c₂) * u s := by ring
      _ = (1 / 4 : ℂ) * u s := by rw [hk1]
  have hy4_val : ∀ s : ℝ, y4Case1 (x₁ s) (x₂ s) = (1 / 65536 : ℂ) * u s ^ 4 := fun s ↦ by
    rw [y4Case1_def]
    calc
      (c₁ * u s) ^ 3 * (c₂ * u s) = (c₁ ^ 3 * c₂) * u s ^ 4 := by ring
      _ = (1 / 65536 : ℂ) * u s ^ 4 := by rw [hk4]
  have hy1_deriv : ∀ t : ℝ, t < (1 / 3 : ℝ) →
      HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-64 * (0 : ℂ) + 16384 * (1 : ℂ) * y4Case1 (x₁ t) (x₂ t)) t := by
    intro t ht
    convert (hu_deriv t ht).const_mul (1 / 4 : ℂ) using 1
    · ext s; exact hy1_val s
    · rw [hy4_val t]; ring
  have hy4_deriv : ∀ t : ℝ, t < (1 / 3 : ℝ) →
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (-(0 : ℂ) * y1Case1 (x₁ t) (x₂ t) ^ 3 + (1 : ℂ) * y1Case1 (x₁ t) (x₂ t) ^ 7) t := by
    intro t ht
    convert ((hu_deriv t ht).pow 4).const_mul (1 / 65536 : ℂ) using 1
    · ext s; simp only [Pi.pow_apply]; exact hy4_val s
    · rw [hy1_val t]
      simp only [Nat.cast_ofNat, show 4 - 1 = 3 from rfl]
      ring
  refine ⟨x₁, x₂, 0, 1, rfl, hnz, ?_, ?_⟩
  · intro t ht
    have hdx₁ : HasDerivAt x₁ (c₁ * u t ^ 4) t := (hu_deriv t ht).const_mul c₁
    have hdx₂ : HasDerivAt x₂ (c₂ * u t ^ 4) t := (hu_deriv t ht).const_mul c₂
    obtain ⟨hx1_ne, _, hx_ne⟩ := hnz t ht
    obtain ⟨e₁, e₂⟩ := model4i14d_x_ode_of_y_ode hx1_ne hx_ne hdx₁ hdx₂
      (hy1_deriv t ht) (hy4_deriv t ht)
    exact ⟨e₁ ▸ hdx₁, e₂ ▸ hdx₂⟩
  · intro t ht hbad
    have heq := (hy1_deriv t ht).unique hbad
    rw [hy4_val t] at heq
    have hu4 : u t ^ 4 = 0 := by linear_combination (32768 / 7373 : ℂ) * heq
    exact absurd hu4 (pow_ne_zero 4 (hu_ne t ht))

/-- Forward ODE reduction for Model `4.(ii)1.4d` to Case `A.3.3` (`m₁ = 1, m₂ = 4`,
`α₀ = 16 a, α₁ = 256 b, β₀ = a / 4, β₁ = b / 64`) under `x₁ t ≠ 0` and `x₂ t ≠ 0`. -/
theorem model4ii14d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁
      ((x₁ t * x₂ t)⁻¹ *
        (a * (x₁ t ^ 2 - 4 * x₁ t * x₂ t - x₂ t ^ 2) +
          b * (x₁ t ^ 6 + 8 * x₁ t ^ 5 * x₂ t + 29 * x₁ t ^ 4 * x₂ t ^ 2 -
            64 * (x₁ t * x₂ t) ^ 3 - 29 * x₁ t ^ 2 * x₂ t ^ 4 -
            8 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6))) t)
    (hx₂ : HasDerivAt x₂
      ((x₁ t * x₂ t)⁻¹ *
        (a * (x₂ t ^ 2 - 4 * x₁ t * x₂ t - x₁ t ^ 2) +
          b * (x₂ t ^ 6 + 8 * x₂ t ^ 5 * x₁ t + 29 * x₂ t ^ 4 * x₁ t ^ 2 -
            64 * (x₁ t * x₂ t) ^ 3 - 29 * x₂ t ^ 2 * x₁ t ^ 4 -
            8 * x₂ t * x₁ t ^ 5 - x₁ t ^ 6))) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (16 * a + 256 * b * y4Case2 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        ((a / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3 + (b / 64) * y1Case2 (x₁ t) (x₂ t) ^ 7) t := by
  refine case2_y1_y4_of_eq hx₁ hx₂ ?_ ?_ <;>
    · simp only [y1Case2_def, y4Case2_def]; field_simp; ring

/-- Converse ODE recovery for Model `4.(ii)1.4d` under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ≠ x₂ t`. -/
theorem model4ii14d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (16 * a + 256 * b * y4Case2 (x₁ t) (x₂ t)) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      ((a / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3 + (b / 64) * y1Case2 (x₁ t) (x₂ t) ^ 7) t) :
    dx₁ = (x₁ t * x₂ t)⁻¹ *
        (a * (x₁ t ^ 2 - 4 * x₁ t * x₂ t - x₂ t ^ 2) +
          b * (x₁ t ^ 6 + 8 * x₁ t ^ 5 * x₂ t + 29 * x₁ t ^ 4 * x₂ t ^ 2 -
            64 * (x₁ t * x₂ t) ^ 3 - 29 * x₁ t ^ 2 * x₂ t ^ 4 -
            8 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6)) ∧
      dx₂ = (x₁ t * x₂ t)⁻¹ *
        (a * (x₂ t ^ 2 - 4 * x₁ t * x₂ t - x₁ t ^ 2) +
          b * (x₂ t ^ 6 + 8 * x₂ t ^ 5 * x₁ t + 29 * x₂ t ^ 4 * x₁ t ^ 2 -
            64 * (x₁ t * x₂ t) ^ 3 - 29 * x₂ t ^ 2 * x₁ t ^ 4 -
            8 * x₂ t * x₁ t ^ 5 - x₁ t ^ 6)) := by
  refine case2_x_of_y1_y4 hx₁ hx₂ hy₁ hy₄ hx₁_ne hx₂_ne hx_ne ?_ ?_ <;>
    · simp only [y1Case2_def, y4Case2_def]; field_simp; ring

/-- Pointwise equivalence between Model `4.(ii)1.4d` and its Case `A.3.3` system under
`x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t ≠ x₂ t`. -/
theorem model4ii14d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = (x₁ t * x₂ t)⁻¹ *
          (a * (x₁ t ^ 2 - 4 * x₁ t * x₂ t - x₂ t ^ 2) +
            b * (x₁ t ^ 6 + 8 * x₁ t ^ 5 * x₂ t + 29 * x₁ t ^ 4 * x₂ t ^ 2 -
              64 * (x₁ t * x₂ t) ^ 3 - 29 * x₁ t ^ 2 * x₂ t ^ 4 -
              8 * x₁ t * x₂ t ^ 5 - x₂ t ^ 6)) ∧
        dx₂ = (x₁ t * x₂ t)⁻¹ *
          (a * (x₂ t ^ 2 - 4 * x₁ t * x₂ t - x₁ t ^ 2) +
            b * (x₂ t ^ 6 + 8 * x₂ t ^ 5 * x₁ t + 29 * x₂ t ^ 4 * x₁ t ^ 2 -
              64 * (x₁ t * x₂ t) ^ 3 - 29 * x₂ t ^ 2 * x₁ t ^ 4 -
              8 * x₂ t * x₁ t ^ 5 - x₁ t ^ 6))) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (16 * a + 256 * b * y4Case2 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          ((a / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3 + (b / 64) * y1Case2 (x₁ t) (x₂ t) ^ 7) t) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ model4ii14d_y_ode_of_x_ode hx₁_ne hx₂_ne (h₁ ▸ hx₁) (h₂ ▸ hx₂),
    fun ⟨hy₁, hy₄⟩ ↦ model4ii14d_x_ode_of_y_ode hx₁_ne hx₂_ne hx_ne hx₁ hx₂ hy₁ hy₄⟩

end Papers.arxiv_1904_00496

end

