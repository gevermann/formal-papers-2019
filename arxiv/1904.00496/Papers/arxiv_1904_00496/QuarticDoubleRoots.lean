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

public import Papers.arxiv_1904_00496.MultipleZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quartic Polynomials with Two Double Zeros (`arXiv:1904.00496v1`)

Case (ii) ($N = 2, M = 4, \mu_1 = \mu_2 = 2$) of Subsection 3.2 and Appendix B of
`arXiv:1904.00496v1`: descending coefficients `y1Case2`–`y4Case2` linked to `monicPolyWithZeros`
and `polyCoeff`, linear derivative constraints, all 12 Appendix B elimination identities, all 6
derivative-inversion pairs (with counterexample for the `(1, 3)` sign), and all 6 algebraic
recovery equations, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.y1Case2`–`Papers.arxiv_1904_00496.y4Case2`,
  `Papers.arxiv_1904_00496.poly_case2_eq`,
  `Papers.arxiv_1904_00496.monicPolyWithZeros_two_two_eq`,
  `Papers.arxiv_1904_00496.polyCoeff_two_two_eq`.
- `Papers.arxiv_1904_00496.hasDerivAt_y1Case2`–`Papers.arxiv_1904_00496.hasDerivAt_y4Case2`,
  `Papers.arxiv_1904_00496.case2_ydot_constraint_x1`,
  `Papers.arxiv_1904_00496.case2_ydot_constraint_x2`.
- `Papers.arxiv_1904_00496.case2_dy1_of_dy2_dy3` through
  `Papers.arxiv_1904_00496.case2_dy4_of_dy2_dy3`.
- `Papers.arxiv_1904_00496.case2_dx1_dx2_of_dy1_dy2`,
  `Papers.arxiv_1904_00496.case2_dx1_dx2_of_dy1_dy3` (repaired `- dy₃` sign),
  `Papers.arxiv_1904_00496.case2_dx2_of_dy1_dy3_printed_counterexample`,
  `Papers.arxiv_1904_00496.case2_dx1_dx2_of_dy1_dy4` through
  `Papers.arxiv_1904_00496.case2_dx1_dx2_of_dy3_dy4`.
- `Papers.arxiv_1904_00496.case2_recovery_y1_y2` through
  `Papers.arxiv_1904_00496.case2_recovery_y3_y4`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`):
- Subsection 3.2 (Eq. (24a) (`M4N2mu22ym`, `main.tex:691`), Remark 3.2-1 (`main.tex:698`),
  Eq. (24b) (`main.tex:702`), and all 6 derivative-inversion pairs, Eqs. (25a)–(25f)
  (`M4N2mu22x12dot`, `main.tex:710–748`)).
- Appendix B Case (ii) (all 12 elimination identities, Eqs. (102a)–(102d), `main.tex:2536–2570`).

## Formalization Notes

- Subsection 3.2, pair `(1, 3)`, line 719 (`arXiv:1904.00496v1`): the printed numerator
  `x₂(x₂ + 2 x₁) dy₁ + dy₃` for `dx₂` is repaired to `x₂(x₂ + 2 x₁) dy₁ - dy₃`
  (`case2_dx1_dx2_of_dy1_dy3`, `case2_dx2_of_dy1_dy3_printed_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

/-- First coefficient `y₁ = -2 (x₁ + x₂)` of `(z - x₁)^2 (z - x₂)^2`. -/
def y1Case2 (x₁ x₂ : ℂ) : ℂ := -2 * (x₁ + x₂)

/-- Second coefficient `y₂ = x₁^2 + x₂^2 + 4 x₁ x₂` of `(z - x₁)^2 (z - x₂)^2`. -/
def y2Case2 (x₁ x₂ : ℂ) : ℂ := x₁ ^ 2 + x₂ ^ 2 + 4 * x₁ * x₂

/-- Third coefficient `y₃ = -2 x₁ x₂ (x₁ + x₂)` of `(z - x₁)^2 (z - x₂)^2`. -/
def y3Case2 (x₁ x₂ : ℂ) : ℂ := -2 * x₁ * x₂ * (x₁ + x₂)

/-- Fourth coefficient `y₄ = (x₁ x₂)^2` of `(z - x₁)^2 (z - x₂)^2`. -/
def y4Case2 (x₁ x₂ : ℂ) : ℂ := (x₁ * x₂) ^ 2

lemma y1Case2_def (x₁ x₂ : ℂ) : y1Case2 x₁ x₂ = -2 * (x₁ + x₂) := by rfl
lemma y2Case2_def (x₁ x₂ : ℂ) : y2Case2 x₁ x₂ = x₁ ^ 2 + x₂ ^ 2 + 4 * x₁ * x₂ := by rfl
lemma y3Case2_def (x₁ x₂ : ℂ) : y3Case2 x₁ x₂ = -2 * x₁ * x₂ * (x₁ + x₂) := by rfl
lemma y4Case2_def (x₁ x₂ : ℂ) : y4Case2 x₁ x₂ = (x₁ * x₂) ^ 2 := by rfl

/-- Monic quartic expansion `(X - C x₁)^2 (X - C x₂)^2` in terms of `y1Case2`–`y4Case2`. -/
theorem poly_case2_eq (x₁ x₂ : ℂ) :
    (Polynomial.X - Polynomial.C x₁) ^ 2 * (Polynomial.X - Polynomial.C x₂) ^ 2 =
      Polynomial.X ^ 4 + Polynomial.C (y1Case2 x₁ x₂) * Polynomial.X ^ 3 +
        Polynomial.C (y2Case2 x₁ x₂) * Polynomial.X ^ 2 +
        Polynomial.C (y3Case2 x₁ x₂) * Polynomial.X + Polynomial.C (y4Case2 x₁ x₂) := by
  simp only [y1Case2_def, y2Case2_def, y3Case2_def, y4Case2_def, map_neg, map_add, map_mul,
    map_pow, map_ofNat]
  ring

/-- Time derivative of `y1Case2 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y1Case2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-2 * (dx₁ + dx₂)) t := by
  convert (hx₁.add hx₂).const_mul (-2 : ℂ) using 1
  ext s; rfl

/-- Time derivative of `y2Case2 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y2Case2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (2 * ((x₁ t + 2 * x₂ t) * dx₁ + (2 * x₁ t + x₂ t) * dx₂)) t := by
  have h := ((hx₁.pow 2).add (hx₂.pow 2)).add ((hx₁.const_mul (4 : ℂ)).mul hx₂)
  convert h using 1
  · ext s; rfl
  · simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    ring

/-- Time derivative of `y3Case2 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y3Case2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (-2 * (x₂ t * (2 * x₁ t + x₂ t) * dx₁ + x₁ t * (x₁ t + 2 * x₂ t) * dx₂)) t := by
  have h := ((hx₁.const_mul (-2 : ℂ)).mul hx₂).mul (hx₁.add hx₂)
  convert h using 1
  · ext s; rfl
  · simp only [Pi.add_apply, Pi.mul_apply]
    ring

/-- Time derivative of `y4Case2 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y4Case2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (2 * x₁ t * x₂ t * (x₂ t * dx₁ + x₁ t * dx₂)) t := by
  have h := (hx₁.mul hx₂).pow 2
  convert h using 1
  · ext s; rfl
  · simp only [Pi.mul_apply, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    ring

/-- First linear constraint `dy₁ x₁^3 + dy₂ x₁^2 + dy₃ x₁ + dy₄ = 0` for `(2, 2)`
multiplicity trajectories. -/
theorem case2_ydot_constraint_x1 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t) :
    dy₁ * x₁ t ^ 3 + dy₂ * x₁ t ^ 2 + dy₃ * x₁ t + dy₄ = 0 := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  ring

/-- Second linear constraint `dy₁ x₂^3 + dy₂ x₂^2 + dy₃ x₂ + dy₄ = 0` for `(2, 2)`
multiplicity trajectories. -/
theorem case2_ydot_constraint_x2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t) :
    dy₁ * x₂ t ^ 3 + dy₂ * x₂ t ^ 2 + dy₃ * x₂ t + dy₄ = 0 := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  ring

/-! #### Appendix B Case (ii): all 12 coefficient-derivative elimination identities -/

/-- Expression for `dy₁` in terms of `dy₂, dy₃` in the `(2, 2)` case. -/
theorem case2_dy1_of_dy2_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hq_ne : x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2 ≠ 0) :
    dy₁ = -((x₁ t + x₂ t) * dy₂ + dy₃) / (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂)]
  rw [eq_div_iff hq_ne]
  ring

/-- Expression for `dy₁` in terms of `dy₂, dy₄` in the `(2, 2)` case. -/
theorem case2_dy1_of_dy2_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hs_ne : x₁ t + x₂ t ≠ 0) :
    dy₁ = -(x₁ t * x₂ t * dy₂ - dy₄) / (x₁ t * x₂ t * (x₁ t + x₂ t)) := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₁` in terms of `dy₃, dy₄` in the `(2, 2)` case. -/
theorem case2_dy1_of_dy3_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) :
    dy₁ = (x₁ t * x₂ t * dy₃ + (x₁ t + x₂ t) * dy₄) / (x₁ t * x₂ t) ^ 2 := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₂` in terms of `dy₁, dy₃` in the `(2, 2)` case. -/
theorem case2_dy2_of_dy1_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hs_ne : x₁ t + x₂ t ≠ 0) :
    dy₂ = -((x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) * dy₁ + dy₃) / (x₁ t + x₂ t) := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₂` in terms of `dy₁, dy₄` in the `(2, 2)` case. -/
theorem case2_dy2_of_dy1_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) :
    dy₂ = -(x₁ t * x₂ t * (x₁ t + x₂ t) * dy₁ - dy₄) / (x₁ t * x₂ t) := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₂` in terms of `dy₃, dy₄` in the `(2, 2)` case. -/
theorem case2_dy2_of_dy3_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) :
    dy₂ = -(x₁ t * x₂ t * (x₁ t + x₂ t) * dy₃ +
      (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) * dy₄) / (x₁ t * x₂ t) ^ 2 := by
  rw [hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₃` in terms of `dy₁, dy₂` in the `(2, 2)` case. -/
theorem case2_dy3_of_dy1_dy2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t) :
    dy₃ = -(x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) * dy₁ - (x₁ t + x₂ t) * dy₂ := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂)]
  ring

/-- Expression for `dy₃` in terms of `dy₁, dy₄` in the `(2, 2)` case. -/
theorem case2_dy3_of_dy1_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) :
    dy₃ = ((x₁ t * x₂ t) ^ 2 * dy₁ - (x₁ t + x₂ t) * dy₄) / (x₁ t * x₂ t) := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₃` in terms of `dy₂, dy₄` in the `(2, 2)` case. -/
theorem case2_dy3_of_dy2_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hs_ne : x₁ t + x₂ t ≠ 0) :
    dy₃ = -((x₁ t * x₂ t) ^ 2 * dy₂ +
      (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) * dy₄) / (x₁ t * x₂ t * (x₁ t + x₂ t)) := by
  rw [hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₄` in terms of `dy₁, dy₂` in the `(2, 2)` case. -/
theorem case2_dy4_of_dy1_dy2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t) :
    dy₄ = x₁ t * x₂ t * (x₁ t + x₂ t) * dy₁ + x₁ t * x₂ t * dy₂ := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  ring

/-- Expression for `dy₄` in terms of `dy₁, dy₃` in the `(2, 2)` case. -/
theorem case2_dy4_of_dy1_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hs_ne : x₁ t + x₂ t ≠ 0) :
    dy₄ = ((x₁ t * x₂ t) ^ 2 * dy₁ - x₁ t * x₂ t * dy₃) / (x₁ t + x₂ t) := by
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₄` in terms of `dy₂, dy₃` in the `(2, 2)` case. -/
theorem case2_dy4_of_dy2_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hq_ne : x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2 ≠ 0) :
    dy₄ = -((x₁ t * x₂ t) ^ 2 * dy₂ + x₁ t * x₂ t * (x₁ t + x₂ t) * dy₃) /
      (x₁ t ^ 2 + x₁ t * x₂ t + x₂ t ^ 2) := by
  rw [hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  rw [eq_div_iff hq_ne]
  ring

/-! #### Case (ii) derivative-inversion formulas (all 6 coefficient pairs) -/

/-- Derivative inversion from pair `(dy₁, dy₂)` in the `(2, 2)` case. -/
theorem case2_dx1_dx2_of_dy1_dy2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -((2 * x₁ t + x₂ t) * dy₁ + dy₂) / (2 * (x₁ t - x₂ t)) ∧
      dx₂ = ((x₁ t + 2 * x₂ t) * dy₁ + dy₂) / (2 * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₁, dy₃)` in the `(2, 2)` case (repaired `- dy₃` sign in
the `dx₂` numerator). -/
theorem case2_dx1_dx2_of_dy1_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) :
    dx₁ = -(x₁ t * (x₁ t + 2 * x₂ t) * dy₁ - dy₃) / (2 * (x₁ t ^ 2 - x₂ t ^ 2)) ∧
      dx₂ = (x₂ t * (x₂ t + 2 * x₁ t) * dy₁ - dy₃) / (2 * (x₁ t ^ 2 - x₂ t ^ 2)) := by
  have hsub : x₁ t ^ 2 - x₂ t ^ 2 ≠ 0 := sub_ne_zero.mpr hsq_ne
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Counterexample showing that `+ dy₃` in the `(2, 2)` pair `(dy₁, dy₃)` formula for `dx₂` fails
on a smooth trajectory with distinct nonzero zeros (`x₁(0) = 2, x₂(0) = 1, dx₁ = 0, dx₂ = 1`). -/
theorem case2_dx2_of_dy1_dy3_printed_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (dx₁ dx₂ dy₁ dy₃ : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ^ 2 ≠ x₂ t ^ 2 ∧
      HasDerivAt x₁ dx₁ t ∧ HasDerivAt x₂ dx₂ t ∧
      HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t ∧
      dx₂ ≠ (x₂ t * (x₂ t + 2 * x₁ t) * dy₁ + dy₃) / (2 * (x₁ t ^ 2 - x₂ t ^ 2)) := by
  let x₁ : ℝ → ℂ := fun _ ↦ (2 : ℂ)
  let x₂ : ℝ → ℂ := fun s ↦ (1 : ℂ) + (s : ℂ)
  have hx₁ : HasDerivAt x₁ 0 0 := hasDerivAt_const (0 : ℝ) (2 : ℂ)
  have hx₂ : HasDerivAt x₂ 1 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_add (1 : ℂ)
  refine ⟨x₁, x₂, 0, 1, -2, -16, 0, ?_, ?_, ?_, hx₁, hx₂, ?_, ?_, ?_⟩
  · simp [x₁]
  · simp [x₂]
  · simp [x₁, x₂]; norm_num
  · convert hasDerivAt_y1Case2 hx₁ hx₂ using 1; norm_num
  · convert hasDerivAt_y3Case2 hx₁ hx₂ using 1; simp [x₁, x₂]; norm_num
  · simp [x₁, x₂]; norm_num

/-- Derivative inversion from pair `(dy₁, dy₄)` in the `(2, 2)` case. -/
theorem case2_dx1_dx2_of_dy1_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(x₁ t ^ 2 * x₂ t * dy₁ + dy₄) / (2 * x₁ t * x₂ t * (x₁ t - x₂ t)) ∧
      dx₂ = (x₁ t * x₂ t ^ 2 * dy₁ + dy₄) / (2 * x₁ t * x₂ t * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₁.unique (hasDerivAt_y1Case2 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₂, dy₃)` in the `(2, 2)` case. -/
theorem case2_dx1_dx2_of_dy2_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hcub_ne : x₁ t ^ 3 ≠ x₂ t ^ 3) :
    dx₁ = (x₁ t * (x₁ t + 2 * x₂ t) * dy₂ + (2 * x₁ t + x₂ t) * dy₃) /
        (2 * (x₁ t ^ 3 - x₂ t ^ 3)) ∧
      dx₂ = -(x₂ t * (x₂ t + 2 * x₁ t) * dy₂ + (2 * x₂ t + x₁ t) * dy₃) /
        (2 * (x₁ t ^ 3 - x₂ t ^ 3)) := by
  have hsub : x₁ t ^ 3 - x₂ t ^ 3 ≠ 0 := sub_ne_zero.mpr hcub_ne
  rw [hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₂, dy₄)` in the `(2, 2)` case. -/
theorem case2_dx1_dx2_of_dy2_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) :
    dx₁ = (x₁ t ^ 2 * x₂ t * dy₂ - (2 * x₁ t + x₂ t) * dy₄) /
        (2 * x₁ t * x₂ t * (x₁ t ^ 2 - x₂ t ^ 2)) ∧
      dx₂ = -(x₂ t ^ 2 * x₁ t * dy₂ - (2 * x₂ t + x₁ t) * dy₄) /
        (2 * x₁ t * x₂ t * (x₁ t ^ 2 - x₂ t ^ 2)) := by
  have hsub : x₁ t ^ 2 - x₂ t ^ 2 ≠ 0 := sub_ne_zero.mpr hsq_ne
  rw [hy₂.unique (hasDerivAt_y2Case2 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₃, dy₄)` in the `(2, 2)` case. -/
theorem case2_dx1_dx2_of_dy3_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(x₁ t * x₂ t * dy₃ + (x₁ t + 2 * x₂ t) * dy₄) /
        (2 * x₁ t * x₂ t ^ 2 * (x₁ t - x₂ t)) ∧
      dx₂ = (x₁ t * x₂ t * dy₃ + (x₂ t + 2 * x₁ t) * dy₄) /
        (2 * x₂ t * x₁ t ^ 2 * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₃.unique (hasDerivAt_y3Case2 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case2 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-! #### Case (ii) algebraic recovery equations for all 6 pairs `(y_{m₁}, y_{m₂})` -/

/-- Degree-2 algebraic recovery of `(x₁, x₂)` from `(y₁, y₂)` in the `(2, 2)` case. -/
theorem case2_recovery_y1_y2 (x₁ x₂ y₁ y₂ : ℂ) :
    (y1Case2 x₁ x₂ = y₁ ∧ y2Case2 x₁ x₂ = y₂) ↔
      8 * x₁ ^ 2 + 4 * y₁ * x₁ + (4 * y₂ - y₁ ^ 2) = 0 ∧ x₂ = -y₁ / 2 - x₁ := by
  simp only [y1Case2_def, y2Case2_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h, rfl⟩; constructor; · ring
    linear_combination (-(1 / 4 : ℂ)) * h

/-- Algebraic recovery of `(x₁, x₂)` from `(y₁, y₃)` in the `(2, 2)` case. -/
theorem case2_recovery_y1_y3 (x₁ x₂ y₁ y₃ : ℂ) :
    (y1Case2 x₁ x₂ = y₁ ∧ y3Case2 x₁ x₂ = y₃) ↔
      2 * y₁ * x₁ ^ 2 + y₁ ^ 2 * x₁ + 2 * y₃ = 0 ∧ x₂ = -y₁ / 2 - x₁ := by
  simp only [y1Case2_def, y3Case2_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h, rfl⟩; constructor; · ring
    linear_combination (-(1 / 2 : ℂ)) * h

/-- Degree-4 algebraic recovery of `(x₁, x₂)` from `(y₁, y₄)` in the `(2, 2)` case. -/
theorem case2_recovery_y1_y4 (x₁ x₂ y₁ y₄ : ℂ) :
    (y1Case2 x₁ x₂ = y₁ ∧ y4Case2 x₁ x₂ = y₄) ↔
      4 * x₁ ^ 4 + 4 * y₁ * x₁ ^ 3 + y₁ ^ 2 * x₁ ^ 2 - 4 * y₄ = 0 ∧ x₂ = -y₁ / 2 - x₁ := by
  simp only [y1Case2_def, y4Case2_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h, rfl⟩; constructor; · ring
    linear_combination (1 / 4 : ℂ) * h

/-- Algebraic recovery of `(x₁, x₂)` from `(y₂, y₃)` in the `(2, 2)` case via the cubic
`s^3 - y₂ s - y₃ = 0` for `s = x₁ + x₂` and the associated quadratic for `x₁`, together with the
direct degree-6 elimination equation for `x₁`. -/
theorem case2_recovery_y2_y3 (x₁ x₂ y₂ y₃ : ℂ) :
    ((y2Case2 x₁ x₂ = y₂ ∧ y3Case2 x₁ x₂ = y₃) ↔
        (x₁ + x₂) ^ 3 - y₂ * (x₁ + x₂) - y₃ = 0 ∧
          2 * x₁ ^ 2 - 2 * (x₁ + x₂) * x₁ + (y₂ - (x₁ + x₂) ^ 2) = 0) ∧
      (y2Case2 x₁ x₂ = y₂ ∧ y3Case2 x₁ x₂ = y₃ →
        8 * x₁ ^ 6 - 4 * y₂ * x₁ ^ 4 - 20 * y₃ * x₁ ^ 3 - 4 * y₂ ^ 2 * x₁ ^ 2 -
          4 * y₂ * y₃ * x₁ - y₃ ^ 2 = 0) := by
  simp only [y2Case2_def, y3Case2_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h1, h2⟩
    have hy₂ : x₁ ^ 2 + x₂ ^ 2 + 4 * x₁ * x₂ = y₂ := by linear_combination -h2
    refine ⟨hy₂, ?_⟩
    linear_combination h1 + (x₁ + x₂) * h2
  · rintro ⟨rfl, rfl⟩; ring

/-- Algebraic recovery of `(x₁, x₂)` from `(y₂, y₄)` in the `(2, 2)` case via the quartic
`s^4 - 2 y₂ s^2 + (y₂^2 - 4 y₄) = 0` for `s = x₁ + x₂` and the associated quadratic for `x₁`,
together with the direct biquadratic elimination equation for `x₁`. -/
theorem case2_recovery_y2_y4 (x₁ x₂ y₂ y₄ : ℂ) :
    ((y2Case2 x₁ x₂ = y₂ ∧ y4Case2 x₁ x₂ = y₄) ↔
        (x₁ + x₂) ^ 4 - 2 * y₂ * (x₁ + x₂) ^ 2 + (y₂ ^ 2 - 4 * y₄) = 0 ∧
          2 * x₁ ^ 2 - 2 * (x₁ + x₂) * x₁ + (y₂ - (x₁ + x₂) ^ 2) = 0) ∧
      (y2Case2 x₁ x₂ = y₂ ∧ y4Case2 x₁ x₂ = y₄ →
        (x₁ ^ 4 - y₂ * x₁ ^ 2 + y₄) ^ 2 = 16 * y₄ * x₁ ^ 4) := by
  simp only [y2Case2_def, y4Case2_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h1, h2⟩
    have hy₂ : x₁ ^ 2 + x₂ ^ 2 + 4 * x₁ * x₂ = y₂ := by linear_combination -h2
    refine ⟨hy₂, ?_⟩
    rw [← hy₂] at h1
    linear_combination (1 / 4 : ℂ) * h1
  · rintro ⟨rfl, rfl⟩; ring

/-- Degree-4 algebraic recovery of `(x₁, x₂)` from `(y₃, y₄)` in the `(2, 2)` case. -/
theorem case2_recovery_y3_y4 (x₁ x₂ y₃ y₄ : ℂ) (hx₁ : x₁ ≠ 0) :
    (y3Case2 x₁ x₂ = y₃ ∧ y4Case2 x₁ x₂ = y₄) ↔
      4 * y₄ * x₁ ^ 4 - y₃ ^ 2 * x₁ ^ 2 - 4 * y₃ * y₄ * x₁ - 4 * y₄ ^ 2 = 0 ∧
        x₂ = -(y₃ * x₁ + 2 * y₄) / (2 * x₁ ^ 3) := by
  simp only [y3Case2_def, y4Case2_def]
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor
    · ring
    · field_simp; ring
  · rintro ⟨h, rfl⟩
    constructor
    · field_simp; linear_combination h
    · field_simp; linear_combination -h


/-- Bridge to Section 2: `monicPolyWithZeros ![2, 2] ![x₁, x₂]` expands with descending
coefficients `y1Case2`–`y4Case2`. -/
theorem monicPolyWithZeros_two_two_eq (x₁ x₂ : ℂ) :
    monicPolyWithZeros ![2, 2] ![x₁, x₂] =
      Polynomial.X ^ 4 + Polynomial.C (y1Case2 x₁ x₂) * Polynomial.X ^ 3 +
        Polynomial.C (y2Case2 x₁ x₂) * Polynomial.X ^ 2 +
        Polynomial.C (y3Case2 x₁ x₂) * Polynomial.X + Polynomial.C (y4Case2 x₁ x₂) := by
  rw [monicPolyWithZeros_fin_two, poly_case2_eq]

/-- Bridge to Section 2: `polyCoeff ![2, 2] ![x₁, x₂]` at indices `1..4` agrees with
`y1Case2`–`y4Case2`. -/
theorem polyCoeff_two_two_eq (x₁ x₂ : ℂ) :
    polyCoeff ![2, 2] ![x₁, x₂] 1 = y1Case2 x₁ x₂ ∧
      polyCoeff ![2, 2] ![x₁, x₂] 2 = y2Case2 x₁ x₂ ∧
      polyCoeff ![2, 2] ![x₁, x₂] 3 = y3Case2 x₁ x₂ ∧
      polyCoeff ![2, 2] ![x₁, x₂] 4 = y4Case2 x₁ x₂ := by
  have hM : totalMultiplicity ![2, 2] = 4 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [polyCoeff_def, hM, monicPolyWithZeros_two_two_eq];
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C];
     norm_num)

end Papers.arxiv_1904_00496

end

