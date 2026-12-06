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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solvable Planar Quartic Models for Pair `(1, 3)` (`arXiv:1904.00496v1`)

Subsections 4.9–4.16 (all 8 solvable dynamical models for coefficient pair $(y_1, y_3)$) of
`arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- Models `4.(i)1.3a`..`4.(ii)1.3d` (`Papers.arxiv_1904_00496.model4i13a_ode_iff` through
  `Papers.arxiv_1904_00496.model4ii13d_ode_iff`).
- `Papers.arxiv_1904_00496.model4i13b_printed_alpha2_counterexample` and
  `Papers.arxiv_1904_00496.model4ii13b_printed_params_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Subsections 4.9–4.16, `main.tex:1046–1231`:
Eqs. (36a)–(43), including Eq. (38a) (`4i13b`, `main.tex:1091`), Eq. (40) (`4i13c`,
`main.tex:1149`), Eq. (41) (`4ii13c`, `main.tex:1166`), Eq. (42a) (`4i13d`, `main.tex:1185`), and
Eq. (43) (`4ii13d`, `main.tex:1214`)).

## Formalization Notes

- Subsection 4.11, Model `4.(i)1.3b`, lines 1112–1113 (`arXiv:1904.00496v1`): `α₂ = -(a₁ / 6 +
  (16 / 3) b₂)` rather than `-a₁ / 6 + (16 / 3) b₂` (`model4i13b_printed_alpha2_counterexample`).
- Subsection 4.12, Model `4.(ii)1.3b`, lines 1138–1141 (`arXiv:1904.00496v1`): `α₀ = -(4 / 3) b₀`,
  `α_l = -(-2)^(-l) (a_l + 4 b_l) / 3`, `β_l = -(-2)^(-l) a_l`, `γ_m = -(-2)^(-m - 2) b_m`
  (`model4ii13b_printed_params_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma case1_y13_of_x {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (h1 : -(3 * dx₁ + dx₂) = dy₁)
    (h3 : -3 * x₁ t * ((x₁ t + 2 * x₂ t) * dx₁ + x₁ t * dx₂) = dy₃) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t :=
  ⟨h1 ▸ hasDerivAt_y1Case1 hx₁ hx₂, h3 ▸ hasDerivAt_y3Case1 hx₁ hx₂⟩

private lemma case1_x_of_y13 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₁ rhs₂ dy₁ dy₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (h1 : -(3 * x₁ t ^ 2 * dy₁ - dy₃) = rhs₁ * (6 * x₁ t * (x₁ t - x₂ t)))
    (h2 : x₁ t * (x₁ t + 2 * x₂ t) * dy₁ - dy₃ = rhs₂ * (2 * x₁ t * (x₁ t - x₂ t))) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  obtain ⟨e1, e2⟩ := case1_dx1_dx2_of_dy1_dy3 hx₁ hx₂ hy₁ hy₃ hx₁_ne hx_ne
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  have hd₁ : 6 * x₁ t * (x₁ t - x₂ t) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hx₁_ne) hsub
  have hd₂ : 2 * x₁ t * (x₁ t - x₂ t) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx₁_ne) hsub
  exact ⟨e1.trans ((div_eq_iff hd₁).mpr h1), e2.trans ((div_eq_iff hd₂).mpr h2)⟩

private lemma case2_y13_of_x {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (h1 : -2 * (dx₁ + dx₂) = dy₁)
    (h3 : -2 * (x₂ t * (2 * x₁ t + x₂ t) * dx₁ + x₁ t * (x₁ t + 2 * x₂ t) * dx₂) = dy₃) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t :=
  ⟨h1 ▸ hasDerivAt_y1Case2 hx₁ hx₂, h3 ▸ hasDerivAt_y3Case2 hx₁ hx₂⟩

private lemma case2_x_of_y13 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₁ rhs₂ dy₁ dy₃ : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) dy₃ t)
    (h1 : -(x₁ t * (x₁ t + 2 * x₂ t) * dy₁ - dy₃) = rhs₁ * (2 * (x₁ t ^ 2 - x₂ t ^ 2)))
    (h2 : x₂ t * (x₂ t + 2 * x₁ t) * dy₁ - dy₃ = rhs₂ * (2 * (x₁ t ^ 2 - x₂ t ^ 2))) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  obtain ⟨e1, e2⟩ := case2_dx1_dx2_of_dy1_dy3 hx₁ hx₂ hy₁ hy₃ hsq_ne
  have hden : 2 * (x₁ t ^ 2 - x₂ t ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hsq_ne)
  exact ⟨e1.trans ((div_eq_iff hden).mpr h1), e2.trans ((div_eq_iff hden).mpr h2)⟩

private lemma hasDerivAt_affine_zero (c d : ℂ) : HasDerivAt (fun s : ℝ ↦ c + (s : ℂ) * d) d 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * d) ((1 : ℂ) * d) 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const d
  rw [one_mul] at hlin
  exact hlin.const_add c

/-! ### Section 3: Solvable Models for Pair `(1, 3)` (Subsections 4.9–4.16) -/

/-- Forward ODE reduction for Model 4.(i)1.3a to Case A.1 (`m₁ = 1, m₂ = 3, L = 1`) with
`α₀ = a, α₁ = -2 b, β₀ = 3 a, β₁ = -96 b`. -/
theorem model4i13a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (x₁ t * (a + b * (65 * x₁ t ^ 3 + 77 * x₁ t ^ 2 * x₂ t -
      13 * x₁ t * x₂ t ^ 2 - x₂ t ^ 3))) t)
    (hx₂ : HasDerivAt x₂ (a * x₂ t - b * (33 * x₁ t ^ 4 + 15 * x₁ t ^ 3 * x₂ t -
      147 * x₁ t ^ 2 * x₂ t ^ 2 - 27 * x₁ t * x₂ t ^ 3 - 2 * x₂ t ^ 4)) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (a * y1Case1 (x₁ t) (x₂ t) - 2 * b * y1Case1 (x₁ t) (x₂ t) ^ 4) t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (3 * a * y3Case1 (x₁ t) (x₂ t) - 96 * b * y3Case1 (x₁ t) (x₂ t) ^ 2) t :=
  case1_y13_of_x hx₁ hx₂ (by rw [y1Case1_def]; ring) (by rw [y3Case1_def]; ring)

/-- Converse ODE reduction for Model 4.(i)1.3a under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (a * y1Case1 (x₁ t) (x₂ t) - 2 * b * y1Case1 (x₁ t) (x₂ t) ^ 4) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (3 * a * y3Case1 (x₁ t) (x₂ t) - 96 * b * y3Case1 (x₁ t) (x₂ t) ^ 2) t) :
    dx₁ = x₁ t * (a + b * (65 * x₁ t ^ 3 + 77 * x₁ t ^ 2 * x₂ t -
        13 * x₁ t * x₂ t ^ 2 - x₂ t ^ 3)) ∧
      dx₂ = a * x₂ t - b * (33 * x₁ t ^ 4 + 15 * x₁ t ^ 3 * x₂ t -
        147 * x₁ t ^ 2 * x₂ t ^ 2 - 27 * x₁ t * x₂ t ^ 3 - 2 * x₂ t ^ 4) :=
  case1_x_of_y13 hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃
    (by rw [y1Case1_def, y3Case1_def]; ring) (by rw [y1Case1_def, y3Case1_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.3a under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (65 * x₁ t ^ 3 + 77 * x₁ t ^ 2 * x₂ t -
          13 * x₁ t * x₂ t ^ 2 - x₂ t ^ 3)) ∧
        dx₂ = a * x₂ t - b * (33 * x₁ t ^ 4 + 15 * x₁ t ^ 3 * x₂ t -
          147 * x₁ t ^ 2 * x₂ t ^ 2 - 27 * x₁ t * x₂ t ^ 3 - 2 * x₂ t ^ 4)) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (a * y1Case1 (x₁ t) (x₂ t) - 2 * b * y1Case1 (x₁ t) (x₂ t) ^ 4) t ∧
        HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (3 * a * y3Case1 (x₁ t) (x₂ t) - 96 * b * y3Case1 (x₁ t) (x₂ t) ^ 2) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i13a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₃⟩ ↦ model4i13a_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃⟩

/-- Forward ODE reduction for Model 4.(ii)1.3a to Case A.1 (`m₁ = 1, m₂ = 3, L = 1`) with
`α₀ = a, α₁ = -b / 8, β₀ = 3 a, β₁ = -6 b`. -/
theorem model4ii13a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ} (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t + x₂ t) * (x₁ t ^ 2 + 5 * x₁ t * x₂ t - 2 * x₂ t ^ 2))) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t + x₂ t) * (x₂ t ^ 2 + 5 * x₁ t * x₂ t - 2 * x₁ t ^ 2))) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (a * y1Case2 (x₁ t) (x₂ t) - (b / 8) * y1Case2 (x₁ t) (x₂ t) ^ 4) t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (3 * a * y3Case2 (x₁ t) (x₂ t) - 6 * b * y3Case2 (x₁ t) (x₂ t) ^ 2) t :=
  case2_y13_of_x hx₁ hx₂ (by rw [y1Case2_def]; ring) (by rw [y3Case2_def]; ring)

/-- Converse ODE reduction for Model 4.(ii)1.3a under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (a * y1Case2 (x₁ t) (x₂ t) - (b / 8) * y1Case2 (x₁ t) (x₂ t) ^ 4) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (3 * a * y3Case2 (x₁ t) (x₂ t) - 6 * b * y3Case2 (x₁ t) (x₂ t) ^ 2) t) :
    dx₁ = x₁ t * (a + b * (x₁ t + x₂ t) * (x₁ t ^ 2 + 5 * x₁ t * x₂ t - 2 * x₂ t ^ 2)) ∧
      dx₂ = x₂ t * (a + b * (x₁ t + x₂ t) * (x₂ t ^ 2 + 5 * x₁ t * x₂ t - 2 * x₁ t ^ 2)) :=
  case2_x_of_y13 hsq_ne hx₁ hx₂ hy₁ hy₃
    (by rw [y1Case2_def, y3Case2_def]; ring) (by rw [y1Case2_def, y3Case2_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.3a under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t + x₂ t) * (x₁ t ^ 2 + 5 * x₁ t * x₂ t - 2 * x₂ t ^ 2)) ∧
        dx₂ = x₂ t * (a + b * (x₁ t + x₂ t) * (x₂ t ^ 2 + 5 * x₁ t * x₂ t - 2 * x₁ t ^ 2))) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (a * y1Case2 (x₁ t) (x₂ t) - (b / 8) * y1Case2 (x₁ t) (x₂ t) ^ 4) t ∧
        HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (3 * a * y3Case2 (x₁ t) (x₂ t) - 6 * b * y3Case2 (x₁ t) (x₂ t) ^ 2) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii13a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₃⟩ ↦ model4ii13a_x_ode_of_y_ode hsq_ne hx₁ hx₂ hy₁ hy₃⟩

/-- Forward ODE reduction for Model 4.(i)1.3b (`X = 3 x₁ + x₂`) to Case A.2
(`m₁ = 1, m₂ = 3, L = 3`) under `x₁ t ≠ 0`, with repaired `α₂ = -(a₁ / 6 + (16 / 3) b₂)`. -/
theorem model4i13b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₁ : HasDerivAt x₁ ((6 * x₁ t)⁻¹ *
      (x₁ t ^ 2 * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
        (7 * x₁ t + x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
          b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3))) t)
    (hx₂ : HasDerivAt x₂ ((6 * x₁ t)⁻¹ *
      (x₁ t * x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
        (11 * x₁ t - 3 * x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
          b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3))) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-(16 / 3 : ℂ) * b₀ + (a₀ / 6 + (16 / 3 : ℂ) * b₁) * y1Case1 (x₁ t) (x₂ t) -
          (a₁ / 6 + (16 / 3 : ℂ) * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
          (a₂ / 6 + (16 / 3 : ℂ) * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (y3Case1 (x₁ t) (x₂ t) * ((a₀ / 2) - (a₁ / 2) * y1Case1 (x₁ t) (x₂ t) +
            (a₂ / 2) * y1Case1 (x₁ t) (x₂ t) ^ 2) +
          (-b₀ * y1Case1 (x₁ t) (x₂ t) ^ 2 + b₁ * y1Case1 (x₁ t) (x₂ t) ^ 3 -
            b₂ * y1Case1 (x₁ t) (x₂ t) ^ 4 + b₃ * y1Case1 (x₁ t) (x₂ t) ^ 5)) t :=
  case1_y13_of_x hx₁ hx₂
    (by rw [y1Case1_def]; field_simp; ring) (by rw [y1Case1_def, y3Case1_def]; field_simp; ring)

/-- Converse ODE reduction for Model 4.(i)1.3b under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (-(16 / 3 : ℂ) * b₀ + (a₀ / 6 + (16 / 3 : ℂ) * b₁) * y1Case1 (x₁ t) (x₂ t) -
        (a₁ / 6 + (16 / 3 : ℂ) * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
        (a₂ / 6 + (16 / 3 : ℂ) * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (y3Case1 (x₁ t) (x₂ t) * ((a₀ / 2) - (a₁ / 2) * y1Case1 (x₁ t) (x₂ t) +
          (a₂ / 2) * y1Case1 (x₁ t) (x₂ t) ^ 2) +
        (-b₀ * y1Case1 (x₁ t) (x₂ t) ^ 2 + b₁ * y1Case1 (x₁ t) (x₂ t) ^ 3 -
          b₂ * y1Case1 (x₁ t) (x₂ t) ^ 4 + b₃ * y1Case1 (x₁ t) (x₂ t) ^ 5)) t) :
    dx₁ = (6 * x₁ t)⁻¹ * (x₁ t ^ 2 * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
          (7 * x₁ t + x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
            b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3)) ∧
      dx₂ = (6 * x₁ t)⁻¹ *
        (x₁ t * x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
          (11 * x₁ t - 3 * x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
            b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3)) :=
  case1_x_of_y13 hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃ (by rw [y1Case1_def, y3Case1_def]; field_simp; ring)
    (by rw [y1Case1_def, y3Case1_def]; field_simp; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.3b under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t` with
repaired `α₂ = -(a₁ / 6 + (16 / 3) b₂)`. -/
theorem model4i13b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) : (dx₁ = (6 * x₁ t)⁻¹ *
          (x₁ t ^ 2 * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
            (7 * x₁ t + x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
              b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3)) ∧
        dx₂ = (6 * x₁ t)⁻¹ *
          (x₁ t * x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
            (11 * x₁ t - 3 * x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
              b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3))) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-(16 / 3 : ℂ) * b₀ + (a₀ / 6 + (16 / 3 : ℂ) * b₁) * y1Case1 (x₁ t) (x₂ t) -
            (a₁ / 6 + (16 / 3 : ℂ) * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
            (a₂ / 6 + (16 / 3 : ℂ) * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (y3Case1 (x₁ t) (x₂ t) * ((a₀ / 2) - (a₁ / 2) * y1Case1 (x₁ t) (x₂ t) +
              (a₂ / 2) * y1Case1 (x₁ t) (x₂ t) ^ 2) +
            (-b₀ * y1Case1 (x₁ t) (x₂ t) ^ 2 + b₁ * y1Case1 (x₁ t) (x₂ t) ^ 3 -
              b₂ * y1Case1 (x₁ t) (x₂ t) ^ 4 + b₃ * y1Case1 (x₁ t) (x₂ t) ^ 5)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i13b_y_ode_of_x_ode hx₁_ne (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₃⟩ ↦ model4i13b_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃⟩

/-- Counterexample showing that the printed `α₂ = -a₁ / 6 + (16 / 3) b₂` in Model 4.(i)1.3b fails
for `b₂ = 1` on a smooth trajectory with distinct nonzero zeros at `t = 0`. -/
theorem model4i13b_printed_alpha2_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ) (t : ℝ), x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ≠ x₂ t ∧
      HasDerivAt x₁ ((6 * x₁ t)⁻¹ *
        (x₁ t ^ 2 * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
          (7 * x₁ t + x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
            b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3))) t ∧
      HasDerivAt x₂ ((6 * x₁ t)⁻¹ *
        (x₁ t * x₂ t * (a₀ + a₁ * (3 * x₁ t + x₂ t) + a₂ * (3 * x₁ t + x₂ t) ^ 2) +
          (11 * x₁ t - 3 * x₂ t) * (b₀ + b₁ * (3 * x₁ t + x₂ t) +
            b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3))) t ∧
      ¬ HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-(16 / 3 : ℂ) * b₀ + (a₀ / 6 + (16 / 3 : ℂ) * b₁) * y1Case1 (x₁ t) (x₂ t) +
            (-a₁ / 6 + (16 / 3 : ℂ) * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
            (a₂ / 6 + (16 / 3 : ℂ) * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t := by
  let x₁ : ℝ → ℂ := fun s ↦ 1 + (s : ℂ) * (75 / 2)
  let x₂ : ℝ → ℂ := fun s ↦ 2 + (s : ℂ) * (125 / 6)
  have hx₁ : HasDerivAt x₁ ((6 * x₁ 0)⁻¹ * (x₁ 0 ^ 2 * (0 + 0 * (3 * x₁ 0 + x₂ 0) +
      0 * (3 * x₁ 0 + x₂ 0) ^ 2) + (7 * x₁ 0 + x₂ 0) * (0 + 0 * (3 * x₁ 0 + x₂ 0) +
        1 * (3 * x₁ 0 + x₂ 0) ^ 2 + 0 * (3 * x₁ 0 + x₂ 0) ^ 3))) 0 := by
    convert hasDerivAt_affine_zero 1 (75 / 2) using 1; simp [x₁, x₂]; norm_num
  have hx₂ : HasDerivAt x₂ ((6 * x₁ 0)⁻¹ * (x₁ 0 * x₂ 0 * (0 + 0 * (3 * x₁ 0 + x₂ 0) +
      0 * (3 * x₁ 0 + x₂ 0) ^ 2) + (11 * x₁ 0 - 3 * x₂ 0) * (0 + 0 * (3 * x₁ 0 + x₂ 0) +
        1 * (3 * x₁ 0 + x₂ 0) ^ 2 + 0 * (3 * x₁ 0 + x₂ 0) ^ 3))) 0 := by
    convert hasDerivAt_affine_zero 2 (125 / 6) using 1; simp [x₁, x₂]; norm_num
  obtain ⟨hy₁, -⟩ := model4i13b_y_ode_of_x_ode (by simp [x₁]) hx₁ hx₂
  refine ⟨x₁, x₂, 0, 0, 0, 0, 0, 1, 0, 0, by simp [x₁], by simp [x₂], by simp [x₁, x₂],
    hx₁, hx₂, fun hbad ↦ ?_⟩
  have heq := hy₁.unique hbad; simp [x₁, x₂, y1Case1_def] at heq; norm_num at heq

/-- Forward ODE reduction for Model 4.(ii)1.3b (`X = x₁ + x₂`) to Case A.2
(`m₁ = 1, m₂ = 3, L = 3`) under `x₁ t + x₂ t ≠ 0`, with repaired coefficients
`α₀ = -(4 / 3) b₀`, `α_l = (-1)^(l - 1) (a_l + 4 b_l) / (3 · 2^l)`,
`γ_m = (-1)^(m + 1) b_m / 2^(m + 2)`. -/
theorem model4ii13b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hs_ne : x₁ t + x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁ ((6 : ℂ)⁻¹ * (x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
      (x₁ t + 3 * x₂ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
        b₃ * (x₁ t + x₂ t) ^ 2))) t)
    (hx₂ : HasDerivAt x₂ ((6 : ℂ)⁻¹ * (x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
      (x₂ t + 3 * x₁ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
        b₃ * (x₁ t + x₂ t) ^ 2))) t) : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (-(4 / 3 : ℂ) * b₀ + ((a₁ + 4 * b₁) / 6) * y1Case2 (x₁ t) (x₂ t) -
          ((a₂ + 4 * b₂) / 12) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
          ((a₃ + 4 * b₃) / 24) * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (y3Case2 (x₁ t) (x₂ t) * ((a₁ / 2) - (a₂ / 4) * y1Case2 (x₁ t) (x₂ t) +
            (a₃ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 2) +
          (-(b₀ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 2 + (b₁ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 3 -
            (b₂ / 16) * y1Case2 (x₁ t) (x₂ t) ^ 4 + (b₃ / 32) * y1Case2 (x₁ t) (x₂ t) ^ 5)) t :=
  case2_y13_of_x hx₁ hx₂
    (by rw [y1Case2_def]; field_simp; ring) (by rw [y1Case2_def, y3Case2_def]; field_simp; ring)

/-- Converse ODE reduction for Model 4.(ii)1.3b under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (-(4 / 3 : ℂ) * b₀ + ((a₁ + 4 * b₁) / 6) * y1Case2 (x₁ t) (x₂ t) -
        ((a₂ + 4 * b₂) / 12) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
        ((a₃ + 4 * b₃) / 24) * y1Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (y3Case2 (x₁ t) (x₂ t) * ((a₁ / 2) - (a₂ / 4) * y1Case2 (x₁ t) (x₂ t) +
          (a₃ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 2) +
        (-(b₀ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 2 + (b₁ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 3 -
          (b₂ / 16) * y1Case2 (x₁ t) (x₂ t) ^ 4 + (b₃ / 32) * y1Case2 (x₁ t) (x₂ t) ^ 5)) t) :
    dx₁ = (6 : ℂ)⁻¹ * (x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
        (x₁ t + 3 * x₂ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
          b₃ * (x₁ t + x₂ t) ^ 2)) ∧
      dx₂ = (6 : ℂ)⁻¹ * (x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
        (x₂ t + 3 * x₁ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
          b₃ * (x₁ t + x₂ t) ^ 2)) := by
  have hs_ne : x₁ t + x₂ t ≠ 0 := fun h ↦ hsq_ne (by linear_combination (x₁ t - x₂ t) * h)
  exact case2_x_of_y13 hsq_ne hx₁ hx₂ hy₁ hy₃ (by rw [y1Case2_def, y3Case2_def]; field_simp; ring)
    (by rw [y1Case2_def, y3Case2_def]; field_simp; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.3b under `x₁ t ^ 2 ≠ x₂ t ^ 2` with
repaired Case A.2 parameters. -/
theorem model4ii13b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = (6 : ℂ)⁻¹ * (x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
          (x₁ t + 3 * x₂ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
            b₃ * (x₁ t + x₂ t) ^ 2)) ∧
        dx₂ = (6 : ℂ)⁻¹ * (x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
          (x₂ t + 3 * x₁ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
            b₃ * (x₁ t + x₂ t) ^ 2))) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (-(4 / 3 : ℂ) * b₀ + ((a₁ + 4 * b₁) / 6) * y1Case2 (x₁ t) (x₂ t) -
            ((a₂ + 4 * b₂) / 12) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
            ((a₃ + 4 * b₃) / 24) * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (y3Case2 (x₁ t) (x₂ t) * ((a₁ / 2) - (a₂ / 4) * y1Case2 (x₁ t) (x₂ t) +
              (a₃ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 2) +
            (-(b₀ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 2 + (b₁ / 8) * y1Case2 (x₁ t) (x₂ t) ^ 3 -
              (b₂ / 16) * y1Case2 (x₁ t) (x₂ t) ^ 4 +
              (b₃ / 32) * y1Case2 (x₁ t) (x₂ t) ^ 5)) t) := by
  have hs_ne : x₁ t + x₂ t ≠ 0 := fun h ↦ hsq_ne (by linear_combination (x₁ t - x₂ t) * h)
  exact ⟨fun ⟨h1, h2⟩ ↦ model4ii13b_y_ode_of_x_ode hs_ne (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₃⟩ ↦ model4ii13b_x_ode_of_y_ode hsq_ne hx₁ hx₂ hy₁ hy₃⟩

/-- Counterexample showing that the printed parameters `α₀ = -(16 / 3) b₀` and `γ₀ = -b₀` in
Model 4.(ii)1.3b fail for `b₀ = 1` on a smooth trajectory with distinct nonzero zeros at `t = 0`. -/
theorem model4ii13b_printed_params_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ^ 2 ≠ x₂ t ^ 2 ∧
      HasDerivAt x₁ ((6 : ℂ)⁻¹ * (x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
        (x₁ t + 3 * x₂ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
          b₃ * (x₁ t + x₂ t) ^ 2))) t ∧
      HasDerivAt x₂ ((6 : ℂ)⁻¹ * (x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
        (x₂ t + 3 * x₁ t) * (b₀ * (x₁ t + x₂ t)⁻¹ + b₁ + b₂ * (x₁ t + x₂ t) +
          b₃ * (x₁ t + x₂ t) ^ 2))) t ∧
      ¬ HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-(16 / 3 : ℂ) * b₀ -
            (-2 : ℂ)⁻¹ * (a₁ + 2 ^ 4 * b₁) / 3 * y1Case2 (x₁ t) (x₂ t) -
            ((-2 : ℂ) ^ 2)⁻¹ * (a₂ + 2 ^ 3 * b₂) / 3 * y1Case2 (x₁ t) (x₂ t) ^ 2 -
            ((-2 : ℂ) ^ 3)⁻¹ * (a₃ + 2 ^ 2 * b₃) / 3 * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      ¬ HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (y3Case2 (x₁ t) (x₂ t) * (-((-2 : ℂ) ^ 2)⁻¹ * a₁ - ((-2 : ℂ) ^ 3)⁻¹ * a₂ *
              y1Case2 (x₁ t) (x₂ t) - ((-2 : ℂ) ^ 4)⁻¹ * a₃ * y1Case2 (x₁ t) (x₂ t) ^ 2) +
            (-b₀ * y1Case2 (x₁ t) (x₂ t) ^ 2 - (-2 : ℂ)⁻¹ * b₁ * y1Case2 (x₁ t) (x₂ t) ^ 3 -
              ((-2 : ℂ) ^ 2)⁻¹ * b₂ * y1Case2 (x₁ t) (x₂ t) ^ 4 -
              ((-2 : ℂ) ^ 3)⁻¹ * b₃ * y1Case2 (x₁ t) (x₂ t) ^ 5)) t := by
  let x₁ : ℝ → ℂ := fun s ↦ 1 + (s : ℂ) * (7 / 18)
  let x₂ : ℝ → ℂ := fun s ↦ 2 + (s : ℂ) * (5 / 18)
  have hx₁ : HasDerivAt x₁ ((6 : ℂ)⁻¹ * (x₁ 0 * (0 + 0 * (x₁ 0 + x₂ 0) + 0 * (x₁ 0 + x₂ 0) ^ 2) +
      (x₁ 0 + 3 * x₂ 0) * (1 * (x₁ 0 + x₂ 0)⁻¹ + 0 + 0 * (x₁ 0 + x₂ 0) +
        0 * (x₁ 0 + x₂ 0) ^ 2))) 0 := by
    convert hasDerivAt_affine_zero 1 (7 / 18) using 1; simp [x₁, x₂]; norm_num
  have hx₂ : HasDerivAt x₂ ((6 : ℂ)⁻¹ * (x₂ 0 * (0 + 0 * (x₁ 0 + x₂ 0) + 0 * (x₁ 0 + x₂ 0) ^ 2) +
      (x₂ 0 + 3 * x₁ 0) * (1 * (x₁ 0 + x₂ 0)⁻¹ + 0 + 0 * (x₁ 0 + x₂ 0) +
        0 * (x₁ 0 + x₂ 0) ^ 2))) 0 := by
    convert hasDerivAt_affine_zero 2 (5 / 18) using 1; simp [x₁, x₂]; norm_num
  obtain ⟨hy₁, hy₃⟩ := model4ii13b_y_ode_of_x_ode (by simp [x₁, x₂]; norm_num) hx₁ hx₂
  refine ⟨x₁, x₂, 0, 0, 0, 1, 0, 0, 0, 0, by simp [x₁], by simp [x₂],
    by simp [x₁, x₂]; norm_num, hx₁, hx₂, ?_, ?_⟩
  · intro hbad; have heq := hy₁.unique hbad; simp [x₁, x₂, y1Case2_def] at heq
  · intro hbad; have heq := hy₃.unique hbad
    simp [x₁, x₂, y1Case2_def, y3Case2_def] at heq; norm_num at heq

/-- Forward ODE reduction for Model 4.(i)1.3c (`X = x₁^2 (x₁ + 3 x₂)`) to Case A.2
(`m₁ = 3, m₂ = 1, L = 3`). -/
theorem model4i13c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ} (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) + c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) t) : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
          3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (y1Case1 (x₁ t) (x₂ t) * (a - b * y3Case1 (x₁ t) (x₂ t) +
          c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t :=
  (case1_y13_of_x hx₁ hx₂ (by rw [y1Case1_def, y3Case1_def]; ring) (by rw [y3Case1_def]; ring)).symm

/-- Converse ODE reduction for Model 4.(i)1.3c under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
        3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t) (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (y1Case1 (x₁ t) (x₂ t) * (a - b * y3Case1 (x₁ t) (x₂ t) + c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) + c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
        c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2) :=
  case1_x_of_y13 hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃
    (by rw [y1Case1_def, y3Case1_def]; ring) (by rw [y1Case1_def, y3Case1_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.3c under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
          c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) +
          c * (x₁ t ^ 2 * (x₁ t + 3 * x₂ t)) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (3 * a * y3Case1 (x₁ t) (x₂ t) - 3 * b * y3Case1 (x₁ t) (x₂ t) ^ 2 +
            3 * c * y3Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (y1Case1 (x₁ t) (x₂ t) * (a - b * y3Case1 (x₁ t) (x₂ t) +
            c * y3Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i13c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₃, hy₁⟩ ↦ model4i13c_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₃ hy₁⟩

/-- Forward ODE reduction for Model 4.(ii)1.3c (`X = x₁ x₂ (x₁ + x₂)`) to Case A.2
(`m₁ = 3, m₂ = 1, L = 3`). -/
theorem model4ii13c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ} (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) + c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (x₂ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
        c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2)) t) : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
        (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
          (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (y1Case2 (x₁ t) (x₂ t) * (a - (b / 2) * y3Case2 (x₁ t) (x₂ t) +
          (c / 4) * y3Case2 (x₁ t) (x₂ t) ^ 2)) t :=
  (case2_y13_of_x hx₁ hx₂ (by rw [y1Case2_def, y3Case2_def]; ring) (by rw [y3Case2_def]; ring)).symm

/-- Converse ODE reduction for Model 4.(ii)1.3c under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
        (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (y1Case2 (x₁ t) (x₂ t) * (a - (b / 2) * y3Case2 (x₁ t) (x₂ t) +
        (c / 4) * y3Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) + c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
        c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2) :=
  case2_x_of_y13 hsq_ne hx₁ hx₂ hy₁ hy₃
    (by rw [y1Case2_def, y3Case2_def]; ring) (by rw [y1Case2_def, y3Case2_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.3c under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) + c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t * x₂ t * (x₁ t + x₂ t)) +
          c * (x₁ t * x₂ t * (x₁ t + x₂ t)) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
          (3 * a * y3Case2 (x₁ t) (x₂ t) - (3 / 2 : ℂ) * b * y3Case2 (x₁ t) (x₂ t) ^ 2 +
            (3 / 4 : ℂ) * c * y3Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (y1Case2 (x₁ t) (x₂ t) * (a - (b / 2) * y3Case2 (x₁ t) (x₂ t) +
            (c / 4) * y3Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii13c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₃, hy₁⟩ ↦ model4ii13c_x_ode_of_y_ode hsq_ne hx₁ hx₂ hy₃ hy₁⟩

/-- Forward ODE reduction for Model 4.(i)1.3d to Case A.3.2 (`m₁ = 1, m₂ = 3`) under `x₁ t ≠ 0`,
with `α₀ = -(16 / 3) a, α₁ = (256 / 3) b, β₀ = -a, β₁ = b`. -/
theorem model4i13d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ} (hx₁_ne : x₁ t ≠ 0)
    (hx₁ : HasDerivAt x₁ ((6 * x₁ t)⁻¹ * (a * (7 * x₁ t + x₂ t) +
      b * (13 * x₁ t ^ 4 + 376 * x₁ t ^ 3 * x₂ t + 106 * (x₁ t * x₂ t) ^ 2 +
        16 * x₁ t * x₂ t ^ 3 + x₂ t ^ 4))) t)
    (hx₂ : HasDerivAt x₂ ((6 * x₁ t)⁻¹ * (a * (11 * x₁ t - 3 * x₂ t) +
      b * (473 * x₁ t ^ 4 + 408 * x₁ t ^ 3 * x₂ t - 318 * (x₁ t * x₂ t) ^ 2 -
        48 * x₁ t * x₂ t ^ 3 - 3 * x₂ t ^ 4))) t) : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-(16 / 3 : ℂ) * a + (256 / 3 : ℂ) * b * y3Case1 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
        (-a * y1Case1 (x₁ t) (x₂ t) ^ 2 + b * y1Case1 (x₁ t) (x₂ t) ^ 5) t :=
  case1_y13_of_x hx₁ hx₂
    (by rw [y3Case1_def]; field_simp; ring) (by rw [y1Case1_def]; field_simp; ring)

/-- Converse ODE reduction for Model 4.(i)1.3d under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (-(16 / 3 : ℂ) * a + (256 / 3 : ℂ) * b * y3Case1 (x₁ t) (x₂ t)) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (-a * y1Case1 (x₁ t) (x₂ t) ^ 2 + b * y1Case1 (x₁ t) (x₂ t) ^ 5) t) :
    dx₁ = (6 * x₁ t)⁻¹ * (a * (7 * x₁ t + x₂ t) +
        b * (13 * x₁ t ^ 4 + 376 * x₁ t ^ 3 * x₂ t + 106 * (x₁ t * x₂ t) ^ 2 +
          16 * x₁ t * x₂ t ^ 3 + x₂ t ^ 4)) ∧
      dx₂ = (6 * x₁ t)⁻¹ * (a * (11 * x₁ t - 3 * x₂ t) +
        b * (473 * x₁ t ^ 4 + 408 * x₁ t ^ 3 * x₂ t - 318 * (x₁ t * x₂ t) ^ 2 -
          48 * x₁ t * x₂ t ^ 3 - 3 * x₂ t ^ 4)) :=
  case1_x_of_y13 hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃ (by rw [y1Case1_def, y3Case1_def]; field_simp; ring)
    (by rw [y1Case1_def, y3Case1_def]; field_simp; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.3d under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i13d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = (6 * x₁ t)⁻¹ * (a * (7 * x₁ t + x₂ t) +
          b * (13 * x₁ t ^ 4 + 376 * x₁ t ^ 3 * x₂ t + 106 * (x₁ t * x₂ t) ^ 2 +
            16 * x₁ t * x₂ t ^ 3 + x₂ t ^ 4)) ∧
        dx₂ = (6 * x₁ t)⁻¹ * (a * (11 * x₁ t - 3 * x₂ t) +
          b * (473 * x₁ t ^ 4 + 408 * x₁ t ^ 3 * x₂ t - 318 * (x₁ t * x₂ t) ^ 2 -
            48 * x₁ t * x₂ t ^ 3 - 3 * x₂ t ^ 4))) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-(16 / 3 : ℂ) * a + (256 / 3 : ℂ) * b * y3Case1 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
          (-a * y1Case1 (x₁ t) (x₂ t) ^ 2 + b * y1Case1 (x₁ t) (x₂ t) ^ 5) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i13d_y_ode_of_x_ode hx₁_ne (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₃⟩ ↦ model4i13d_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₁ hy₃⟩

/-- Forward ODE reduction for Model 4.(ii)1.3d to Case A.3.2 (`m₁ = 1, m₂ = 3`) under
`x₁ t + x₂ t ≠ 0`, with `α₀ = -8 a, α₁ = -16 b, β₀ = -(3 / 2) a, β₁ = -(3 / 16) b`. -/
theorem model4ii13d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ} (hs_ne : x₁ t + x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁ (a * ((x₁ t + 3 * x₂ t) / (x₁ t + x₂ t)) +
      b * (3 * x₁ t ^ 3 - x₁ t ^ 2 * x₂ t - 15 * x₁ t * x₂ t ^ 2 - 3 * x₂ t ^ 3)) t)
    (hx₂ : HasDerivAt x₂ (a * ((x₂ t + 3 * x₁ t) / (x₁ t + x₂ t)) +
      b * (3 * x₂ t ^ 3 - x₂ t ^ 2 * x₁ t - 15 * x₂ t * x₁ t ^ 2 - 3 * x₁ t ^ 3)) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-8 * a - 16 * b * y3Case2 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) (-(3 / 2 : ℂ) * a * y1Case2 (x₁ t) (x₂ t) ^ 2 -
          (3 / 16 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 5) t :=
  case2_y13_of_x hx₁ hx₂
    (by rw [y3Case2_def]; field_simp; ring) (by rw [y1Case2_def]; field_simp; ring)

/-- Converse ODE reduction for Model 4.(ii)1.3d under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-8 * a - 16 * b * y3Case2 (x₁ t) (x₂ t)) t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s))
      (-(3 / 2 : ℂ) * a * y1Case2 (x₁ t) (x₂ t) ^ 2 -
        (3 / 16 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 5) t) :
    dx₁ = a * ((x₁ t + 3 * x₂ t) / (x₁ t + x₂ t)) +
        b * (3 * x₁ t ^ 3 - x₁ t ^ 2 * x₂ t - 15 * x₁ t * x₂ t ^ 2 - 3 * x₂ t ^ 3) ∧
      dx₂ = a * ((x₂ t + 3 * x₁ t) / (x₁ t + x₂ t)) +
        b * (3 * x₂ t ^ 3 - x₂ t ^ 2 * x₁ t - 15 * x₂ t * x₁ t ^ 2 - 3 * x₁ t ^ 3) := by
  have hs_ne : x₁ t + x₂ t ≠ 0 := fun h ↦ hsq_ne (by linear_combination (x₁ t - x₂ t) * h)
  exact case2_x_of_y13 hsq_ne hx₁ hx₂ hy₁ hy₃ (by rw [y1Case2_def, y3Case2_def]; field_simp; ring)
    (by rw [y1Case2_def, y3Case2_def]; field_simp; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.3d under `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii13d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a * ((x₁ t + 3 * x₂ t) / (x₁ t + x₂ t)) +
          b * (3 * x₁ t ^ 3 - x₁ t ^ 2 * x₂ t - 15 * x₁ t * x₂ t ^ 2 - 3 * x₂ t ^ 3) ∧
        dx₂ = a * ((x₂ t + 3 * x₁ t) / (x₁ t + x₂ t)) +
          b * (3 * x₂ t ^ 3 - x₂ t ^ 2 * x₁ t - 15 * x₂ t * x₁ t ^ 2 - 3 * x₁ t ^ 3)) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-8 * a - 16 * b * y3Case2 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y3Case2 (x₁ s) (x₂ s)) (-(3 / 2 : ℂ) * a * y1Case2 (x₁ t) (x₂ t) ^ 2 -
            (3 / 16 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 5) t) := by
  have hs_ne : x₁ t + x₂ t ≠ 0 := fun h ↦ hsq_ne (by linear_combination (x₁ t - x₂ t) * h)
  exact ⟨fun ⟨h1, h2⟩ ↦ model4ii13d_y_ode_of_x_ode hs_ne (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₃⟩ ↦ model4ii13d_x_ode_of_y_ode hsq_ne hx₁ hx₂ hy₁ hy₃⟩

end Papers.arxiv_1904_00496

end

