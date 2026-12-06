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
import Mathlib.Tactic.Ring

/-!
# Solvable Planar Quartic Models for Pair `(2, 4)` (`arXiv:1904.00496v1`)

Subsections 4.31–4.38 (all 8 solvable dynamical models for coefficient pair $(y_2, y_4)$) of
`arXiv:1904.00496v1`, proved under standard Lean axioms.

## Main declarations

- Models `4.(i)2.4a`..`4.(ii)2.4d` (`Papers.arxiv_1904_00496.model4i24a_ode_iff` through
  `Papers.arxiv_1904_00496.model4ii24d_ode_iff`).
- Discrepancy witnesses `Papers.arxiv_1904_00496.model4i24a_literal_A1_exponents_counterexample`,
  `Papers.arxiv_1904_00496.model4ii24a_printed_sign_counterexample`,
  `Papers.arxiv_1904_00496.model4ii24b_printed_outer_xn_counterexample`, and
  `Papers.arxiv_1904_00496.model4ii24d_printed_beta1_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Subsections 4.31–4.38, `main.tex:1558–1765`:
Eqs. (58a)–(65), including Eq. (59) (`4ii24a`, `main.tex:1593`), Eq. (60a) (`4i24b`,
`main.tex:1627`), Eq. (61) (`4ii24b`, `main.tex:1657`), Eq. (62) (`4i24c`, `main.tex:1681`),
Eq. (63) (`4ii24c`, `main.tex:1698`), Eq. (64a) (`4i24d`, `main.tex:1717`), and Eq. (65) (`4ii24d`,
`main.tex:1744`)).

## Formalization Notes

- Subsection 4.31, Model `4.(i)2.4a`, lines 1582–1586 (`arXiv:1904.00496v1`): reduced exponents
  `2l + 1` and `l + 1` (`model4i24a_literal_A1_exponents_counterexample`).
- Subsection 4.32, Model `4.(ii)2.4a`, lines 1612–1617 (`arXiv:1904.00496v1`): positive signs
  `α₂ = +2c, β₂ = +5184c` and reduced exponents (`model4ii24a_printed_sign_counterexample`).
- Subsection 4.34, Model `4.(ii)2.4b`, lines 1658–1661 (`arXiv:1904.00496v1`): outer factor `x_n`
  multiplies only the `a`-polynomial (`model4ii24b_printed_outer_xn_counterexample`).
- Subsection 4.38, Model `4.(ii)2.4d`, line 1762 (`arXiv:1904.00496v1`): `β₁ = -2b` rather than
  `-9b` (`model4ii24d_printed_beta1_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma case1_y24_of_eq {x₁ x₂ : ℝ → ℂ} {f₁ f₂ R₂ R₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ f₁ t) (hx₂ : HasDerivAt x₂ f₂ t)
    (h₂ : 3 * ((2 * x₁ t + x₂ t) * f₁ + x₁ t * f₂) = R₂)
    (h₄ : x₁ t ^ 2 * (3 * x₂ t * f₁ + x₁ t * f₂) = R₄) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) R₂ t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) R₄ t :=
  ⟨h₂ ▸ hasDerivAt_y2Case1 hx₁ hx₂, h₄ ▸ hasDerivAt_y4Case1 hx₁ hx₂⟩

private lemma case1_x_of_y24_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ R₂ R₄ f₁ f₂ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) R₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) R₄ t)
    (h₁ : (x₁ t ^ 2 * R₂ - 3 * R₄) / (6 * x₁ t ^ 2 * (x₁ t - x₂ t)) = f₁)
    (h₂ : -(x₁ t ^ 2 * x₂ t * R₂ - (2 * x₁ t + x₂ t) * R₄) /
      (2 * x₁ t ^ 3 * (x₁ t - x₂ t)) = f₂) :
    dx₁ = f₁ ∧ dx₂ = f₂ := by
  obtain ⟨hd₁, hd₂⟩ := case1_dx1_dx2_of_dy2_dy4 hx₁ hx₂ hy₂ hy₄ hx₁_ne hx_ne
  exact ⟨hd₁.trans h₁, hd₂.trans h₂⟩

private lemma case2_y24_of_eq {x₁ x₂ : ℝ → ℂ} {f₁ f₂ R₂ R₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ f₁ t) (hx₂ : HasDerivAt x₂ f₂ t)
    (h₂ : 2 * ((x₁ t + 2 * x₂ t) * f₁ + (2 * x₁ t + x₂ t) * f₂) = R₂)
    (h₄ : 2 * x₁ t * x₂ t * (x₂ t * f₁ + x₁ t * f₂) = R₄) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) R₂ t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) R₄ t :=
  ⟨h₂ ▸ hasDerivAt_y2Case2 hx₁ hx₂, h₄ ▸ hasDerivAt_y4Case2 hx₁ hx₂⟩

private lemma case2_x_of_y24_eq {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ R₂ R₄ f₁ f₂ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) R₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s)) R₄ t)
    (h₁ : (x₁ t ^ 2 * x₂ t * R₂ - (2 * x₁ t + x₂ t) * R₄) /
      (2 * x₁ t * x₂ t * (x₁ t ^ 2 - x₂ t ^ 2)) = f₁)
    (h₂ : -(x₂ t ^ 2 * x₁ t * R₂ - (2 * x₂ t + x₁ t) * R₄) /
      (2 * x₁ t * x₂ t * (x₁ t ^ 2 - x₂ t ^ 2)) = f₂) :
    dx₁ = f₁ ∧ dx₂ = f₂ := by
  obtain ⟨hd₁, hd₂⟩ := case2_dx1_dx2_of_dy2_dy4 hx₁ hx₂ hy₂ hy₄ hx₁_ne hx₂_ne hsq_ne
  exact ⟨hd₁.trans h₁, hd₂.trans h₂⟩

private lemma add_ne_zero_of_sq_ne {u v : ℂ} (hsq : u ^ 2 ≠ v ^ 2) : u + v ≠ 0 := by
  intro h
  apply hsq
  linear_combination (u - v) * h

private lemma add_ne_zero_of_sq_ne_comm {u v : ℂ} (hsq : u ^ 2 ≠ v ^ 2) :
    u + v ≠ 0 ∧ v + u ≠ 0 ∧ u ^ 2 - v ^ 2 ≠ 0 :=
  ⟨add_ne_zero_of_sq_ne hsq, by rw [add_comm]; exact add_ne_zero_of_sq_ne hsq,
   sub_ne_zero.mpr hsq⟩

private lemma hasDerivAt_linear_traj (x₀ v : ℂ) :
    HasDerivAt (fun s : ℝ ↦ x₀ + v * (s : ℂ)) v 0 := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  simpa using (h.const_mul v).const_add x₀


/-! ### Section 1: Pair `(2, 4)` models (Subsections 4.31–4.38) -/

/-- First right-hand side of Model 4.(i)2.4a. -/
def model4i24aRhs1 (a b c x₁ x₂ : ℂ) : ℂ :=
  x₁ * (a + b * x₁ ^ 2 * (x₁ ^ 2 + 4 * x₁ * x₂ - x₂ ^ 2) +
    c * x₁ ^ 4 * (x₁ ^ 4 + 6 * x₁ ^ 3 * x₂ + 16 * (x₁ * x₂) ^ 2 -
      6 * x₁ * x₂ ^ 3 - x₂ ^ 4))

/-- Second right-hand side of Model 4.(i)2.4a. -/
def model4i24aRhs2 (a b c x₁ x₂ : ℂ) : ℂ :=
  x₂ * (a - b * x₁ ^ 2 * (3 * x₁ ^ 2 - 4 * x₁ * x₂ - 3 * x₂ ^ 2) +
    c * x₁ ^ 4 * (-3 * x₁ ^ 4 - 18 * x₁ ^ 3 * x₂ + 16 * (x₁ * x₂) ^ 2 +
      18 * x₁ * x₂ ^ 3 + 3 * x₂ ^ 4))

theorem model4i24aRhs1_def (a b c x₁ x₂ : ℂ) :
    model4i24aRhs1 a b c x₁ x₂ =
      x₁ * (a + b * x₁ ^ 2 * (x₁ ^ 2 + 4 * x₁ * x₂ - x₂ ^ 2) +
        c * x₁ ^ 4 * (x₁ ^ 4 + 6 * x₁ ^ 3 * x₂ + 16 * (x₁ * x₂) ^ 2 -
          6 * x₁ * x₂ ^ 3 - x₂ ^ 4)) := by rfl

theorem model4i24aRhs2_def (a b c x₁ x₂ : ℂ) :
    model4i24aRhs2 a b c x₁ x₂ =
      x₂ * (a - b * x₁ ^ 2 * (3 * x₁ ^ 2 - 4 * x₁ * x₂ - 3 * x₂ ^ 2) +
        c * x₁ ^ 4 * (-3 * x₁ ^ 4 - 18 * x₁ ^ 3 * x₂ + 16 * (x₁ * x₂) ^ 2 +
          18 * x₁ * x₂ ^ 3 + 3 * x₂ ^ 4)) := by rfl

/-- Forward ODE reduction for Model 4.(i)2.4a to reduced-exponent Case A.1 (`y₂^(2l+1)`,
`y₄^(l+1)`). -/
theorem model4i24a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4i24aRhs1 a b c (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i24aRhs2 a b c (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (2 * a * y2Case1 (x₁ t) (x₂ t) +
          (2 / 9 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 3 +
          (2 / 81 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 5) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (4 * a * y4Case1 (x₁ t) (x₂ t) +
          16 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
          64 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t := by
  apply case1_y24_of_eq hx₁ hx₂ <;>
    · simp only [model4i24aRhs1_def, model4i24aRhs2_def, y2Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model 4.(i)2.4a under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i24a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (2 * a * y2Case1 (x₁ t) (x₂ t) +
        (2 / 9 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 3 +
        (2 / 81 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 5) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (4 * a * y4Case1 (x₁ t) (x₂ t) +
        16 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
        64 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = model4i24aRhs1 a b c (x₁ t) (x₂ t) ∧
      dx₂ = model4i24aRhs2 a b c (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y24_eq hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case1_def, y4Case1_def, model4i24aRhs1_def, model4i24aRhs2_def]; field_simp; ring

/-- Equivalence between Model 4.(i)2.4a and reduced-exponent Case A.1 under `x₁ t ≠ 0` and
`x₁ t ≠ x₂ t`. -/
theorem model4i24a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i24aRhs1 a b c (x₁ t) (x₂ t) ∧
        dx₂ = model4i24aRhs2 a b c (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) +
            (2 / 9 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 3 +
            (2 / 81 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 5) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) +
            16 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
            64 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i24a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₂, hy₄⟩ ↦ model4i24a_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄⟩

/-- Counterexample showing that the unreduced Case A.1 exponents `(y₂^5, y₂^9)` and
`(y₄^3, y₄^5)` fail for Model 4.(i)2.4a when `b ≠ 0` and `c ≠ 0`. -/
theorem model4i24a_literal_A1_exponents_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a b c : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₁ t ≠ x₂ t ∧ b ≠ 0 ∧ c ≠ 0 ∧
      HasDerivAt x₁ (model4i24aRhs1 a b c (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ (model4i24aRhs2 a b c (x₁ t) (x₂ t)) t ∧
      ¬ HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) +
            (2 / 9 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 5 +
            (2 / 81 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 9) t ∧
      ¬ HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) +
            16 * b * y4Case1 (x₁ t) (x₂ t) ^ 3 +
            64 * c * y4Case1 (x₁ t) (x₂ t) ^ 5) t := by
  let x₁ : ℝ → ℂ := fun s ↦ 1 + model4i24aRhs1 1 1 1 1 2 * (s : ℂ)
  let x₂ : ℝ → ℂ := fun s ↦ 2 + model4i24aRhs2 1 1 1 1 2 * (s : ℂ)
  have hx₁ : HasDerivAt x₁ (model4i24aRhs1 1 1 1 (x₁ 0) (x₂ 0)) 0 := by
    simpa [x₁, x₂] using hasDerivAt_linear_traj 1 (model4i24aRhs1 1 1 1 1 2)
  have hx₂ : HasDerivAt x₂ (model4i24aRhs2 1 1 1 (x₁ 0) (x₂ 0)) 0 := by
    simpa [x₁, x₂] using hasDerivAt_linear_traj 2 (model4i24aRhs2 1 1 1 1 2)
  have hgood := model4i24a_y_ode_of_x_ode hx₁ hx₂
  refine ⟨x₁, x₂, 1, 1, 1, 0, by simp [x₁], by simp [x₁, x₂], one_ne_zero, one_ne_zero,
    hx₁, hx₂, ?_, ?_⟩
  · intro hbad; have heq := hgood.1.unique hbad
    simp [x₁, x₂, y2Case1_def, model4i24aRhs1_def, model4i24aRhs2_def] at heq; norm_num at heq
  · intro hbad; have heq := hgood.2.unique hbad
    simp [x₁, x₂, y4Case1_def, model4i24aRhs1_def, model4i24aRhs2_def] at heq; norm_num at heq

/-- Symmetric right-hand side `dx_n` for Model 4.(ii)2.4a evaluated at `(x_n, x_{n+1})`. -/
noncomputable def model4ii24aRhs (a b c u v : ℂ) : ℂ :=
  u * (a + (u + v)⁻¹ *
    (b * (u ^ 5 + 13 * u ^ 4 * v + 64 * u ^ 3 * v ^ 2 + 8 * u ^ 2 * v ^ 3 -
      13 * u * v ^ 4 - v ^ 5) +
     c * (u ^ 9 + 21 * u ^ 8 * v + 186 * u ^ 7 * v ^ 2 + 906 * u ^ 6 * v ^ 3 +
      2676 * u ^ 5 * v ^ 4 - 84 * u ^ 4 * v ^ 5 - 906 * u ^ 3 * v ^ 6 -
      186 * u ^ 2 * v ^ 7 - 21 * u * v ^ 8 - v ^ 9)))

theorem model4ii24aRhs_def (a b c u v : ℂ) :
    model4ii24aRhs a b c u v =
      u * (a + (u + v)⁻¹ *
        (b * (u ^ 5 + 13 * u ^ 4 * v + 64 * u ^ 3 * v ^ 2 + 8 * u ^ 2 * v ^ 3 -
          13 * u * v ^ 4 - v ^ 5) +
         c * (u ^ 9 + 21 * u ^ 8 * v + 186 * u ^ 7 * v ^ 2 + 906 * u ^ 6 * v ^ 3 +
          2676 * u ^ 5 * v ^ 4 - 84 * u ^ 4 * v ^ 5 - 906 * u ^ 3 * v ^ 6 -
          186 * u ^ 2 * v ^ 7 - 21 * u * v ^ 8 - v ^ 9))) := by rfl

/-- Forward ODE reduction for Model 4.(ii)2.4a to reduced-exponent Case A.1 with repaired
positive signs `α₂ = +2c, β₂ = +5184c` under `x₁ t + x₂ t ≠ 0`. -/
theorem model4ii24a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hs_ne : x₁ t + x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁ (model4ii24aRhs a b c (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii24aRhs a b c (x₂ t) (x₁ t)) t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (2 * a * y2Case2 (x₁ t) (x₂ t) +
          2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3 +
          2 * c * y2Case2 (x₁ t) (x₂ t) ^ 5) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (4 * a * y4Case2 (x₁ t) (x₂ t) +
          144 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
          5184 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t := by
  have hs_ne' : x₂ t + x₁ t ≠ 0 := by rwa [add_comm]
  apply case2_y24_of_eq hx₁ hx₂ <;>
    · simp only [model4ii24aRhs_def, y2Case2_def, y4Case2_def]; field_simp; ring

/-- Converse ODE recovery for Model 4.(ii)2.4a under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (2 * a * y2Case2 (x₁ t) (x₂ t) +
        2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3 +
        2 * c * y2Case2 (x₁ t) (x₂ t) ^ 5) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (4 * a * y4Case2 (x₁ t) (x₂ t) +
        144 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
        5184 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = model4ii24aRhs a b c (x₁ t) (x₂ t) ∧
      dx₂ = model4ii24aRhs a b c (x₂ t) (x₁ t) := by
  obtain ⟨hs_ne, hs_ne', hsub⟩ := add_ne_zero_of_sq_ne_comm hsq_ne
  apply case2_x_of_y24_eq hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case2_def, y4Case2_def, model4ii24aRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(ii)2.4a and repaired reduced-exponent Case A.1 under
`x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii24aRhs a b c (x₁ t) (x₂ t) ∧
        dx₂ = model4ii24aRhs a b c (x₂ t) (x₁ t)) ↔
      (HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (2 * a * y2Case2 (x₁ t) (x₂ t) +
            2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3 +
            2 * c * y2Case2 (x₁ t) (x₂ t) ^ 5) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) +
            144 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
            5184 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h1, h2⟩ ↦
     model4ii24a_y_ode_of_x_ode (add_ne_zero_of_sq_ne hsq_ne) (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₂, hy₄⟩ ↦
     model4ii24a_x_ode_of_y_ode hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄⟩

/-- Counterexample showing that the printed signs `α₂ = -2c` and `β₂ = -5184c` in
Model 4.(ii)2.4a fail whenever `c ≠ 0`. -/
theorem model4ii24a_printed_sign_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a b c : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ^ 2 ≠ x₂ t ^ 2 ∧ c ≠ 0 ∧
      HasDerivAt x₁ (model4ii24aRhs a b c (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ (model4ii24aRhs a b c (x₂ t) (x₁ t)) t ∧
      ¬ HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (2 * a * y2Case2 (x₁ t) (x₂ t) +
            2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3 -
            2 * c * y2Case2 (x₁ t) (x₂ t) ^ 5) t ∧
      ¬ HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) +
            144 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 -
            5184 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t := by
  let x₁ : ℝ → ℂ := fun s ↦ 1 + model4ii24aRhs 1 1 1 1 2 * (s : ℂ)
  let x₂ : ℝ → ℂ := fun s ↦ 2 + model4ii24aRhs 1 1 1 2 1 * (s : ℂ)
  have hx₁ : HasDerivAt x₁ (model4ii24aRhs 1 1 1 (x₁ 0) (x₂ 0)) 0 := by
    simpa [x₁, x₂] using hasDerivAt_linear_traj 1 (model4ii24aRhs 1 1 1 1 2)
  have hx₂ : HasDerivAt x₂ (model4ii24aRhs 1 1 1 (x₂ 0) (x₁ 0)) 0 := by
    simpa [x₁, x₂] using hasDerivAt_linear_traj 2 (model4ii24aRhs 1 1 1 2 1)
  have hgood := model4ii24a_y_ode_of_x_ode (by simp [x₁, x₂]; norm_num) hx₁ hx₂
  refine ⟨x₁, x₂, 1, 1, 1, 0, by simp [x₁], by simp [x₂], by simp [x₁, x₂]; norm_num,
    one_ne_zero, hx₁, hx₂, ?_, ?_⟩
  · intro hbad; have heq := hgood.1.unique hbad
    simp [x₁, x₂, y2Case2_def, model4ii24aRhs_def] at heq; norm_num at heq
  · intro hbad; have heq := hgood.2.unique hbad
    simp [x₁, x₂, y4Case2_def, model4ii24aRhs_def] at heq; norm_num at heq

/-- First right-hand side of Model 4.(i)2.4b. -/
noncomputable def model4i24bRhs1 (a₀ a₁ a₂ b₀ b₁ b₂ b₃ x₁ x₂ : ℂ) : ℂ :=
  let X := x₁ * (x₁ + x₂)
  x₁ * (a₀ + a₁ * X + a₂ * X ^ 2) +
    x₁⁻¹ * (b₀ + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3)

/-- Second right-hand side of Model 4.(i)2.4b. -/
noncomputable def model4i24bRhs2 (a₀ a₁ a₂ b₀ b₁ b₂ b₃ x₁ x₂ : ℂ) : ℂ :=
  let X := x₁ * (x₁ + x₂)
  x₂ * (a₀ + a₁ * X + a₂ * X ^ 2) +
    (2 * x₁ - x₂) / x₁ ^ 2 * (b₀ + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3)

theorem model4i24bRhs1_def (a₀ a₁ a₂ b₀ b₁ b₂ b₃ x₁ x₂ : ℂ) :
    model4i24bRhs1 a₀ a₁ a₂ b₀ b₁ b₂ b₃ x₁ x₂ =
      x₁ * (a₀ + a₁ * (x₁ * (x₁ + x₂)) + a₂ * (x₁ * (x₁ + x₂)) ^ 2) +
        x₁⁻¹ * (b₀ + b₁ * (x₁ * (x₁ + x₂)) + b₂ * (x₁ * (x₁ + x₂)) ^ 2 +
          b₃ * (x₁ * (x₁ + x₂)) ^ 3) := by rfl

theorem model4i24bRhs2_def (a₀ a₁ a₂ b₀ b₁ b₂ b₃ x₁ x₂ : ℂ) :
    model4i24bRhs2 a₀ a₁ a₂ b₀ b₁ b₂ b₃ x₁ x₂ =
      x₂ * (a₀ + a₁ * (x₁ * (x₁ + x₂)) + a₂ * (x₁ * (x₁ + x₂)) ^ 2) +
        (2 * x₁ - x₂) / x₁ ^ 2 * (b₀ + b₁ * (x₁ * (x₁ + x₂)) +
          b₂ * (x₁ * (x₁ + x₂)) ^ 2 + b₃ * (x₁ * (x₁ + x₂)) ^ 3) := by rfl

/-- Forward ODE reduction for Model 4.(i)2.4b to Case A.2 (`m₁ = 2, m₂ = 4, L = 3`) under
`x₁ t ≠ 0`. -/
theorem model4i24b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0)
    (hx₁ : HasDerivAt x₁ (model4i24bRhs1 a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i24bRhs2 a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (12 * b₀ + (2 * a₀ + 4 * b₁) * y2Case1 (x₁ t) (x₂ t) +
          ((2 / 3 : ℂ) * a₁ + (4 / 3 : ℂ) * b₂) * y2Case1 (x₁ t) (x₂ t) ^ 2 +
          ((2 / 9 : ℂ) * a₂ + (4 / 9 : ℂ) * b₃) * y2Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (y4Case1 (x₁ t) (x₂ t) * (4 * a₀ + (4 / 3 : ℂ) * a₁ * y2Case1 (x₁ t) (x₂ t) +
            (4 / 9 : ℂ) * a₂ * y2Case1 (x₁ t) (x₂ t) ^ 2) +
          ((2 / 3 : ℂ) * b₀ * y2Case1 (x₁ t) (x₂ t) +
            (2 / 9 : ℂ) * b₁ * y2Case1 (x₁ t) (x₂ t) ^ 2 +
            (2 / 27 : ℂ) * b₂ * y2Case1 (x₁ t) (x₂ t) ^ 3 +
            (2 / 81 : ℂ) * b₃ * y2Case1 (x₁ t) (x₂ t) ^ 4)) t := by
  apply case1_y24_of_eq hx₁ hx₂ <;>
    · simp only [model4i24bRhs1_def, model4i24bRhs2_def, y2Case1_def, y4Case1_def]
      field_simp; ring

/-- Converse ODE recovery for Model 4.(i)2.4b under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i24b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (12 * b₀ + (2 * a₀ + 4 * b₁) * y2Case1 (x₁ t) (x₂ t) +
        ((2 / 3 : ℂ) * a₁ + (4 / 3 : ℂ) * b₂) * y2Case1 (x₁ t) (x₂ t) ^ 2 +
        ((2 / 9 : ℂ) * a₂ + (4 / 9 : ℂ) * b₃) * y2Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (y4Case1 (x₁ t) (x₂ t) * (4 * a₀ + (4 / 3 : ℂ) * a₁ * y2Case1 (x₁ t) (x₂ t) +
          (4 / 9 : ℂ) * a₂ * y2Case1 (x₁ t) (x₂ t) ^ 2) +
        ((2 / 3 : ℂ) * b₀ * y2Case1 (x₁ t) (x₂ t) +
          (2 / 9 : ℂ) * b₁ * y2Case1 (x₁ t) (x₂ t) ^ 2 +
          (2 / 27 : ℂ) * b₂ * y2Case1 (x₁ t) (x₂ t) ^ 3 +
          (2 / 81 : ℂ) * b₃ * y2Case1 (x₁ t) (x₂ t) ^ 4)) t) :
    dx₁ = model4i24bRhs1 a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t) ∧
      dx₂ = model4i24bRhs2 a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y24_eq hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case1_def, y4Case1_def, model4i24bRhs1_def, model4i24bRhs2_def]
      field_simp; ring

/-- Equivalence between Model 4.(i)2.4b and Case A.2 under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i24b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i24bRhs1 a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t) ∧
        dx₂ = model4i24bRhs2 a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (12 * b₀ + (2 * a₀ + 4 * b₁) * y2Case1 (x₁ t) (x₂ t) +
            ((2 / 3 : ℂ) * a₁ + (4 / 3 : ℂ) * b₂) * y2Case1 (x₁ t) (x₂ t) ^ 2 +
            ((2 / 9 : ℂ) * a₂ + (4 / 9 : ℂ) * b₃) * y2Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (y4Case1 (x₁ t) (x₂ t) * (4 * a₀ + (4 / 3 : ℂ) * a₁ * y2Case1 (x₁ t) (x₂ t) +
              (4 / 9 : ℂ) * a₂ * y2Case1 (x₁ t) (x₂ t) ^ 2) +
            ((2 / 3 : ℂ) * b₀ * y2Case1 (x₁ t) (x₂ t) +
              (2 / 9 : ℂ) * b₁ * y2Case1 (x₁ t) (x₂ t) ^ 2 +
              (2 / 27 : ℂ) * b₂ * y2Case1 (x₁ t) (x₂ t) ^ 3 +
              (2 / 81 : ℂ) * b₃ * y2Case1 (x₁ t) (x₂ t) ^ 4)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i24b_y_ode_of_x_ode hx₁_ne (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₂, hy₄⟩ ↦ model4i24b_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄⟩

/-- Repaired symmetric right-hand side `dx_n` for Model 4.(ii)2.4b (without the printed outer
factor `x_n` on the `b`-fraction). -/
noncomputable def model4ii24bRhs (a₀ a₁ a₂ b₀ b₁ b₂ b₃ u v : ℂ) : ℂ :=
  let X := u ^ 2 + 4 * u * v + v ^ 2
  u * (a₀ + a₁ * X + a₂ * X ^ 2) +
    ((-2 * u ^ 2 + 7 * u * v + v ^ 2) / (u * v * (u + v))) *
      (b₀ + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3)

theorem model4ii24bRhs_def (a₀ a₁ a₂ b₀ b₁ b₂ b₃ u v : ℂ) :
    model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ u v =
      u * (a₀ + a₁ * (u ^ 2 + 4 * u * v + v ^ 2) +
          a₂ * (u ^ 2 + 4 * u * v + v ^ 2) ^ 2) +
        ((-2 * u ^ 2 + 7 * u * v + v ^ 2) / (u * v * (u + v))) *
          (b₀ + b₁ * (u ^ 2 + 4 * u * v + v ^ 2) +
            b₂ * (u ^ 2 + 4 * u * v + v ^ 2) ^ 2 +
            b₃ * (u ^ 2 + 4 * u * v + v ^ 2) ^ 3) := by rfl

/-- Forward ODE reduction for the repaired Model 4.(ii)2.4b to Case A.2 (`m₁ = 2, m₂ = 4, L = 3`)
under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t + x₂ t ≠ 0`. -/
theorem model4ii24b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hs_ne : x₁ t + x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁ (model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₂ t) (x₁ t)) t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (36 * b₀ + (2 * a₀ + 36 * b₁) * y2Case2 (x₁ t) (x₂ t) +
          (2 * a₁ + 36 * b₂) * y2Case2 (x₁ t) (x₂ t) ^ 2 +
          (2 * a₂ + 36 * b₃) * y2Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (y4Case2 (x₁ t) (x₂ t) * (4 * a₀ + 4 * a₁ * y2Case2 (x₁ t) (x₂ t) +
            4 * a₂ * y2Case2 (x₁ t) (x₂ t) ^ 2) +
          (2 * b₀ * y2Case2 (x₁ t) (x₂ t) + 2 * b₁ * y2Case2 (x₁ t) (x₂ t) ^ 2 +
            2 * b₂ * y2Case2 (x₁ t) (x₂ t) ^ 3 +
            2 * b₃ * y2Case2 (x₁ t) (x₂ t) ^ 4)) t := by
  have hs_ne' : x₂ t + x₁ t ≠ 0 := by rwa [add_comm]
  apply case2_y24_of_eq hx₁ hx₂ <;>
    · simp only [model4ii24bRhs_def, y2Case2_def, y4Case2_def]
      field_simp; ring

/-- Converse ODE recovery for the repaired Model 4.(ii)2.4b under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (36 * b₀ + (2 * a₀ + 36 * b₁) * y2Case2 (x₁ t) (x₂ t) +
        (2 * a₁ + 36 * b₂) * y2Case2 (x₁ t) (x₂ t) ^ 2 +
        (2 * a₂ + 36 * b₃) * y2Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (y4Case2 (x₁ t) (x₂ t) * (4 * a₀ + 4 * a₁ * y2Case2 (x₁ t) (x₂ t) +
          4 * a₂ * y2Case2 (x₁ t) (x₂ t) ^ 2) +
        (2 * b₀ * y2Case2 (x₁ t) (x₂ t) + 2 * b₁ * y2Case2 (x₁ t) (x₂ t) ^ 2 +
          2 * b₂ * y2Case2 (x₁ t) (x₂ t) ^ 3 +
          2 * b₃ * y2Case2 (x₁ t) (x₂ t) ^ 4)) t) :
    dx₁ = model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t) ∧
      dx₂ = model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₂ t) (x₁ t) := by
  obtain ⟨hs_ne, hs_ne', hsub⟩ := add_ne_zero_of_sq_ne_comm hsq_ne
  apply case2_x_of_y24_eq hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case2_def, y4Case2_def, model4ii24bRhs_def]
      field_simp; ring

/-- Equivalence between the repaired Model 4.(ii)2.4b and Case A.2 under `x₁ t ≠ 0`, `x₂ t ≠ 0`,
and `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₁ t) (x₂ t) ∧
        dx₂ = model4ii24bRhs a₀ a₁ a₂ b₀ b₁ b₂ b₃ (x₂ t) (x₁ t)) ↔
      (HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (36 * b₀ + (2 * a₀ + 36 * b₁) * y2Case2 (x₁ t) (x₂ t) +
            (2 * a₁ + 36 * b₂) * y2Case2 (x₁ t) (x₂ t) ^ 2 +
            (2 * a₂ + 36 * b₃) * y2Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (y4Case2 (x₁ t) (x₂ t) * (4 * a₀ + 4 * a₁ * y2Case2 (x₁ t) (x₂ t) +
              4 * a₂ * y2Case2 (x₁ t) (x₂ t) ^ 2) +
            (2 * b₀ * y2Case2 (x₁ t) (x₂ t) + 2 * b₁ * y2Case2 (x₁ t) (x₂ t) ^ 2 +
              2 * b₂ * y2Case2 (x₁ t) (x₂ t) ^ 3 +
              2 * b₃ * y2Case2 (x₁ t) (x₂ t) ^ 4)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii24b_y_ode_of_x_ode hx₁_ne hx₂_ne
     (add_ne_zero_of_sq_ne hsq_ne) (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₂, hy₄⟩ ↦
     model4ii24b_x_ode_of_y_ode hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄⟩

/-- Counterexample showing that the printed outer factor `x_n` multiplying the `b`-fraction in
Model 4.(ii)2.4b violates the stated Case A.2 system for `b₀ = 1`. -/
theorem model4ii24b_printed_outer_xn_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (b₀ : ℂ) (t : ℝ),
      let rhsPrinted : ℂ → ℂ → ℂ := fun u v ↦
        u * ((-2 * u ^ 2 + 7 * u * v + v ^ 2) / (u * v * (u + v)) * b₀)
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ^ 2 ≠ x₂ t ^ 2 ∧ b₀ = 1 ∧
      HasDerivAt x₁ (rhsPrinted (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ (rhsPrinted (x₂ t) (x₁ t)) t ∧
      ¬ HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) (36 * b₀) t ∧
      ¬ HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (2 * b₀ * y2Case2 (x₁ t) (x₂ t)) t := by
  let v₁ : ℂ := 1 * ((-2 * (1 : ℂ) ^ 2 + 7 * 1 * 2 + 2 ^ 2) / (1 * 2 * (1 + 2)) * 1)
  let v₂ : ℂ := 2 * ((-2 * (2 : ℂ) ^ 2 + 7 * 2 * 1 + 1 ^ 2) / (2 * 1 * (2 + 1)) * 1)
  let x₁ : ℝ → ℂ := fun s ↦ 1 + v₁ * (s : ℂ)
  let x₂ : ℝ → ℂ := fun s ↦ 2 + v₂ * (s : ℂ)
  have hx₁ : HasDerivAt x₁
      (x₁ 0 * ((-2 * x₁ 0 ^ 2 + 7 * x₁ 0 * x₂ 0 + x₂ 0 ^ 2) /
        (x₁ 0 * x₂ 0 * (x₁ 0 + x₂ 0)) * 1)) 0 := by
    simpa [x₁, x₂, v₁] using hasDerivAt_linear_traj 1 v₁
  have hx₂ : HasDerivAt x₂
      (x₂ 0 * ((-2 * x₂ 0 ^ 2 + 7 * x₂ 0 * x₁ 0 + x₁ 0 ^ 2) /
        (x₂ 0 * x₁ 0 * (x₂ 0 + x₁ 0)) * 1)) 0 := by
    simpa [x₁, x₂, v₂] using hasDerivAt_linear_traj 2 v₂
  refine ⟨x₁, x₂, 1, 0, by simp [x₁], by simp [x₂], by simp [x₁, x₂]; norm_num, rfl,
    hx₁, hx₂, ?_, ?_⟩
  · intro hbad; have heq := (hasDerivAt_y2Case2 hx₁ hx₂).unique hbad
    simp [x₁, x₂, v₁, v₂] at heq; norm_num at heq
  · intro hbad; have heq := (hasDerivAt_y4Case2 hx₁ hx₂).unique hbad
    simp [x₁, x₂, v₁, v₂, y2Case2_def] at heq; norm_num at heq

/-- Right-hand side of Model 4.(i)2.4c evaluated at `u ∈ {x₁, x₂}` with `X = x₁ ^ 3 * x₂`. -/
def model4i24cRhs (a b c u x₁ x₂ : ℂ) : ℂ :=
  u * (a + b * (x₁ ^ 3 * x₂) + c * (x₁ ^ 3 * x₂) ^ 2)

theorem model4i24cRhs_def (a b c u x₁ x₂ : ℂ) :
    model4i24cRhs a b c u x₁ x₂ = u * (a + b * (x₁ ^ 3 * x₂) + c * (x₁ ^ 3 * x₂) ^ 2) := by rfl

/-- Forward ODE reduction for Model 4.(i)2.4c to Case A.2 (`m₁ = 4, m₂ = 2, L = 3`). -/
theorem model4i24c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4i24cRhs a b c (x₁ t) (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i24cRhs a b c (x₂ t) (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
          4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (y2Case1 (x₁ t) (x₂ t) * (2 * a + 2 * b * y4Case1 (x₁ t) (x₂ t) +
          2 * c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case1_y24_of_eq hx₁ hx₂ ?_ ?_).symm <;>
    · simp only [model4i24cRhs_def, y2Case1_def, y4Case1_def]; ring

/-- Converse ODE recovery for Model 4.(i)2.4c under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i24c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
        4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (y2Case1 (x₁ t) (x₂ t) * (2 * a + 2 * b * y4Case1 (x₁ t) (x₂ t) +
        2 * c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = model4i24cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
      dx₂ = model4i24cRhs a b c (x₂ t) (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y24_eq hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case1_def, y4Case1_def, model4i24cRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(i)2.4c and Case A.2 (`m₁ = 4, m₂ = 2, L = 3`) under `x₁ t ≠ 0`
and `x₁ t ≠ x₂ t`. -/
theorem model4i24c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i24cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
        dx₂ = model4i24cRhs a b c (x₂ t) (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          (4 * a * y4Case1 (x₁ t) (x₂ t) + 4 * b * y4Case1 (x₁ t) (x₂ t) ^ 2 +
            4 * c * y4Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (y2Case1 (x₁ t) (x₂ t) * (2 * a + 2 * b * y4Case1 (x₁ t) (x₂ t) +
            2 * c * y4Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i24c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₄, hy₂⟩ ↦ model4i24c_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₄ hy₂⟩

/-- Right-hand side of Model 4.(ii)2.4c evaluated at `u ∈ {x₁, x₂}` with `X = (x₁ * x₂) ^ 2`. -/
def model4ii24cRhs (a b c u x₁ x₂ : ℂ) : ℂ :=
  u * (a + b * (x₁ * x₂) ^ 2 + c * ((x₁ * x₂) ^ 2) ^ 2)

theorem model4ii24cRhs_def (a b c u x₁ x₂ : ℂ) :
    model4ii24cRhs a b c u x₁ x₂ =
      u * (a + b * (x₁ * x₂) ^ 2 + c * ((x₁ * x₂) ^ 2) ^ 2) := by rfl

/-- Forward ODE reduction for Model 4.(ii)2.4c to Case A.2 (`m₁ = 4, m₂ = 2, L = 3`). -/
theorem model4ii24c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (model4ii24cRhs a b c (x₁ t) (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii24cRhs a b c (x₂ t) (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
          4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (y2Case2 (x₁ t) (x₂ t) * (2 * a + 2 * b * y4Case2 (x₁ t) (x₂ t) +
          2 * c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t := by
  refine (case2_y24_of_eq hx₁ hx₂ ?_ ?_).symm <;>
    · simp only [model4ii24cRhs_def, y2Case2_def, y4Case2_def]; ring

/-- Converse ODE recovery for Model 4.(ii)2.4c under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
        4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (y2Case2 (x₁ t) (x₂ t) * (2 * a + 2 * b * y4Case2 (x₁ t) (x₂ t) +
        2 * c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = model4ii24cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
      dx₂ = model4ii24cRhs a b c (x₂ t) (x₁ t) (x₂ t) := by
  have hsub : x₁ t ^ 2 - x₂ t ^ 2 ≠ 0 := sub_ne_zero.mpr hsq_ne
  apply case2_x_of_y24_eq hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case2_def, y4Case2_def, model4ii24cRhs_def]; field_simp; ring

/-- Equivalence between Model 4.(ii)2.4c and Case A.2 (`m₁ = 4, m₂ = 2, L = 3`) under
`x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii24cRhs a b c (x₁ t) (x₁ t) (x₂ t) ∧
        dx₂ = model4ii24cRhs a b c (x₂ t) (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (4 * a * y4Case2 (x₁ t) (x₂ t) + 4 * b * y4Case2 (x₁ t) (x₂ t) ^ 2 +
            4 * c * y4Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (y2Case2 (x₁ t) (x₂ t) * (2 * a + 2 * b * y4Case2 (x₁ t) (x₂ t) +
            2 * c * y4Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii24c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₄, hy₂⟩ ↦ model4ii24c_x_ode_of_y_ode hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₄ hy₂⟩

/-- First right-hand side of Model 4.(i)2.4d. -/
noncomputable def model4i24dRhs1 (a b x₁ x₂ : ℂ) : ℂ :=
  x₁⁻¹ * (a + b * x₁ ^ 2 * (x₁ ^ 2 - 4 * x₁ * x₂ - x₂ ^ 2))

/-- Second right-hand side of Model 4.(i)2.4d. -/
noncomputable def model4i24dRhs2 (a b x₁ x₂ : ℂ) : ℂ :=
  (x₁ ^ 2)⁻¹ * (a * (2 * x₁ - x₂) -
    b * x₁ ^ 2 * (2 * x₁ ^ 3 + 9 * x₁ ^ 2 * x₂ - 6 * x₁ * x₂ ^ 2 - x₂ ^ 3))

theorem model4i24dRhs1_def (a b x₁ x₂ : ℂ) :
    model4i24dRhs1 a b x₁ x₂ =
      x₁⁻¹ * (a + b * x₁ ^ 2 * (x₁ ^ 2 - 4 * x₁ * x₂ - x₂ ^ 2)) := by rfl

theorem model4i24dRhs2_def (a b x₁ x₂ : ℂ) :
    model4i24dRhs2 a b x₁ x₂ =
      (x₁ ^ 2)⁻¹ * (a * (2 * x₁ - x₂) -
        b * x₁ ^ 2 * (2 * x₁ ^ 3 + 9 * x₁ ^ 2 * x₂ - 6 * x₁ * x₂ ^ 2 - x₂ ^ 3)) := by rfl

/-- Forward ODE reduction for Model 4.(i)2.4d to Case A.3.1 (`m₁ = 2, m₂ = 4`) under
`x₁ t ≠ 0`. -/
theorem model4i24d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0)
    (hx₁ : HasDerivAt x₁ (model4i24dRhs1 a b (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4i24dRhs2 a b (x₁ t) (x₂ t)) t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (12 * a - 48 * b * y4Case1 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
        ((2 / 3 : ℂ) * a * y2Case1 (x₁ t) (x₂ t) -
          (2 / 27 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 3) t := by
  apply case1_y24_of_eq hx₁ hx₂ <;>
    · simp only [model4i24dRhs1_def, model4i24dRhs2_def, y2Case1_def, y4Case1_def]
      field_simp; ring

/-- Converse ODE recovery for Model 4.(i)2.4d under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i24d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (12 * a - 48 * b * y4Case1 (x₁ t) (x₂ t)) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      ((2 / 3 : ℂ) * a * y2Case1 (x₁ t) (x₂ t) -
        (2 / 27 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = model4i24dRhs1 a b (x₁ t) (x₂ t) ∧
      dx₂ = model4i24dRhs2 a b (x₁ t) (x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  apply case1_x_of_y24_eq hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case1_def, y4Case1_def, model4i24dRhs1_def, model4i24dRhs2_def]
      field_simp; ring

/-- Equivalence between Model 4.(i)2.4d and Case A.3.1 under `x₁ t ≠ 0` and `x₁ t ≠ x₂ t`. -/
theorem model4i24d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4i24dRhs1 a b (x₁ t) (x₂ t) ∧
        dx₂ = model4i24dRhs2 a b (x₁ t) (x₂ t)) ↔
      (HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (12 * a - 48 * b * y4Case1 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
          ((2 / 3 : ℂ) * a * y2Case1 (x₁ t) (x₂ t) -
            (2 / 27 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i24d_y_ode_of_x_ode hx₁_ne (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₂, hy₄⟩ ↦ model4i24d_x_ode_of_y_ode hx₁_ne hx_ne hx₁ hx₂ hy₂ hy₄⟩

/-- Symmetric right-hand side `dx_n` for Model 4.(ii)2.4d evaluated at `(x_n, x_{n+1})`. -/
noncomputable def model4ii24dRhs (a b u v : ℂ) : ℂ :=
  (u * v * (u + v))⁻¹ *
    (a * (2 * u ^ 2 - 7 * u * v - v ^ 2) +
     b * (2 * u ^ 6 + 27 * u ^ 5 * v + 141 * u ^ 4 * v ^ 2 -
       280 * (u * v) ^ 3 - 90 * u ^ 2 * v ^ 4 - 15 * u * v ^ 5 - v ^ 6))

theorem model4ii24dRhs_def (a b u v : ℂ) :
    model4ii24dRhs a b u v =
      (u * v * (u + v))⁻¹ *
        (a * (2 * u ^ 2 - 7 * u * v - v ^ 2) +
         b * (2 * u ^ 6 + 27 * u ^ 5 * v + 141 * u ^ 4 * v ^ 2 -
           280 * (u * v) ^ 3 - 90 * u ^ 2 * v ^ 4 - 15 * u * v ^ 5 - v ^ 6)) := by rfl

/-- Forward ODE reduction for Model 4.(ii)2.4d to Case A.3.1 (`m₁ = 2, m₂ = 4`) with repaired
`β₁ = -2b` under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and `x₁ t + x₂ t ≠ 0`. -/
theorem model4ii24d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hs_ne : x₁ t + x₂ t ≠ 0)
    (hx₁ : HasDerivAt x₁ (model4ii24dRhs a b (x₁ t) (x₂ t)) t)
    (hx₂ : HasDerivAt x₂ (model4ii24dRhs a b (x₂ t) (x₁ t)) t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (-36 * a - 1296 * b * y4Case2 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
        (-2 * a * y2Case2 (x₁ t) (x₂ t) - 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3) t := by
  have hs_ne' : x₂ t + x₁ t ≠ 0 := by rwa [add_comm]
  apply case2_y24_of_eq hx₁ hx₂ <;>
    · simp only [model4ii24dRhs_def, y2Case2_def, y4Case2_def]
      field_simp; ring

/-- Converse ODE recovery for Model 4.(ii)2.4d under `x₁ t ≠ 0`, `x₂ t ≠ 0`, and
`x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (-36 * a - 1296 * b * y4Case2 (x₁ t) (x₂ t)) t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
      (-2 * a * y2Case2 (x₁ t) (x₂ t) - 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = model4ii24dRhs a b (x₁ t) (x₂ t) ∧
      dx₂ = model4ii24dRhs a b (x₂ t) (x₁ t) := by
  obtain ⟨hs_ne, hs_ne', hsub⟩ := add_ne_zero_of_sq_ne_comm hsq_ne
  apply case2_x_of_y24_eq hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄ <;>
    · simp only [y2Case2_def, y4Case2_def, model4ii24dRhs_def]
      field_simp; ring

/-- Equivalence between Model 4.(ii)2.4d and Case A.3.1 (repaired `β₁ = -2b`) under `x₁ t ≠ 0`,
`x₂ t ≠ 0`, and `x₁ t ^ 2 ≠ x₂ t ^ 2`. -/
theorem model4ii24d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx₁_ne : x₁ t ≠ 0) (hx₂_ne : x₂ t ≠ 0) (hsq_ne : x₁ t ^ 2 ≠ x₂ t ^ 2)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = model4ii24dRhs a b (x₁ t) (x₂ t) ∧
        dx₂ = model4ii24dRhs a b (x₂ t) (x₁ t)) ↔
      (HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (-36 * a - 1296 * b * y4Case2 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (-2 * a * y2Case2 (x₁ t) (x₂ t) -
            2 * b * y2Case2 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii24d_y_ode_of_x_ode hx₁_ne hx₂_ne
     (add_ne_zero_of_sq_ne hsq_ne) (h1 ▸ hx₁) (h2 ▸ hx₂),
   fun ⟨hy₂, hy₄⟩ ↦
     model4ii24d_x_ode_of_y_ode hx₁_ne hx₂_ne hsq_ne hx₁ hx₂ hy₂ hy₄⟩

/-- Counterexample showing that the printed `β₁ = -9b` in Model 4.(ii)2.4d fails for `b = 1`. -/
theorem model4ii24d_printed_beta1_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (a b : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ^ 2 ≠ x₂ t ^ 2 ∧ b = 1 ∧
      HasDerivAt x₁ (model4ii24dRhs a b (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ (model4ii24dRhs a b (x₂ t) (x₁ t)) t ∧
      ¬ HasDerivAt (fun s ↦ y4Case2 (x₁ s) (x₂ s))
          (-2 * a * y2Case2 (x₁ t) (x₂ t) -
            9 * b * y2Case2 (x₁ t) (x₂ t) ^ 3) t := by
  let x₁ : ℝ → ℂ := fun s ↦ 1 + model4ii24dRhs 1 1 1 2 * (s : ℂ)
  let x₂ : ℝ → ℂ := fun s ↦ 2 + model4ii24dRhs 1 1 2 1 * (s : ℂ)
  have hx₁ : HasDerivAt x₁ (model4ii24dRhs 1 1 (x₁ 0) (x₂ 0)) 0 := by
    simpa [x₁, x₂] using hasDerivAt_linear_traj 1 (model4ii24dRhs 1 1 1 2)
  have hx₂ : HasDerivAt x₂ (model4ii24dRhs 1 1 (x₂ 0) (x₁ 0)) 0 := by
    simpa [x₁, x₂] using hasDerivAt_linear_traj 2 (model4ii24dRhs 1 1 2 1)
  have hgood := model4ii24d_y_ode_of_x_ode (by simp [x₁]) (by simp [x₂])
    (by simp [x₁, x₂]; norm_num) hx₁ hx₂
  refine ⟨x₁, x₂, 1, 1, 0, by simp [x₁], by simp [x₂], by simp [x₁, x₂]; norm_num, rfl,
    hx₁, hx₂, ?_⟩
  intro hbad
  have heq := hgood.2.unique hbad
  simp [x₁, x₂, y2Case2_def] at heq
  norm_num at heq

end Papers.arxiv_1904_00496

end

