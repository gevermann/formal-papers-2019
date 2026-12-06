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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solvable Planar Quartic Models for Pair `(1, 2)` (`arXiv:1904.00496v1`)

Subsections 4.1–4.8 (all 8 solvable dynamical models for coefficient pair $(y_1, y_2)$, including
the arbitrary-$L$ families of Subsections 4.3 and 4.4) of `arXiv:1904.00496v1`, proved under
standard Lean axioms.

## Main declarations

- Models `4.(i)1.2a`..`4.(ii)1.2d` (`Papers.arxiv_1904_00496.model4i12a_ode_iff` through
  `Papers.arxiv_1904_00496.model4ii12d_ode_iff`, plus arbitrary-$L$ families
  `Papers.arxiv_1904_00496.model4i12b_gen_ode_iff` and
  `Papers.arxiv_1904_00496.model4ii12b_gen_ode_iff`).
- `Papers.arxiv_1904_00496.model4i12a_printed_params_counterexample`: discrepancy witness for
  Subsection 4.1.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Subsections 4.1–4.8, `main.tex:852–1043`:
Eqs. (28a)–(35), including Eq. (30a) (`4i12bb`, `main.tex:896`), Eq. (31a) (`4ii12b`,
`main.tex:933`), Eq. (32) (`4i12c`, `main.tex:970`), Eq. (33) (`4ii12c`, `main.tex:987`), and
Eqs. (34a)–(34b) (`4i12da`, `4i12db`, `main.tex:1007–1011`)).

## Formalization Notes

- Subsection 4.1, Model `4.(i)1.2a`, line 870 (`arXiv:1904.00496v1`): repaired parameters
  `α₁ = b, β₁ = (16 / 3) b` rather than `α₁ = 3 b, β₁ = 16 b`
  (`model4i12a_printed_params_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma case1_y12_of_x {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (h1 : -(3 * dx₁ + dx₂) = dy₁) (h2 : 3 * ((2 * x₁ t + x₂ t) * dx₁ + x₁ t * dx₂) = dy₂) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t :=
  ⟨h1 ▸ hasDerivAt_y1Case1 hx₁ hx₂, h2 ▸ hasDerivAt_y2Case1 hx₁ hx₂⟩

private lemma case1_x_of_y12 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₁ rhs₂ dy₁ dy₂ : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (h1 : -(3 * x₁ t * dy₁ + dy₂) = rhs₁ * (3 * (x₁ t - x₂ t)))
    (h2 : (2 * x₁ t + x₂ t) * dy₁ + dy₂ = rhs₂ * (x₁ t - x₂ t)) : dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  obtain ⟨e1, e2⟩ := case1_dx1_dx2_of_dy1_dy2 hx₁ hx₂ hy₁ hy₂ hx_ne
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  exact ⟨e1.trans ((div_eq_iff (mul_ne_zero (by norm_num) hsub)).mpr h1),
    e2.trans ((div_eq_iff hsub).mpr h2)⟩

private lemma case2_y12_of_x {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (h1 : -2 * (dx₁ + dx₂) = dy₁)
    (h2 : 2 * ((x₁ t + 2 * x₂ t) * dx₁ + (2 * x₁ t + x₂ t) * dx₂) = dy₂) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t :=
  ⟨h1 ▸ hasDerivAt_y1Case2 hx₁ hx₂, h2 ▸ hasDerivAt_y2Case2 hx₁ hx₂⟩

private lemma case2_x_of_y12 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ rhs₁ rhs₂ dy₁ dy₂ : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) dy₂ t)
    (h1 : -((2 * x₁ t + x₂ t) * dy₁ + dy₂) = rhs₁ * (2 * (x₁ t - x₂ t)))
    (h2 : (x₁ t + 2 * x₂ t) * dy₁ + dy₂ = rhs₂ * (2 * (x₁ t - x₂ t))) :
    dx₁ = rhs₁ ∧ dx₂ = rhs₂ := by
  obtain ⟨e1, e2⟩ := case2_dx1_dx2_of_dy1_dy2 hx₁ hx₂ hy₁ hy₂ hx_ne
  have hden : 2 * (x₁ t - x₂ t) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx_ne)
  exact ⟨e1.trans ((div_eq_iff hden).mpr h1), e2.trans ((div_eq_iff hden).mpr h2)⟩

private lemma hasDerivAt_affine_zero (c d : ℂ) : HasDerivAt (fun s : ℝ ↦ c + (s : ℂ) * d) d 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * d) ((1 : ℂ) * d) 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const d
  rw [one_mul] at hlin
  exact hlin.const_add c

private lemma sum_Icc_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ l ∈ Finset.Icc 1 3, f l = f 1 + f 2 + f 3 := by
  have h1 : Finset.Icc 1 3 = insert 1 (insert 2 {3}) := by decide
  rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma icc3_4i12b_eq (x₁ x₂ a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    let aF : ℕ → ℂ := fun l ↦ if l = 1 then a₁ else if l = 2 then -a₂ else a₃
    let bF : ℕ → ℂ := fun l ↦ if l = 1 then b₁ else if l = 2 then -b₂ else b₃
    let X := 3 * x₁ + x₂; let y₁ := y1Case1 x₁ x₂; let y₂ := y2Case1 x₁ x₂
    (a₀ + ∑ l ∈ Finset.Icc 1 3, (-X) ^ (l - 1) * (aF l * x₁ + bF l * X) =
        a₀ + x₁ * (a₁ + a₂ * X + a₃ * X ^ 2) + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3) ∧
      (a₀ + ∑ l ∈ Finset.Icc 1 3, (-X) ^ (l - 1) * (aF l * x₂ + bF l * X) =
        a₀ + x₂ * (a₁ + a₂ * X + a₃ * X ^ 2) + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3) ∧
      (-4 * a₀ + ∑ l ∈ Finset.Icc 1 3, (aF l + 4 * bF l) * y₁ ^ l =
        -4 * a₀ + (a₁ + 4 * b₁) * y₁ - (a₂ + 4 * b₂) * y₁ ^ 2 + (a₃ + 4 * b₃) * y₁ ^ 3) ∧
      (y₂ * (∑ l ∈ Finset.Icc 1 3, 2 * aF l * y₁ ^ (l - 1)) +
          (-3 * a₀ * y₁ + ∑ l ∈ Finset.Icc 1 3, 3 * bF l * y₁ ^ (l + 1)) =
        y₂ * (2 * a₁ - 2 * a₂ * y₁ + 2 * a₃ * y₁ ^ 2) +
          (-3 * a₀ * y₁ + 3 * b₁ * y₁ ^ 2 - 3 * b₂ * y₁ ^ 3 + 3 * b₃ * y₁ ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [sum_Icc_three]; norm_num; ring)

private lemma icc3_4ii12b_eq (x₁ x₂ a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    let aF : ℕ → ℂ := fun l ↦ if l = 1 then a₁ else if l = 2 then -a₂ / 2 else a₃ / 4
    let bF : ℕ → ℂ := fun l ↦ if l = 1 then b₁ else if l = 2 then -b₂ / 2 else b₃ / 4
    let X := x₁ + x₂; let y₁ := y1Case2 x₁ x₂; let y₂ := y2Case2 x₁ x₂
    (a₀ + ∑ l ∈ Finset.Icc 1 3, (-2 * X) ^ (l - 1) * (aF l * x₁ + bF l * X) =
        a₀ + x₁ * (a₁ + a₂ * X + a₃ * X ^ 2) + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3) ∧
      (a₀ + ∑ l ∈ Finset.Icc 1 3, (-2 * X) ^ (l - 1) * (aF l * x₂ + bF l * X) =
        a₀ + x₂ * (a₁ + a₂ * X + a₃ * X ^ 2) + b₁ * X + b₂ * X ^ 2 + b₃ * X ^ 3) ∧
      (-4 * a₀ + ∑ l ∈ Finset.Icc 1 3, (aF l + 2 * bF l) * y₁ ^ l =
        -4 * a₀ + (a₁ + 2 * b₁) * y₁ + (-a₂ / 2 - b₂) * y₁ ^ 2 + (b₃ / 2 + a₃ / 4) * y₁ ^ 3) ∧
      (y₂ * (∑ l ∈ Finset.Icc 1 3, 2 * aF l * y₁ ^ (l - 1)) +
          (-3 * a₀ * y₁ + ∑ l ∈ Finset.Icc 1 3, (3 / 2 : ℂ) * bF l * y₁ ^ (l + 1)) =
        y₂ * (2 * a₁ - a₂ * y₁ + (a₃ / 2) * y₁ ^ 2) + (-3 * a₀ * y₁ +
          (3 / 2 : ℂ) * b₁ * y₁ ^ 2 - (3 / 4 : ℂ) * b₂ * y₁ ^ 3 + (3 / 8 : ℂ) * b₃ * y₁ ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [sum_Icc_three]; norm_num; ring)

/-! ### Section 2: Solvable Models for Pair `(1, 2)` (Subsections 4.1–4.8) -/

/-- Forward ODE reduction for Model 4.(i)1.2a to Case A.1 (`m₁ = 1, m₂ = 2, L = 1`) with
repaired parameters `α₀ = a, α₁ = b, β₀ = 2 a, β₁ = (16 / 3) b`. -/
theorem model4i12a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (x₁ t * (a + b * (11 * x₁ t ^ 2 + 6 * x₁ t * x₂ t - x₂ t ^ 2))) t)
    (hx₂ : HasDerivAt x₂ (a * x₂ t +
      b * (-6 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t + 12 * x₁ t * x₂ t ^ 2 + x₂ t ^ 3)) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (a * y1Case1 (x₁ t) (x₂ t) + b * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (2 * a * y2Case1 (x₁ t) (x₂ t) + (16 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2) t :=
  case1_y12_of_x hx₁ hx₂ (by rw [y1Case1_def]; ring) (by rw [y2Case1_def]; ring)

/-- Converse ODE reduction for Model 4.(i)1.2a on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (a * y1Case1 (x₁ t) (x₂ t) + b * y1Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (2 * a * y2Case1 (x₁ t) (x₂ t) + (16 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2) t) :
    dx₁ = x₁ t * (a + b * (11 * x₁ t ^ 2 + 6 * x₁ t * x₂ t - x₂ t ^ 2)) ∧
      dx₂ = a * x₂ t + b * (-6 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t + 12 * x₁ t * x₂ t ^ 2 +
        x₂ t ^ 3) :=
  case1_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂
    (by rw [y1Case1_def, y2Case1_def]; ring) (by rw [y1Case1_def, y2Case1_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.2a on distinct zeros `x₁ t ≠ x₂ t` with
repaired Case A.1 parameters `α₀ = a, α₁ = b, β₀ = 2 a, β₁ = (16 / 3) b`. -/
theorem model4i12a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (11 * x₁ t ^ 2 + 6 * x₁ t * x₂ t - x₂ t ^ 2)) ∧
        dx₂ = a * x₂ t + b * (-6 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t + 12 * x₁ t * x₂ t ^ 2 +
          x₂ t ^ 3)) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (a * y1Case1 (x₁ t) (x₂ t) + b * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) + (16 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i12a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4i12a_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

/-- Counterexample showing that printed `α₁ = 3 b, β₁ = 16 b` in Model 4.(i)1.2a fail at `t = 0`. -/
theorem model4i12a_printed_params_counterexample : ∃ (x₁ x₂ : ℝ → ℂ) (a b : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₂ t ≠ 0 ∧ x₁ t ≠ x₂ t ∧
      HasDerivAt x₁ (x₁ t * (a + b * (11 * x₁ t ^ 2 + 6 * x₁ t * x₂ t - x₂ t ^ 2))) t ∧
      HasDerivAt x₂ (a * x₂ t +
        b * (-6 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t + 12 * x₁ t * x₂ t ^ 2 + x₂ t ^ 3)) t ∧
      ¬ HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (a * y1Case1 (x₁ t) (x₂ t) + 3 * b * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      ¬ HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) + 16 * b * y2Case1 (x₁ t) (x₂ t) ^ 2) t := by
  let x₁ : ℝ → ℂ := fun s ↦ 2 + (s : ℂ) * 158
  let x₂ : ℝ → ℂ := fun s ↦ 5 + (s : ℂ) * 857
  have hx₁ : HasDerivAt x₁ (x₁ 0 * (0 + 1 * (11 * x₁ 0 ^ 2 + 6 * x₁ 0 * x₂ 0 - x₂ 0 ^ 2))) 0 := by
    convert hasDerivAt_affine_zero 2 158 using 1; simp [x₁, x₂]; norm_num
  have hx₂ : HasDerivAt x₂ (0 * x₂ 0 +
      1 * (-6 * x₁ 0 ^ 3 + 9 * x₁ 0 ^ 2 * x₂ 0 + 12 * x₁ 0 * x₂ 0 ^ 2 + x₂ 0 ^ 3)) 0 := by
    convert hasDerivAt_affine_zero 5 857 using 1; simp [x₁, x₂]; norm_num
  obtain ⟨hy₁, hy₂⟩ := model4i12a_y_ode_of_x_ode hx₁ hx₂
  refine ⟨x₁, x₂, 0, 1, 0, by simp [x₁], by simp [x₂], by simp [x₁, x₂], hx₁, hx₂, ?_, ?_⟩
  · intro hbad; have heq := hy₁.unique hbad; simp [x₁, x₂, y1Case1_def] at heq; norm_num at heq
  · intro hbad; have heq := hy₂.unique hbad; simp [x₁, x₂, y2Case1_def] at heq; norm_num at heq

/-- Forward ODE reduction for Model 4.(ii)1.2a to Case A.1 (`m₁ = 1, m₂ = 2, L = 1`). -/
theorem model4ii12a_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a * x₁ t + b * (4 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t - x₂ t ^ 3)) t)
    (hx₂ : HasDerivAt x₂ (a * x₂ t + b * (4 * x₂ t ^ 3 + 9 * x₂ t ^ 2 * x₁ t - x₁ t ^ 3)) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (a * y1Case2 (x₁ t) (x₂ t) + (3 / 4 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (2 * a * y2Case2 (x₁ t) (x₂ t) + 4 * b * y2Case2 (x₁ t) (x₂ t) ^ 2) t :=
  case2_y12_of_x hx₁ hx₂ (by rw [y1Case2_def]; ring) (by rw [y2Case2_def]; ring)

/-- Converse ODE reduction for Model 4.(ii)1.2a on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12a_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (a * y1Case2 (x₁ t) (x₂ t) + (3 / 4 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (2 * a * y2Case2 (x₁ t) (x₂ t) + 4 * b * y2Case2 (x₁ t) (x₂ t) ^ 2) t) :
    dx₁ = a * x₁ t + b * (4 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t - x₂ t ^ 3) ∧
      dx₂ = a * x₂ t + b * (4 * x₂ t ^ 3 + 9 * x₂ t ^ 2 * x₁ t - x₁ t ^ 3) :=
  case2_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂
    (by rw [y1Case2_def, y2Case2_def]; ring) (by rw [y1Case2_def, y2Case2_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.2a on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12a_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a * x₁ t + b * (4 * x₁ t ^ 3 + 9 * x₁ t ^ 2 * x₂ t - x₂ t ^ 3) ∧
        dx₂ = a * x₂ t + b * (4 * x₂ t ^ 3 + 9 * x₂ t ^ 2 * x₁ t - x₁ t ^ 3)) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (a * y1Case2 (x₁ t) (x₂ t) + (3 / 4 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (2 * a * y2Case2 (x₁ t) (x₂ t) + 4 * b * y2Case2 (x₁ t) (x₂ t) ^ 2) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii12a_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4ii12a_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

private lemma gen12b_alg (L : ℕ) (a₀ x₁ x₂ X y₁ y₂ s₁ s₂ w₁ w₂ k c : ℂ) (a b : ℕ → ℂ)
    (hy₁ : y₁ = -s₁ * X) (h1l : ∀ l : ℕ, 1 ≤ l → (a l + k * b l) * (-s₁ * X) ^ l =
        -(s₂ * ((-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X)) +
          s₁ * ((-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X)))) (h2l : ∀ l : ℕ, 1 ≤ l →
      y₂ * (2 * a l * (-s₁ * X) ^ (l - 1)) + c * b l * (-s₁ * X) ^ (l + 1) =
        w₁ * ((-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X)) +
          w₂ * ((-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X))) (h0₁ : -(s₂ * a₀ + s₁ * a₀) = -4 * a₀)
    (h0₂ : w₁ * a₀ + w₂ * a₀ = -3 * a₀ * (-s₁ * X)) :
    -(s₂ * (a₀ + ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X)) +
        s₁ * (a₀ + ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X))) =
      -4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + k * b l) * y₁ ^ l ∧
      w₁ * (a₀ + ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X)) +
          w₂ * (a₀ + ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X)) =
        y₂ * (∑ l ∈ Finset.Icc 1 L, 2 * a l * y₁ ^ (l - 1)) +
          (-3 * a₀ * y₁ + ∑ l ∈ Finset.Icc 1 L, c * b l * y₁ ^ (l + 1)) := by
  have hs₁ : ∑ l ∈ Finset.Icc 1 L, (a l + k * b l) * y₁ ^ l =
      -(s₂ * ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X) +
        s₁ * ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hy₁, h1l l (Finset.mem_Icc.mp hl).1]
  have hs₂ : y₂ * (∑ l ∈ Finset.Icc 1 L, 2 * a l * y₁ ^ (l - 1)) +
        (-3 * a₀ * y₁ + ∑ l ∈ Finset.Icc 1 L, c * b l * y₁ ^ (l + 1)) =
      (w₁ * ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X) +
        w₂ * ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X)) +
        (-3 * a₀ * y₁) := by
    have hsum : y₂ * (∑ l ∈ Finset.Icc 1 L, 2 * a l * y₁ ^ (l - 1)) +
          ∑ l ∈ Finset.Icc 1 L, c * b l * y₁ ^ (l + 1) =
        w₁ * ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₁ + b l * X) +
          w₂ * ∑ l ∈ Finset.Icc 1 L, (-s₁ * X) ^ (l - 1) * (a l * x₂ + b l * X) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l hl ↦ by rw [hy₁, h2l l (Finset.mem_Icc.mp hl).1]
    rw [add_comm (-3 * a₀ * y₁), ← add_assoc, hsum]
  exact ⟨by rw [hs₁]; linear_combination h0₁, by rw [hs₂, hy₁]; linear_combination h0₂⟩

private lemma model4i12b_gen_alg (L : ℕ) (a₀ : ℂ) (a b : ℕ → ℂ) (x₁ x₂ : ℂ) :
    -(3 * (a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-(3 * x₁ + x₂)) ^ (l - 1) * (a l * x₁ + b l * (3 * x₁ + x₂))) +
        (a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-(3 * x₁ + x₂)) ^ (l - 1) * (a l * x₂ + b l * (3 * x₁ + x₂)))) =
        -4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 4 * b l) * y1Case1 x₁ x₂ ^ l ∧
      3 * ((2 * x₁ + x₂) * (a₀ + ∑ l ∈ Finset.Icc 1 L,
            (-(3 * x₁ + x₂)) ^ (l - 1) * (a l * x₁ + b l * (3 * x₁ + x₂))) +
          x₁ * (a₀ + ∑ l ∈ Finset.Icc 1 L,
            (-(3 * x₁ + x₂)) ^ (l - 1) * (a l * x₂ + b l * (3 * x₁ + x₂)))) =
        y2Case1 x₁ x₂ * (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case1 x₁ x₂ ^ (l - 1)) +
          (-3 * a₀ * y1Case1 x₁ x₂ + ∑ l ∈ Finset.Icc 1 L, 3 * b l * y1Case1 x₁ x₂ ^ (l + 1)) := by
  set X := 3 * x₁ + x₂
  have hg := gen12b_alg L a₀ x₁ x₂ X (y1Case1 x₁ x₂) (y2Case1 x₁ x₂)
    1 3 (3 * (2 * x₁ + x₂)) (3 * x₁) 4 3 a b (by rw [y1Case1_def]; ring) (fun l hl ↦ by
      have hp : (-1 * X) ^ (l - 1) * (-1 * X) = (-1 * X) ^ l := by
        rw [← pow_succ, Nat.sub_add_cancel hl]
      rw [← hp]; ring) (fun l hl ↦ by
      have hp : (-1 * X) ^ (l - 1) * (-1 * X) ^ 2 = (-1 * X) ^ (l + 1) := by
        rw [← pow_add, show l - 1 + 2 = l + 1 by omega]
      rw [y2Case1_def, ← hp]; ring) (by ring) (by ring)
  simp only [neg_mul, one_mul] at hg
  exact ⟨by linear_combination hg.1, by linear_combination hg.2⟩

private lemma model4ii12b_gen_alg (L : ℕ) (a₀ : ℂ) (a b : ℕ → ℂ) (x₁ x₂ : ℂ) :
    -2 * ((a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-2 * (x₁ + x₂)) ^ (l - 1) * (a l * x₁ + b l * (x₁ + x₂))) + (a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-2 * (x₁ + x₂)) ^ (l - 1) * (a l * x₂ + b l * (x₁ + x₂)))) =
        -4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 2 * b l) * y1Case2 x₁ x₂ ^ l ∧
      2 * ((x₁ + 2 * x₂) * (a₀ + ∑ l ∈ Finset.Icc 1 L,
            (-2 * (x₁ + x₂)) ^ (l - 1) * (a l * x₁ + b l * (x₁ + x₂))) +
          (2 * x₁ + x₂) * (a₀ + ∑ l ∈ Finset.Icc 1 L,
            (-2 * (x₁ + x₂)) ^ (l - 1) * (a l * x₂ + b l * (x₁ + x₂)))) =
        y2Case2 x₁ x₂ * (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case2 x₁ x₂ ^ (l - 1)) +
          (-3 * a₀ * y1Case2 x₁ x₂ +
            ∑ l ∈ Finset.Icc 1 L, (3 / 2 : ℂ) * b l * y1Case2 x₁ x₂ ^ (l + 1)) := by
  set X := x₁ + x₂
  have hg := gen12b_alg L a₀ x₁ x₂ X (y1Case2 x₁ x₂) (y2Case2 x₁ x₂)
    2 2 (2 * (x₁ + 2 * x₂)) (2 * (2 * x₁ + x₂)) 2 (3 / 2 : ℂ) a b (y1Case2_def x₁ x₂) (fun l hl ↦ by
      have hp : (-2 * X) ^ (l - 1) * (-2 * X) = (-2 * X) ^ l := by
        rw [← pow_succ, Nat.sub_add_cancel hl]
      rw [← hp]; ring) (fun l hl ↦ by
      have hp : (-2 * X) ^ (l - 1) * (-2 * X) ^ 2 = (-2 * X) ^ (l + 1) := by
        rw [← pow_add, show l - 1 + 2 = l + 1 by omega]
      rw [y2Case2_def, ← hp]; ring) (by ring) (by ring)
  exact ⟨by linear_combination hg.1, by linear_combination hg.2⟩

/-- Arbitrary-`L` forward ODE reduction for Model 4.(i)1.2b (`X = 3 x₁ + x₂`) to Case A.2. -/
theorem model4i12b_gen_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {L : ℕ} {a₀ : ℂ} {a b : ℕ → ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a₀ + ∑ l ∈ Finset.Icc 1 L,
      (-(3 * x₁ t + x₂ t)) ^ (l - 1) * (a l * x₁ t + b l * (3 * x₁ t + x₂ t))) t)
    (hx₂ : HasDerivAt x₂ (a₀ + ∑ l ∈ Finset.Icc 1 L,
      (-(3 * x₁ t + x₂ t)) ^ (l - 1) * (a l * x₂ t + b l * (3 * x₁ t + x₂ t))) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 4 * b l) * y1Case1 (x₁ t) (x₂ t) ^ l) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) (y2Case1 (x₁ t) (x₂ t) *
            (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case1 (x₁ t) (x₂ t) ^ (l - 1)) +
          (-3 * a₀ * y1Case1 (x₁ t) (x₂ t) +
            ∑ l ∈ Finset.Icc 1 L, 3 * b l * y1Case1 (x₁ t) (x₂ t) ^ (l + 1))) t :=
  case1_y12_of_x hx₁ hx₂ (model4i12b_gen_alg L a₀ a b (x₁ t) (x₂ t)).1
    (model4i12b_gen_alg L a₀ a b (x₁ t) (x₂ t)).2

/-- Arbitrary-`L` converse ODE reduction for Model 4.(i)1.2b on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12b_gen_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {L : ℕ} {a₀ : ℂ}
    {a b : ℕ → ℂ} {t : ℝ} (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (-4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 4 * b l) * y1Case1 (x₁ t) (x₂ t) ^ l) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) (y2Case1 (x₁ t) (x₂ t) *
          (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case1 (x₁ t) (x₂ t) ^ (l - 1)) +
        (-3 * a₀ * y1Case1 (x₁ t) (x₂ t) +
          ∑ l ∈ Finset.Icc 1 L, 3 * b l * y1Case1 (x₁ t) (x₂ t) ^ (l + 1))) t) :
    dx₁ = a₀ + ∑ l ∈ Finset.Icc 1 L,
        (-(3 * x₁ t + x₂ t)) ^ (l - 1) * (a l * x₁ t + b l * (3 * x₁ t + x₂ t)) ∧
      dx₂ = a₀ + ∑ l ∈ Finset.Icc 1 L,
        (-(3 * x₁ t + x₂ t)) ^ (l - 1) * (a l * x₂ t + b l * (3 * x₁ t + x₂ t)) :=
  let h := model4i12b_gen_alg L a₀ a b (x₁ t) (x₂ t)
  case1_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂ (by rw [← h.1, ← h.2]; ring) (by rw [← h.1, ← h.2]; ring)

/-- Arbitrary-`L` bidirectional ODE equivalence for Model 4.(i)1.2b on `x₁ t ≠ x₂ t`. -/
theorem model4i12b_gen_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {L : ℕ} {a₀ : ℂ}
    {a b : ℕ → ℂ} {t : ℝ} (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) : (dx₁ = a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-(3 * x₁ t + x₂ t)) ^ (l - 1) * (a l * x₁ t + b l * (3 * x₁ t + x₂ t)) ∧
        dx₂ = a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-(3 * x₁ t + x₂ t)) ^ (l - 1) * (a l * x₂ t + b l * (3 * x₁ t + x₂ t))) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 4 * b l) * y1Case1 (x₁ t) (x₂ t) ^ l) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) (y2Case1 (x₁ t) (x₂ t) *
              (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case1 (x₁ t) (x₂ t) ^ (l - 1)) +
            (-3 * a₀ * y1Case1 (x₁ t) (x₂ t) +
              ∑ l ∈ Finset.Icc 1 L, 3 * b l * y1Case1 (x₁ t) (x₂ t) ^ (l + 1))) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i12b_gen_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4i12b_gen_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

/-- Forward ODE reduction for the `L = 3` Model 4.(i)1.2b (`X = 3 x₁ + x₂`). -/
theorem model4i12b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a₀ + x₁ t * (a₁ + a₂ * (3 * x₁ t + x₂ t) + a₃ * (3 * x₁ t + x₂ t) ^ 2) +
      b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3) t)
    (hx₂ : HasDerivAt x₂ (a₀ + x₂ t * (a₁ + a₂ * (3 * x₁ t + x₂ t) + a₃ * (3 * x₁ t + x₂ t) ^ 2) +
      b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-4 * a₀ + (a₁ + 4 * b₁) * y1Case1 (x₁ t) (x₂ t) -
          (a₂ + 4 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
          (a₃ + 4 * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (y2Case1 (x₁ t) (x₂ t) * (2 * a₁ - 2 * a₂ * y1Case1 (x₁ t) (x₂ t) +
            2 * a₃ * y1Case1 (x₁ t) (x₂ t) ^ 2) +
          (-3 * a₀ * y1Case1 (x₁ t) (x₂ t) + 3 * b₁ * y1Case1 (x₁ t) (x₂ t) ^ 2 -
            3 * b₂ * y1Case1 (x₁ t) (x₂ t) ^ 3 + 3 * b₃ * y1Case1 (x₁ t) (x₂ t) ^ 4)) t := by
  have h := icc3_4i12b_eq (x₁ t) (x₂ t) a₀ a₁ a₂ a₃ b₁ b₂ b₃
  obtain ⟨hy₁, hy₂⟩ := model4i12b_gen_y_ode_of_x_ode (L := 3)
    (hx₁.congr_deriv h.1.symm) (hx₂.congr_deriv h.2.1.symm)
  exact ⟨hy₁.congr_deriv h.2.2.1, hy₂.congr_deriv h.2.2.2⟩

/-- Converse ODE reduction for the `L = 3` Model 4.(i)1.2b on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (-4 * a₀ + (a₁ + 4 * b₁) * y1Case1 (x₁ t) (x₂ t) -
        (a₂ + 4 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
        (a₃ + 4 * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (y2Case1 (x₁ t) (x₂ t) * (2 * a₁ - 2 * a₂ * y1Case1 (x₁ t) (x₂ t) +
          2 * a₃ * y1Case1 (x₁ t) (x₂ t) ^ 2) +
        (-3 * a₀ * y1Case1 (x₁ t) (x₂ t) + 3 * b₁ * y1Case1 (x₁ t) (x₂ t) ^ 2 -
          3 * b₂ * y1Case1 (x₁ t) (x₂ t) ^ 3 + 3 * b₃ * y1Case1 (x₁ t) (x₂ t) ^ 4)) t) :
    dx₁ = a₀ + x₁ t * (a₁ + a₂ * (3 * x₁ t + x₂ t) + a₃ * (3 * x₁ t + x₂ t) ^ 2) +
        b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3 ∧
      dx₂ = a₀ + x₂ t * (a₁ + a₂ * (3 * x₁ t + x₂ t) + a₃ * (3 * x₁ t + x₂ t) ^ 2) +
        b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3 := by
  have h := icc3_4i12b_eq (x₁ t) (x₂ t) a₀ a₁ a₂ a₃ b₁ b₂ b₃
  obtain ⟨e1, e2⟩ := model4i12b_gen_x_ode_of_y_ode (L := 3)
    hx_ne hx₁ hx₂ (hy₁.congr_deriv h.2.2.1.symm) (hy₂.congr_deriv h.2.2.2.symm)
  exact ⟨e1.trans h.1, e2.trans h.2.1⟩

/-- Bidirectional ODE equivalence for the `L = 3` Model 4.(i)1.2b on `x₁ t ≠ x₂ t`. -/
theorem model4i12b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a₀ + x₁ t * (a₁ + a₂ * (3 * x₁ t + x₂ t) + a₃ * (3 * x₁ t + x₂ t) ^ 2) +
          b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3 ∧
        dx₂ = a₀ + x₂ t * (a₁ + a₂ * (3 * x₁ t + x₂ t) + a₃ * (3 * x₁ t + x₂ t) ^ 2) +
          b₁ * (3 * x₁ t + x₂ t) + b₂ * (3 * x₁ t + x₂ t) ^ 2 + b₃ * (3 * x₁ t + x₂ t) ^ 3) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) (-4 * a₀ + (a₁ + 4 * b₁) * y1Case1 (x₁ t) (x₂ t) -
            (a₂ + 4 * b₂) * y1Case1 (x₁ t) (x₂ t) ^ 2 +
            (a₃ + 4 * b₃) * y1Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (y2Case1 (x₁ t) (x₂ t) * (2 * a₁ - 2 * a₂ * y1Case1 (x₁ t) (x₂ t) +
              2 * a₃ * y1Case1 (x₁ t) (x₂ t) ^ 2) +
            (-3 * a₀ * y1Case1 (x₁ t) (x₂ t) + 3 * b₁ * y1Case1 (x₁ t) (x₂ t) ^ 2 -
              3 * b₂ * y1Case1 (x₁ t) (x₂ t) ^ 3 + 3 * b₃ * y1Case1 (x₁ t) (x₂ t) ^ 4)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i12b_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4i12b_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

/-- Arbitrary-`L` forward ODE reduction for Model 4.(ii)1.2b (`X = x₁ + x₂`) to Case A.2. -/
theorem model4ii12b_gen_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {L : ℕ} {a₀ : ℂ} {a b : ℕ → ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a₀ + ∑ l ∈ Finset.Icc 1 L,
      (-2 * (x₁ t + x₂ t)) ^ (l - 1) * (a l * x₁ t + b l * (x₁ t + x₂ t))) t)
    (hx₂ : HasDerivAt x₂ (a₀ + ∑ l ∈ Finset.Icc 1 L,
      (-2 * (x₁ t + x₂ t)) ^ (l - 1) * (a l * x₂ t + b l * (x₁ t + x₂ t))) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (-4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 2 * b l) * y1Case2 (x₁ t) (x₂ t) ^ l) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) (y2Case2 (x₁ t) (x₂ t) *
            (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case2 (x₁ t) (x₂ t) ^ (l - 1)) +
          (-3 * a₀ * y1Case2 (x₁ t) (x₂ t) +
            ∑ l ∈ Finset.Icc 1 L, (3 / 2 : ℂ) * b l * y1Case2 (x₁ t) (x₂ t) ^ (l + 1))) t :=
  case2_y12_of_x hx₁ hx₂ (model4ii12b_gen_alg L a₀ a b (x₁ t) (x₂ t)).1
    (model4ii12b_gen_alg L a₀ a b (x₁ t) (x₂ t)).2

/-- Arbitrary-`L` converse ODE reduction for Model 4.(ii)1.2b on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12b_gen_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {L : ℕ} {a₀ : ℂ}
    {a b : ℕ → ℂ} {t : ℝ} (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (-4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 2 * b l) * y1Case2 (x₁ t) (x₂ t) ^ l) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) (y2Case2 (x₁ t) (x₂ t) *
          (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case2 (x₁ t) (x₂ t) ^ (l - 1)) +
        (-3 * a₀ * y1Case2 (x₁ t) (x₂ t) +
          ∑ l ∈ Finset.Icc 1 L, (3 / 2 : ℂ) * b l * y1Case2 (x₁ t) (x₂ t) ^ (l + 1))) t) :
    dx₁ = a₀ + ∑ l ∈ Finset.Icc 1 L,
        (-2 * (x₁ t + x₂ t)) ^ (l - 1) * (a l * x₁ t + b l * (x₁ t + x₂ t)) ∧
      dx₂ = a₀ + ∑ l ∈ Finset.Icc 1 L,
        (-2 * (x₁ t + x₂ t)) ^ (l - 1) * (a l * x₂ t + b l * (x₁ t + x₂ t)) :=
  let h := model4ii12b_gen_alg L a₀ a b (x₁ t) (x₂ t)
  case2_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂ (by rw [← h.1, ← h.2]; ring) (by rw [← h.1, ← h.2]; ring)

/-- Arbitrary-`L` bidirectional ODE equivalence for Model 4.(ii)1.2b on `x₁ t ≠ x₂ t`. -/
theorem model4ii12b_gen_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {L : ℕ} {a₀ : ℂ}
    {a b : ℕ → ℂ} {t : ℝ} (hx_ne : x₁ t ≠ x₂ t)
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) : (dx₁ = a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-2 * (x₁ t + x₂ t)) ^ (l - 1) * (a l * x₁ t + b l * (x₁ t + x₂ t)) ∧
        dx₂ = a₀ + ∑ l ∈ Finset.Icc 1 L,
          (-2 * (x₁ t + x₂ t)) ^ (l - 1) * (a l * x₂ t + b l * (x₁ t + x₂ t))) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (-4 * a₀ + ∑ l ∈ Finset.Icc 1 L, (a l + 2 * b l) * y1Case2 (x₁ t) (x₂ t) ^ l) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s)) (y2Case2 (x₁ t) (x₂ t) *
              (∑ l ∈ Finset.Icc 1 L, 2 * a l * y1Case2 (x₁ t) (x₂ t) ^ (l - 1)) +
            (-3 * a₀ * y1Case2 (x₁ t) (x₂ t) +
              ∑ l ∈ Finset.Icc 1 L, (3 / 2 : ℂ) * b l * y1Case2 (x₁ t) (x₂ t) ^ (l + 1))) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii12b_gen_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4ii12b_gen_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

/-- Forward ODE reduction for the `L = 3` Model 4.(ii)1.2b (`X = x₁ + x₂`). -/
theorem model4ii12b_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a₀ + x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
      b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 + b₃ * (x₁ t + x₂ t) ^ 3) t)
    (hx₂ : HasDerivAt x₂ (a₀ + x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
      b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 + b₃ * (x₁ t + x₂ t) ^ 3) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-4 * a₀ + (a₁ + 2 * b₁) * y1Case2 (x₁ t) (x₂ t) +
          (-a₂ / 2 - b₂) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
          (b₃ / 2 + a₃ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (y2Case2 (x₁ t) (x₂ t) * (2 * a₁ - a₂ * y1Case2 (x₁ t) (x₂ t) +
            (a₃ / 2) * y1Case2 (x₁ t) (x₂ t) ^ 2) +
          (-3 * a₀ * y1Case2 (x₁ t) (x₂ t) + (3 / 2 : ℂ) * b₁ * y1Case2 (x₁ t) (x₂ t) ^ 2 -
            (3 / 4 : ℂ) * b₂ * y1Case2 (x₁ t) (x₂ t) ^ 3 +
            (3 / 8 : ℂ) * b₃ * y1Case2 (x₁ t) (x₂ t) ^ 4)) t := by
  have h := icc3_4ii12b_eq (x₁ t) (x₂ t) a₀ a₁ a₂ a₃ b₁ b₂ b₃
  obtain ⟨hy₁, hy₂⟩ := model4ii12b_gen_y_ode_of_x_ode (L := 3)
    (hx₁.congr_deriv h.1.symm) (hx₂.congr_deriv h.2.1.symm)
  exact ⟨hy₁.congr_deriv h.2.2.1, hy₂.congr_deriv h.2.2.2⟩

/-- Converse ODE reduction for the `L = 3` Model 4.(ii)1.2b on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12b_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (-4 * a₀ + (a₁ + 2 * b₁) * y1Case2 (x₁ t) (x₂ t) +
        (-a₂ / 2 - b₂) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
        (b₃ / 2 + a₃ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (y2Case2 (x₁ t) (x₂ t) * (2 * a₁ - a₂ * y1Case2 (x₁ t) (x₂ t) +
          (a₃ / 2) * y1Case2 (x₁ t) (x₂ t) ^ 2) +
        (-3 * a₀ * y1Case2 (x₁ t) (x₂ t) + (3 / 2 : ℂ) * b₁ * y1Case2 (x₁ t) (x₂ t) ^ 2 -
          (3 / 4 : ℂ) * b₂ * y1Case2 (x₁ t) (x₂ t) ^ 3 +
          (3 / 8 : ℂ) * b₃ * y1Case2 (x₁ t) (x₂ t) ^ 4)) t) :
    dx₁ = a₀ + x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
        b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 + b₃ * (x₁ t + x₂ t) ^ 3 ∧
      dx₂ = a₀ + x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
        b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 + b₃ * (x₁ t + x₂ t) ^ 3 := by
  have h := icc3_4ii12b_eq (x₁ t) (x₂ t) a₀ a₁ a₂ a₃ b₁ b₂ b₃
  obtain ⟨e1, e2⟩ := model4ii12b_gen_x_ode_of_y_ode (L := 3)
    hx_ne hx₁ hx₂ (hy₁.congr_deriv h.2.2.1.symm) (hy₂.congr_deriv h.2.2.2.symm)
  exact ⟨e1.trans h.1, e2.trans h.2.1⟩

/-- Bidirectional ODE equivalence for the `L = 3` Model 4.(ii)1.2b on `x₁ t ≠ x₂ t`. -/
theorem model4ii12b_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a₀ + x₁ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
          b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 + b₃ * (x₁ t + x₂ t) ^ 3 ∧
        dx₂ = a₀ + x₂ t * (a₁ + a₂ * (x₁ t + x₂ t) + a₃ * (x₁ t + x₂ t) ^ 2) +
          b₁ * (x₁ t + x₂ t) + b₂ * (x₁ t + x₂ t) ^ 2 + b₃ * (x₁ t + x₂ t) ^ 3) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-4 * a₀ + (a₁ + 2 * b₁) * y1Case2 (x₁ t) (x₂ t) +
            (-a₂ / 2 - b₂) * y1Case2 (x₁ t) (x₂ t) ^ 2 +
            (b₃ / 2 + a₃ / 4) * y1Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (y2Case2 (x₁ t) (x₂ t) * (2 * a₁ - a₂ * y1Case2 (x₁ t) (x₂ t) +
              (a₃ / 2) * y1Case2 (x₁ t) (x₂ t) ^ 2) +
            (-3 * a₀ * y1Case2 (x₁ t) (x₂ t) + (3 / 2 : ℂ) * b₁ * y1Case2 (x₁ t) (x₂ t) ^ 2 -
              (3 / 4 : ℂ) * b₂ * y1Case2 (x₁ t) (x₂ t) ^ 3 +
              (3 / 8 : ℂ) * b₃ * y1Case2 (x₁ t) (x₂ t) ^ 4)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii12b_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4ii12b_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

/-- Forward ODE reduction for Model 4.(i)1.2c (`X = x₁ (x₁ + x₂)`) to Case A.2
(`m₁ = 2, m₂ = 1, L = 3`). -/
theorem model4i12c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ} (hx₁ : HasDerivAt x₁
      (x₁ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2)) t)
    (hx₂ : HasDerivAt x₂
      (x₂ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2)) t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (2 * a * y2Case1 (x₁ t) (x₂ t) + (2 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2 +
          (2 / 9 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (y1Case1 (x₁ t) (x₂ t) * (a + (b / 3) * y2Case1 (x₁ t) (x₂ t) +
          (c / 9) * y2Case1 (x₁ t) (x₂ t) ^ 2)) t :=
  (case1_y12_of_x hx₁ hx₂ (by rw [y1Case1_def, y2Case1_def]; ring) (by rw [y2Case1_def]; ring)).symm

/-- Converse ODE reduction for Model 4.(i)1.2c on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (2 * a * y2Case1 (x₁ t) (x₂ t) + (2 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2 +
        (2 / 9 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 3) t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (y1Case1 (x₁ t) (x₂ t) * (a + (b / 3) * y2Case1 (x₁ t) (x₂ t) +
        (c / 9) * y2Case1 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2) :=
  case1_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂
    (by rw [y1Case1_def, y2Case1_def]; ring) (by rw [y1Case1_def, y2Case1_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.2c on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t * (x₁ t + x₂ t)) + c * (x₁ t * (x₁ t + x₂ t)) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (2 * a * y2Case1 (x₁ t) (x₂ t) + (2 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t) ^ 2 +
            (2 / 9 : ℂ) * c * y2Case1 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (y1Case1 (x₁ t) (x₂ t) * (a + (b / 3) * y2Case1 (x₁ t) (x₂ t) +
            (c / 9) * y2Case1 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i12c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₂, hy₁⟩ ↦ model4i12c_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₂ hy₁⟩

/-- Forward ODE reduction for Model 4.(ii)1.2c (`X = x₁^2 + 4 x₁ x₂ + x₂^2`) to Case A.2
(`m₁ = 2, m₂ = 1, L = 3`). -/
theorem model4ii12c_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b c : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (x₁ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
      c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (x₂ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
      c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2)) t) :
    HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 2 +
          2 * c * y2Case2 (x₁ t) (x₂ t) ^ 3) t ∧
      HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
        (y1Case2 (x₁ t) (x₂ t) * (a + b * y2Case2 (x₁ t) (x₂ t) +
          c * y2Case2 (x₁ t) (x₂ t) ^ 2)) t :=
  (case2_y12_of_x hx₁ hx₂ (by rw [y1Case2_def, y2Case2_def]; ring) (by rw [y2Case2_def]; ring)).symm

/-- Converse ODE reduction for Model 4.(ii)1.2c on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12c_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 2 +
        2 * c * y2Case2 (x₁ t) (x₂ t) ^ 3) t) (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
      (y1Case2 (x₁ t) (x₂ t) * (a + b * y2Case2 (x₁ t) (x₂ t) + c * y2Case2 (x₁ t) (x₂ t) ^ 2)) t) :
    dx₁ = x₁ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
        c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2) ∧
      dx₂ = x₂ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
        c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2) :=
  case2_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂
    (by rw [y1Case2_def, y2Case2_def]; ring) (by rw [y1Case2_def, y2Case2_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.2c on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12c_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b c : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = x₁ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
          c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2) ∧
        dx₂ = x₂ t * (a + b * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) +
          c * (x₁ t ^ 2 + 4 * x₁ t * x₂ t + x₂ t ^ 2) ^ 2)) ↔
      (HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (2 * a * y2Case2 (x₁ t) (x₂ t) + 2 * b * y2Case2 (x₁ t) (x₂ t) ^ 2 +
            2 * c * y2Case2 (x₁ t) (x₂ t) ^ 3) t ∧
        HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s))
          (y1Case2 (x₁ t) (x₂ t) * (a + b * y2Case2 (x₁ t) (x₂ t) +
            c * y2Case2 (x₁ t) (x₂ t) ^ 2)) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii12c_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₂, hy₁⟩ ↦ model4ii12c_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₂ hy₁⟩

/-- Forward ODE reduction for Model 4.(i)1.2d to Case A.3.1 (`m₁ = 1, m₂ = 2`) with
`α₀ = -4 a, α₁ = -(32 / 3) b, β₀ = -3 a, β₁ = -3 b`. -/
theorem model4i12d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2)) t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
        (-4 * a - (32 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
        (-3 * a * y1Case1 (x₁ t) (x₂ t) - 3 * b * y1Case1 (x₁ t) (x₂ t) ^ 3) t :=
  case1_y12_of_x hx₁ hx₂ (by rw [y2Case1_def]; ring) (by rw [y1Case1_def]; ring)

/-- Converse ODE reduction for Model 4.(i)1.2d on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
      (-4 * a - (32 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t)) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (-3 * a * y1Case1 (x₁ t) (x₂ t) - 3 * b * y1Case1 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) ∧
      dx₂ = a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2) :=
  case1_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂
    (by rw [y1Case1_def, y2Case1_def]; ring) (by rw [y1Case1_def, y2Case1_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(i)1.2d on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4i12d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a + b * (5 * x₁ t ^ 2 + 10 * x₁ t * x₂ t + x₂ t ^ 2) ∧
        dx₂ = a + b * (17 * x₁ t ^ 2 + 2 * x₁ t * x₂ t - 3 * x₂ t ^ 2)) ↔
      (HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s))
          (-4 * a - (32 / 3 : ℂ) * b * y2Case1 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
          (-3 * a * y1Case1 (x₁ t) (x₂ t) - 3 * b * y1Case1 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4i12d_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4i12d_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

/-- Forward ODE reduction for Model 4.(ii)1.2d to Case A.3.1 (`m₁ = 1, m₂ = 2`) with
`α₀ = -4 a, α₁ = 8 b, β₀ = -3 a, β₁ = (9 / 4) b`. -/
theorem model4ii12d_y_ode_of_x_ode {x₁ x₂ : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (a + b * (x₁ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₂ t ^ 2)) t)
    (hx₂ : HasDerivAt x₂ (a + b * (x₂ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₁ t ^ 2)) t) :
    HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-4 * a + 8 * b * y2Case2 (x₁ t) (x₂ t)) t ∧
      HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
        (-3 * a * y1Case2 (x₁ t) (x₂ t) + (9 / 4 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 3) t :=
  case2_y12_of_x hx₁ hx₂ (by rw [y2Case2_def]; ring) (by rw [y1Case2_def]; ring)

/-- Converse ODE reduction for Model 4.(ii)1.2d on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12d_x_ode_of_y_ode {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-4 * a + 8 * b * y2Case2 (x₁ t) (x₂ t)) t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
      (-3 * a * y1Case2 (x₁ t) (x₂ t) + (9 / 4 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 3) t) :
    dx₁ = a + b * (x₁ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₂ t ^ 2) ∧
      dx₂ = a + b * (x₂ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₁ t ^ 2) :=
  case2_x_of_y12 hx_ne hx₁ hx₂ hy₁ hy₂
    (by rw [y1Case2_def, y2Case2_def]; ring) (by rw [y1Case2_def, y2Case2_def]; ring)

/-- Bidirectional ODE equivalence for Model 4.(ii)1.2d on distinct zeros `x₁ t ≠ x₂ t`. -/
theorem model4ii12d_ode_iff {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ a b : ℂ} {t : ℝ}
    (hx_ne : x₁ t ≠ x₂ t) (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    (dx₁ = a + b * (x₁ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₂ t ^ 2) ∧
        dx₂ = a + b * (x₂ t ^ 2 - 8 * x₁ t * x₂ t - 5 * x₁ t ^ 2)) ↔
      (HasDerivAt (fun s ↦ y1Case2 (x₁ s) (x₂ s)) (-4 * a + 8 * b * y2Case2 (x₁ t) (x₂ t)) t ∧
        HasDerivAt (fun s ↦ y2Case2 (x₁ s) (x₂ s))
          (-3 * a * y1Case2 (x₁ t) (x₂ t) + (9 / 4 : ℂ) * b * y1Case2 (x₁ t) (x₂ t) ^ 3) t) :=
  ⟨fun ⟨h1, h2⟩ ↦ model4ii12d_y_ode_of_x_ode (h1 ▸ hx₁) (h2 ▸ hx₂),
    fun ⟨hy₁, hy₂⟩ ↦ model4ii12d_x_ode_of_y_ode hx_ne hx₁ hx₂ hy₁ hy₂⟩

end Papers.arxiv_1904_00496

end

