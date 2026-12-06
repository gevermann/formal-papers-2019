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
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quartic Polynomials with One Triple and One Simple Zero (`arXiv:1904.00496v1`)

Case (i) ($N = 2, M = 4, \mu_1 = 3, \mu_2 = 1$) of Subsection 3.1 and Appendix B of
`arXiv:1904.00496v1`: descending coefficients `y1Case1`–`y4Case1` linked to `monicPolyWithZeros`
and `polyCoeff`, linear derivative constraints, all 12 Appendix B elimination identities (with
counterexample for the `(2, 3)` denominator), all 6 derivative-inversion pairs, and all 6
algebraic recovery equations with polynomial degrees, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.y1Case1`–`Papers.arxiv_1904_00496.y4Case1`,
  `Papers.arxiv_1904_00496.poly_case1_eq`,
  `Papers.arxiv_1904_00496.monicPolyWithZeros_three_one_eq`,
  `Papers.arxiv_1904_00496.polyCoeff_three_one_eq`.
- `Papers.arxiv_1904_00496.hasDerivAt_y1Case1`–`Papers.arxiv_1904_00496.hasDerivAt_y4Case1`,
  `Papers.arxiv_1904_00496.case1_ydot_constraint_zero`,
  `Papers.arxiv_1904_00496.case1_ydot_constraint_one`.
- `Papers.arxiv_1904_00496.case1_dy1_of_dy2_dy3` (repaired denominator `3 x₁^2`),
  `Papers.arxiv_1904_00496.case1_dy1_of_dy2_dy3_printed_counterexample`, and
  `Papers.arxiv_1904_00496.case1_dy1_of_dy2_dy4` through
  `Papers.arxiv_1904_00496.case1_dy4_of_dy2_dy3`.
- `Papers.arxiv_1904_00496.case1_dx1_dx2_from_all`,
  `Papers.arxiv_1904_00496.case1_dx1_dx2_of_dy1_dy2` through
  `Papers.arxiv_1904_00496.case1_dx1_dx2_of_dy3_dy4`.
- `Papers.arxiv_1904_00496.case1_recovery_y1_y2` through
  `Papers.arxiv_1904_00496.case1_recovery_y3_y4`,
  `Papers.arxiv_1904_00496.case1_recovery_polys_natDegree`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`):
- Subsection 3.1 (Eq. (12) (`M4N2mu31ym`, `main.tex:480`), Remark 3.1-1 (`main.tex:487`),
  Eqs. (13a)–(13b) (`22ymdota`, `22ymdotb`, `main.tex:495–501`), Eq. (14) (`M4N2mu31x12dot`,
  `main.tex:507`), Eqs. (15a)–(15b) (`M4N2mu13mtilde`, `main.tex:516–529`), Eqs. (16a)–(16f)
  (`M4N2x12dota`, `main.tex:532–566`); lines 474–566).
- Appendix B Case (i) (all 12 elimination identities, Eqs. (101a)–(101d), `main.tex:2507–2531`).

## Formalization Notes

- Appendix B, Case (i), line 2508 (`arXiv:1904.00496v1`): the printed denominator `3 (x₁)^3` in the
  expression for `dy₁` from `(dy₂, dy₃)` is repaired to `3 (x₁)^2` (`case1_dy1_of_dy2_dy3`,
  `case1_dy1_of_dy2_dy3_printed_counterexample`).
-/

public section

namespace Papers.arxiv_1904_00496

private lemma quartic_natDegree_eq {a b c d e : ℂ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3 +
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X +
      Polynomial.C e).natDegree = 4 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp [Polynomial.coeff_X_pow, ha]

private lemma cubic_natDegree_eq {a b c d : ℂ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp [Polynomial.coeff_X_pow, ha]

private lemma quadratic_natDegree_eq {a b c : ℂ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp [Polynomial.coeff_X_pow, ha]

/-- First coefficient `y₁ = -(3 x₁ + x₂)` of `(z - x₁)^3 (z - x₂)`. -/
def y1Case1 (x₁ x₂ : ℂ) : ℂ := -(3 * x₁ + x₂)

/-- Second coefficient `y₂ = 3 x₁ (x₁ + x₂)` of `(z - x₁)^3 (z - x₂)`. -/
def y2Case1 (x₁ x₂ : ℂ) : ℂ := 3 * x₁ * (x₁ + x₂)

/-- Third coefficient `y₃ = -x₁^2 (x₁ + 3 x₂)` of `(z - x₁)^3 (z - x₂)`. -/
def y3Case1 (x₁ x₂ : ℂ) : ℂ := -x₁ ^ 2 * (x₁ + 3 * x₂)

/-- Fourth coefficient `y₄ = x₁^3 x₂` of `(z - x₁)^3 (z - x₂)`. -/
def y4Case1 (x₁ x₂ : ℂ) : ℂ := x₁ ^ 3 * x₂

lemma y1Case1_def (x₁ x₂ : ℂ) : y1Case1 x₁ x₂ = -(3 * x₁ + x₂) := by rfl
lemma y2Case1_def (x₁ x₂ : ℂ) : y2Case1 x₁ x₂ = 3 * x₁ * (x₁ + x₂) := by rfl
lemma y3Case1_def (x₁ x₂ : ℂ) : y3Case1 x₁ x₂ = -x₁ ^ 2 * (x₁ + 3 * x₂) := by rfl
lemma y4Case1_def (x₁ x₂ : ℂ) : y4Case1 x₁ x₂ = x₁ ^ 3 * x₂ := by rfl

/-- Monic quartic expansion `(X - C x₁)^3 (X - C x₂)` in terms of `y1Case1`–`y4Case1`. -/
theorem poly_case1_eq (x₁ x₂ : ℂ) :
    (Polynomial.X - Polynomial.C x₁) ^ 3 * (Polynomial.X - Polynomial.C x₂) =
      Polynomial.X ^ 4 + Polynomial.C (y1Case1 x₁ x₂) * Polynomial.X ^ 3 +
        Polynomial.C (y2Case1 x₁ x₂) * Polynomial.X ^ 2 +
        Polynomial.C (y3Case1 x₁ x₂) * Polynomial.X + Polynomial.C (y4Case1 x₁ x₂) := by
  simp only [y1Case1_def, y2Case1_def, y3Case1_def, y4Case1_def, map_neg, map_add, map_mul,
    map_pow, map_ofNat]
  ring

/-- Time derivative of `y1Case1 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y1Case1 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) (-(3 * dx₁ + dx₂)) t := by
  convert ((hx₁.const_mul (3 : ℂ)).add hx₂).neg using 1
  ext s; rfl

/-- Time derivative of `y2Case1 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y2Case1 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s))
      (3 * ((2 * x₁ t + x₂ t) * dx₁ + x₁ t * dx₂)) t := by
  have h := (hx₁.const_mul (3 : ℂ)).mul (hx₁.add hx₂)
  convert h using 1
  · ext s; rfl
  · simp only [Pi.add_apply]
    ring

/-- Time derivative of `y3Case1 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y3Case1 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s))
      (-3 * x₁ t * ((x₁ t + 2 * x₂ t) * dx₁ + x₁ t * dx₂)) t := by
  have h := (hx₁.pow 2).neg.mul (hx₁.add (hx₂.const_mul (3 : ℂ)))
  convert h using 1
  · ext s; rfl
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat,
      show 2 - 1 = 1 from rfl, pow_one]
    ring

/-- Time derivative of `y4Case1 (x₁ t) (x₂ t)`. -/
theorem hasDerivAt_y4Case1 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) :
    HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s))
      (x₁ t ^ 2 * (3 * x₂ t * dx₁ + x₁ t * dx₂)) t := by
  have h := (hx₁.pow 3).mul hx₂
  convert h using 1
  · ext s; rfl
  · simp only [Pi.pow_apply, Nat.cast_ofNat, show 3 - 1 = 2 from rfl]
    ring

/-- Zeroth-order linear constraint `dy₁ x₁^3 + dy₂ x₁^2 + dy₃ x₁ + dy₄ = 0` for `(3, 1)`
multiplicity trajectories. -/
theorem case1_ydot_constraint_zero {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t) :
    dy₁ * x₁ t ^ 3 + dy₂ * x₁ t ^ 2 + dy₃ * x₁ t + dy₄ = 0 := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  ring

/-- First-order linear constraint `3 dy₁ x₁^2 + 2 dy₂ x₁ + dy₃ = 0` for `(3, 1)`
multiplicity trajectories. -/
theorem case1_ydot_constraint_one {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t) :
    3 * dy₁ * x₁ t ^ 2 + 2 * dy₂ * x₁ t + dy₃ = 0 := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂)]
  ring

/-! #### Appendix B Case (i): all 12 coefficient-derivative elimination identities -/

/-- Expression for `dy₁` in terms of `dy₂, dy₃` in the `(3, 1)` case (repaired denominator
`3 x₁^2`). -/
theorem case1_dy1_of_dy2_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₁ = -(2 * x₁ t * dy₂ + dy₃) / (3 * x₁ t ^ 2) := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂)]
  field_simp
  ring

/-- Counterexample showing that replacing the denominator `3 x₁^2` by `3 x₁^3` in the
`(dy₂, dy₃)` formula for `dy₁` fails on a smooth trajectory with distinct nonzero zeros
(`x₁(0) = 2, x₂(0) = 1, dx₁ = 1, dx₂ = 0`). -/
theorem case1_dy1_of_dy2_dy3_printed_counterexample :
    ∃ (x₁ x₂ : ℝ → ℂ) (dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ) (t : ℝ),
      x₁ t ≠ 0 ∧ x₁ t ≠ x₂ t ∧
      HasDerivAt x₁ dx₁ t ∧ HasDerivAt x₂ dx₂ t ∧
      HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t ∧
      HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t ∧
      HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t ∧
      dy₁ ≠ -(2 * x₁ t * dy₂ + dy₃) / (3 * x₁ t ^ 3) := by
  let x₁ : ℝ → ℂ := fun s ↦ (2 : ℂ) + (s : ℂ)
  let x₂ : ℝ → ℂ := fun _ ↦ (1 : ℂ)
  have hx₁ : HasDerivAt x₁ 1 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_add (2 : ℂ)
  have hx₂ : HasDerivAt x₂ 0 0 := hasDerivAt_const (0 : ℝ) (1 : ℂ)
  refine ⟨x₁, x₂, 1, 0, -3, 15, -24, 0, ?_, ?_, hx₁, hx₂, ?_, ?_, ?_, ?_⟩
  · simp [x₁]
  · simp [x₁, x₂]
  · convert hasDerivAt_y1Case1 hx₁ hx₂ using 1; norm_num
  · convert hasDerivAt_y2Case1 hx₁ hx₂ using 1; simp [x₁, x₂]; norm_num
  · convert hasDerivAt_y3Case1 hx₁ hx₂ using 1; simp [x₁, x₂]; norm_num
  · simp [x₁]; norm_num

/-- Expression for `dy₁` in terms of `dy₂, dy₄` in the `(3, 1)` case. -/
theorem case1_dy1_of_dy2_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₁ = -(x₁ t ^ 2 * dy₂ - dy₄) / (2 * x₁ t ^ 3) := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₁` in terms of `dy₃, dy₄` in the `(3, 1)` case. -/
theorem case1_dy1_of_dy3_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₁ = (x₁ t * dy₃ + 2 * dy₄) / x₁ t ^ 3 := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₂` in terms of `dy₁, dy₃` in the `(3, 1)` case. -/
theorem case1_dy2_of_dy1_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₂ = -(3 * x₁ t ^ 2 * dy₁ + dy₃) / (2 * x₁ t) := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₂` in terms of `dy₁, dy₄` in the `(3, 1)` case. -/
theorem case1_dy2_of_dy1_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₂ = -(2 * x₁ t ^ 3 * dy₁ - dy₄) / x₁ t ^ 2 := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₂` in terms of `dy₃, dy₄` in the `(3, 1)` case. -/
theorem case1_dy2_of_dy3_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₂ = -(2 * x₁ t * dy₃ + 3 * dy₄) / x₁ t ^ 2 := by
  rw [hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₃` in terms of `dy₁, dy₂` in the `(3, 1)` case. -/
theorem case1_dy3_of_dy1_dy2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t) :
    dy₃ = -3 * x₁ t ^ 2 * dy₁ - 2 * x₁ t * dy₂ := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂)]
  ring

/-- Expression for `dy₃` in terms of `dy₁, dy₄` in the `(3, 1)` case. -/
theorem case1_dy3_of_dy1_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₃ = (x₁ t ^ 3 * dy₁ - 2 * dy₄) / x₁ t := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₃` in terms of `dy₂, dy₄` in the `(3, 1)` case. -/
theorem case1_dy3_of_dy2_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) :
    dy₃ = -(x₁ t ^ 2 * dy₂ + 3 * dy₄) / (2 * x₁ t) := by
  rw [hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  field_simp; ring

/-- Expression for `dy₄` in terms of `dy₁, dy₂` in the `(3, 1)` case. -/
theorem case1_dy4_of_dy1_dy2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t) :
    dy₄ = 2 * x₁ t ^ 3 * dy₁ + x₁ t ^ 2 * dy₂ := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  ring

/-- Expression for `dy₄` in terms of `dy₁, dy₃` in the `(3, 1)` case. -/
theorem case1_dy4_of_dy1_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t) :
    dy₄ = (1 / 2 : ℂ) * (x₁ t ^ 3 * dy₁ - x₁ t * dy₃) := by
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  ring

/-- Expression for `dy₄` in terms of `dy₂, dy₃` in the `(3, 1)` case. -/
theorem case1_dy4_of_dy2_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t) :
    dy₄ = -(1 / 3 : ℂ) * (x₁ t ^ 2 * dy₂ + 2 * x₁ t * dy₃) := by
  rw [hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂),
    hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  ring

/-! #### Case (i) derivative-inversion formulas (all 6 coefficient pairs) -/

/-- Direct expressions for `dx₁` and `dx₂` from `(dy₁, dy₂, dy₃, dy₄)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_from_all {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(3 * x₁ t * dy₁ + dy₂) / (3 * (x₁ t - x₂ t)) ∧
      dx₂ = (x₂ t ^ 3 * dy₁ + x₂ t ^ 2 * dy₂ + x₂ t * dy₃ + dy₄) / (x₁ t - x₂ t) ^ 3 := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂),
    hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₁, dy₂)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_of_dy1_dy2 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(3 * x₁ t * dy₁ + dy₂) / (3 * (x₁ t - x₂ t)) ∧
      dx₂ = ((2 * x₁ t + x₂ t) * dy₁ + dy₂) / (x₁ t - x₂ t) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₁, dy₃)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_of_dy1_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(3 * x₁ t ^ 2 * dy₁ - dy₃) / (6 * x₁ t * (x₁ t - x₂ t)) ∧
      dx₂ = (x₁ t * (x₁ t + 2 * x₂ t) * dy₁ - dy₃) / (2 * x₁ t * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₁, dy₄)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_of_dy1_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₁ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₁ : HasDerivAt (fun s ↦ y1Case1 (x₁ s) (x₂ s)) dy₁ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(x₁ t ^ 3 * dy₁ + dy₄) / (3 * x₁ t ^ 2 * (x₁ t - x₂ t)) ∧
      dx₂ = (x₁ t ^ 2 * x₂ t * dy₁ + dy₄) / (x₁ t ^ 2 * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₁.unique (hasDerivAt_y1Case1 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₂, dy₃)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_of_dy2_dy3 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₃ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = (x₁ t * dy₂ + dy₃) / (3 * x₁ t * (x₁ t - x₂ t)) ∧
      dx₂ = -(x₁ t * (x₁ t + 2 * x₂ t) * dy₂ + (2 * x₁ t + x₂ t) * dy₃) /
        (3 * x₁ t ^ 2 * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂), hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₂, dy₄)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_of_dy2_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₂ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₂ : HasDerivAt (fun s ↦ y2Case1 (x₁ s) (x₂ s)) dy₂ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = (x₁ t ^ 2 * dy₂ - 3 * dy₄) / (6 * x₁ t ^ 2 * (x₁ t - x₂ t)) ∧
      dx₂ = -(x₁ t ^ 2 * x₂ t * dy₂ - (2 * x₁ t + x₂ t) * dy₄) /
        (2 * x₁ t ^ 3 * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₂.unique (hasDerivAt_y2Case1 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-- Derivative inversion from pair `(dy₃, dy₄)` in the `(3, 1)` case. -/
theorem case1_dx1_dx2_of_dy3_dy4 {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ dy₃ dy₄ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hy₃ : HasDerivAt (fun s ↦ y3Case1 (x₁ s) (x₂ s)) dy₃ t)
    (hy₄ : HasDerivAt (fun s ↦ y4Case1 (x₁ s) (x₂ s)) dy₄ t)
    (hx₁_ne : x₁ t ≠ 0) (hx_ne : x₁ t ≠ x₂ t) :
    dx₁ = -(x₁ t * dy₃ + 3 * dy₄) / (3 * x₁ t ^ 2 * (x₁ t - x₂ t)) ∧
      dx₂ = (x₁ t * x₂ t * dy₃ + (x₁ t + 2 * x₂ t) * dy₄) /
        (x₁ t ^ 3 * (x₁ t - x₂ t)) := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hx_ne
  rw [hy₃.unique (hasDerivAt_y3Case1 hx₁ hx₂), hy₄.unique (hasDerivAt_y4Case1 hx₁ hx₂)]
  constructor <;> (field_simp; ring)

/-! #### Case (i) algebraic recovery equations for all 6 pairs `(y_{m₁}, y_{m₂})` -/

/-- Degree-2 algebraic recovery of `(x₁, x₂)` from `(y₁, y₂)` in the `(3, 1)` case. -/
theorem case1_recovery_y1_y2 (x₁ x₂ y₁ y₂ : ℂ) :
    (y1Case1 x₁ x₂ = y₁ ∧ y2Case1 x₁ x₂ = y₂) ↔
      6 * x₁ ^ 2 + 3 * y₁ * x₁ + y₂ = 0 ∧ x₂ = -(y₁ + 3 * x₁) := by
  simp only [y1Case1_def, y2Case1_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h, rfl⟩; constructor; · ring
    linear_combination -h

/-- Degree-3 algebraic recovery of `(x₁, x₂)` from `(y₁, y₃)` in the `(3, 1)` case. -/
theorem case1_recovery_y1_y3 (x₁ x₂ y₁ y₃ : ℂ) :
    (y1Case1 x₁ x₂ = y₁ ∧ y3Case1 x₁ x₂ = y₃) ↔
      8 * x₁ ^ 3 + 3 * y₁ * x₁ ^ 2 - y₃ = 0 ∧ x₂ = -(y₁ + 3 * x₁) := by
  simp only [y1Case1_def, y3Case1_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h, rfl⟩; constructor; · ring
    linear_combination h

/-- Degree-4 algebraic recovery of `(x₁, x₂)` from `(y₁, y₄)` in the `(3, 1)` case. -/
theorem case1_recovery_y1_y4 (x₁ x₂ y₁ y₄ : ℂ) :
    (y1Case1 x₁ x₂ = y₁ ∧ y4Case1 x₁ x₂ = y₄) ↔
      3 * x₁ ^ 4 + y₁ * x₁ ^ 3 + y₄ = 0 ∧ x₂ = -(y₁ + 3 * x₁) := by
  simp only [y1Case1_def, y4Case1_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor <;> ring
  · rintro ⟨h, rfl⟩; constructor; · ring
    linear_combination -h

/-- Degree-3 algebraic recovery of `(x₁, x₂)` from `(y₂, y₃)` in the `(3, 1)` case. -/
theorem case1_recovery_y2_y3 (x₁ x₂ y₂ y₃ : ℂ) (hx₁ : x₁ ≠ 0) :
    (y2Case1 x₁ x₂ = y₂ ∧ y3Case1 x₁ x₂ = y₃) ↔
      2 * x₁ ^ 3 - y₂ * x₁ - y₃ = 0 ∧ x₂ = (y₂ - 3 * x₁ ^ 2) / (3 * x₁) := by
  simp only [y2Case1_def, y3Case1_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor; · ring
    field_simp; ring
  · rintro ⟨h, rfl⟩
    constructor
    · field_simp; ring
    · field_simp; linear_combination h

/-- Degree-4 algebraic recovery of `(x₁, x₂)` from `(y₂, y₄)` in the `(3, 1)` case. -/
theorem case1_recovery_y2_y4 (x₁ x₂ y₂ y₄ : ℂ) (hx₁ : x₁ ≠ 0) :
    (y2Case1 x₁ x₂ = y₂ ∧ y4Case1 x₁ x₂ = y₄) ↔
      3 * x₁ ^ 4 - y₂ * x₁ ^ 2 + 3 * y₄ = 0 ∧ x₂ = (y₂ - 3 * x₁ ^ 2) / (3 * x₁) := by
  simp only [y2Case1_def, y4Case1_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor; · ring
    field_simp; ring
  · rintro ⟨h, rfl⟩
    constructor
    · field_simp; ring
    · field_simp; linear_combination -h

/-- Degree-4 algebraic recovery of `(x₁, x₂)` from `(y₃, y₄)` in the `(3, 1)` case. -/
theorem case1_recovery_y3_y4 (x₁ x₂ y₃ y₄ : ℂ) (hx₁ : x₁ ≠ 0) :
    (y3Case1 x₁ x₂ = y₃ ∧ y4Case1 x₁ x₂ = y₄) ↔
      x₁ ^ 4 + y₃ * x₁ + 3 * y₄ = 0 ∧ x₂ = y₄ / x₁ ^ 3 := by
  simp only [y3Case1_def, y4Case1_def]
  constructor
  · rintro ⟨rfl, rfl⟩; constructor; · ring
    field_simp
  · rintro ⟨h, rfl⟩
    constructor
    · field_simp; linear_combination -h
    · field_simp

/-- Exact degrees `m₂ ∈ {2, 3, 4}` of the six `(3, 1)` algebraic recovery polynomials for `x₁`
associated with `(y_{m₁}, y_{m₂})`. -/
theorem case1_recovery_polys_natDegree (y₁ y₂ y₃ y₄ : ℂ) :
    (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C (3 * y₁) * Polynomial.X +
        Polynomial.C y₂).natDegree = 2 ∧
      (Polynomial.C 8 * Polynomial.X ^ 3 + Polynomial.C (3 * y₁) * Polynomial.X ^ 2 +
        Polynomial.C 0 * Polynomial.X + Polynomial.C (-y₃)).natDegree = 3 ∧
      (Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C y₁ * Polynomial.X ^ 3 +
        Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C y₄).natDegree = 4 ∧
      (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
        Polynomial.C (-y₂) * Polynomial.X + Polynomial.C (-y₃)).natDegree = 3 ∧
      (Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 3 +
        Polynomial.C (-y₂) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (3 * y₄)).natDegree = 4 ∧
      (Polynomial.C 1 * Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 3 +
        Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C y₃ * Polynomial.X +
        Polynomial.C (3 * y₄)).natDegree = 4 := by
  refine ⟨quadratic_natDegree_eq (by norm_num), cubic_natDegree_eq (by norm_num),
    quartic_natDegree_eq (by norm_num), cubic_natDegree_eq (by norm_num),
    quartic_natDegree_eq (by norm_num), quartic_natDegree_eq (by norm_num)⟩

/-- Bridge to Section 2: `monicPolyWithZeros ![3, 1] ![x₁, x₂]` expands with descending
coefficients `y1Case1`–`y4Case1`. -/
theorem monicPolyWithZeros_three_one_eq (x₁ x₂ : ℂ) :
    monicPolyWithZeros ![3, 1] ![x₁, x₂] =
      Polynomial.X ^ 4 + Polynomial.C (y1Case1 x₁ x₂) * Polynomial.X ^ 3 +
        Polynomial.C (y2Case1 x₁ x₂) * Polynomial.X ^ 2 +
        Polynomial.C (y3Case1 x₁ x₂) * Polynomial.X + Polynomial.C (y4Case1 x₁ x₂) := by
  rw [monicPolyWithZeros_fin_two, pow_one, poly_case1_eq]

/-- Bridge to Section 2: `polyCoeff ![3, 1] ![x₁, x₂]` at indices `1..4` agrees with
`y1Case1`–`y4Case1`. -/
theorem polyCoeff_three_one_eq (x₁ x₂ : ℂ) :
    polyCoeff ![3, 1] ![x₁, x₂] 1 = y1Case1 x₁ x₂ ∧
      polyCoeff ![3, 1] ![x₁, x₂] 2 = y2Case1 x₁ x₂ ∧
      polyCoeff ![3, 1] ![x₁, x₂] 3 = y3Case1 x₁ x₂ ∧
      polyCoeff ![3, 1] ![x₁, x₂] 4 = y4Case1 x₁ x₂ := by
  have hM : totalMultiplicity ![3, 1] = 4 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [polyCoeff_def, hM, monicPolyWithZeros_three_one_eq];
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C];
     norm_num)

end Papers.arxiv_1904_00496

end

