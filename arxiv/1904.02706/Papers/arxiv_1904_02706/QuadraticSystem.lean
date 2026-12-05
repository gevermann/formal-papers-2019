module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Systems Featuring 2 Dependent Variables Evolving in Discrete-Time via 2
   Nonlinearly-Coupled First-Order Recursion Relations with Polynomial Right-Hand Sides",
   arXiv:1904.02706 (v1), https://arxiv.org/abs/1904.02706, DOI:
   https://doi.org/10.1080/14029251.2019.1591729. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coupled Quadratic Discrete-Time Systems, Linear Change of Variables, and Shift Generalization

This module formalizes Section 2 and Section 3 of Calogero and Payandeh (`arXiv:1904.02706v1`):

1. **Bivariate polynomial and homogeneous quadratic discrete-time systems** (`evalMvPolySystem`,
   `quadBivarPoly`, `quadStep`): representations as `MvPolynomial (Fin 2) ℂ` of total degree at
   most `2` and degree-`2` homogeneity (`isHomogeneous_quadBivarPoly`).
2. **Derivation of the `(x₁, x₂)` system from the Vieta–auxiliary ansatz** (Eqs. (11a)–(13c),
   lines 372–420): quadratic equation for `xNext`, discriminant identity Eq. (11c), exact-square
   specialization `γ = (α ^ 2 - β ^ 2) / 4` (Eq. (12a)), root pair `xStep α β` (Eq. (13a)), and
   explicit quadratic coefficients `baseCoeff1`, `baseCoeff2`, `baseCoeff3` (recording and
   repairing the sign misprint in `a₂^(n)` of Eq. (13c), accompanied by a compiling counterexample).
3. **Six-parameter linear conjugacy (`z = A *ᵥ x`)** (Eqs. (14a)–(15c), lines 437–478): Cramer's
   rule inverse via `Matrix (Fin 2) (Fin 2) ℂ`, explicit transformed coefficients `transCoeff1`,
   `transCoeff2`, `transCoeff3` matching Eqs. (15a)–(15c), and exact conjugacy between `x` and `z`
   evolutions.
4. **Non-autonomous shift generalization (`z = w + f`)** (Section 3, Eqs. (16a)–(16b),
   lines 508–526): explicit time-dependent linear and inhomogeneous terms `shiftLin1`, `shiftLin2`,
   `shiftInhom` and exact equivalence between the `z` and `w` discrete-time evolutions.

## Main declarations

* `Papers.arxiv_1904_02706.quadBivarPoly`, `Papers.arxiv_1904_02706.quadStep`,
  `Papers.arxiv_1904_02706.isHomogeneous_quadBivarPoly`: homogeneous degree-2 bivariate
  polynomial and step map.
* `Papers.arxiv_1904_02706.discriminantSq`, `Papers.arxiv_1904_02706.discriminantSq_gamma_spec`:
  discriminant identity Eq. (11c) and exact-square specialization Eq. (12a).
* `Papers.arxiv_1904_02706.xStep`, `Papers.arxiv_1904_02706.baseCoeff1`,
  `Papers.arxiv_1904_02706.baseCoeff2`, `Papers.arxiv_1904_02706.baseCoeff3`: the solvable
  `x`-system and its coefficients, plus `printedBaseCoeff2_counterexample` for Eq. (13c).
* `Papers.arxiv_1904_02706.transCoeff1`, `Papers.arxiv_1904_02706.transCoeff2`,
  `Papers.arxiv_1904_02706.transCoeff3`, `Papers.arxiv_1904_02706.zStep`: 6-parameter
  transformed quadratic system Eq. (7) and conjugacy `z_evolution_iff_x_evolution`.
* `Papers.arxiv_1904_02706.shiftLin1`, `Papers.arxiv_1904_02706.shiftLin2`,
  `Papers.arxiv_1904_02706.shiftInhom`, `Papers.arxiv_1904_02706.wStep`: shifted system
  Eq. (16b) and equivalence `w_evolution_iff_z_evolution`.

## Source correspondence

In `main.tex` (`arXiv:1904.02706v1`):

* Eq. (6) (lines 315–320): `evalMvPolySystem`, `quadBivarPoly`, `quadBivarPoly_eval`,
  `quadBivarPoly_totalDegree_le_two`, `isHomogeneous_quadBivarPoly`.
* Eq. (7) (lines 326–330): `quadStep`, `zStep`.
* Eqs. (11a)–(11c) (lines 373–387): `xNext_quadratic_eq`,
  `xNext_quadratic_roots_of_discriminantSq`, `discriminantSq`.
* Eqs. (12a)–(12b) & (13a) (lines 393–408): `discriminantSq_gamma_spec`,
  `eq_or_eq_neg_of_discriminantSq_gamma_spec`, `xStep`, `xStep_vieta_sum`, `xStep_vieta_mul`,
  `xStep_satisfies_quadratic`.
* Eqs. (13b)–(13c) (lines 411–420): `paperSign`, `baseCoeff1`, `baseCoeff2`, `baseCoeff3`,
  `xStep_eq_quadStep`, `printedBaseCoeff2`, `printedBaseCoeff2_counterexample`.
* Eqs. (14a)–(14c) & (15a)–(15c) (lines 438–478): `cramerInv_eq_inv_mulVec`,
  `eq_cramer_of_mulVec`, `transCoeff1`, `transCoeff2`, `transCoeff3`, `mulVec_xStep_eq_zStep`,
  `z_evolution_iff_x_evolution`.
* Eqs. (16a)–(16b) (lines 508–526): `shiftLin1`, `shiftLin2`, `shiftInhom`, `wStep`,
  `shiftedBivarPoly`, `wStep_eq_evalMvPolySystem`, `shiftedBivarPoly_totalDegree_le_two`,
  `w_evolution_iff_z_evolution`.

## Formalization notes

In Eq. (13c) (line 418 of `main.tex`), `a₂^(n)` is printed as `-(α + (-1)^n β) / 2` (repeating
`a₁^(n)`), whereas expanding Eq. (13a) (lines 405–407) yields `a₂^(n) = -(α - (-1)^n β) / 2`
because the `x₂^2` term in `(-1)^n β (x₁^2 - x₂^2)` carries a minus sign; see
`printedBaseCoeff2_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_02706

open Matrix MvPolynomial

/-! ### 1. Bivariate Polynomial and Homogeneous Quadratic Systems -/

/-- Evaluation of a 2-component bivariate polynomial map `P : Fin 2 → MvPolynomial (Fin 2) ℂ`
on a state vector `x : Fin 2 → ℂ`, representing `\tilde{x}_n = P^{(n)}(x_1, x_2)`. -/
noncomputable def evalMvPolySystem (P : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (x : Fin 2 → ℂ) (n : Fin 2) : ℂ :=
  MvPolynomial.eval x (P n)

/-- Definitional unfolding of `evalMvPolySystem`. -/
theorem evalMvPolySystem_def (P : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (x : Fin 2 → ℂ) (n : Fin 2) :
    evalMvPolySystem P x n = MvPolynomial.eval x (P n) := by
  unfold evalMvPolySystem
  rfl

/-- Homogeneous quadratic bivariate polynomial `a₁ X₀² + a₂ X₁² + a₃ X₀ X₁` in
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def quadBivarPoly (a₁ a₂ a₃ : ℂ) : MvPolynomial (Fin 2) ℂ :=
  C a₁ * X 0 ^ 2 + C a₂ * X 1 ^ 2 + C a₃ * X 0 * X 1

/-- Definitional unfolding of `quadBivarPoly`. -/
theorem quadBivarPoly_def (a₁ a₂ a₃ : ℂ) :
    quadBivarPoly a₁ a₂ a₃ = C a₁ * X 0 ^ 2 + C a₂ * X 1 ^ 2 + C a₃ * X 0 * X 1 := by
  unfold quadBivarPoly
  rfl

/-- Homogeneous quadratic evaluation `a₁ x₀² + a₂ x₁² + a₃ x₀ x₁`. -/
def quadStep (a₁ a₂ a₃ : Fin 2 → ℂ) (x : Fin 2 → ℂ) (n : Fin 2) : ℂ :=
  a₁ n * (x 0) ^ 2 + a₂ n * (x 1) ^ 2 + a₃ n * (x 0) * (x 1)

/-- Definitional unfolding of `quadStep`. -/
theorem quadStep_def (a₁ a₂ a₃ : Fin 2 → ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    quadStep a₁ a₂ a₃ x n =
      a₁ n * (x 0) ^ 2 + a₂ n * (x 1) ^ 2 + a₃ n * (x 0) * (x 1) := by
  unfold quadStep
  rfl

/-- Evaluating `quadBivarPoly` via `MvPolynomial.eval` agrees with `quadStep`. -/
@[simp]
theorem quadBivarPoly_eval (a₁ a₂ a₃ : Fin 2 → ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    MvPolynomial.eval x (quadBivarPoly (a₁ n) (a₂ n) (a₃ n)) = quadStep a₁ a₂ a₃ x n := by
  rw [quadBivarPoly_def, quadStep_def]
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]

/-- `quadStep` is an instance of the general bivariate polynomial system `evalMvPolySystem`. -/
theorem quadStep_eq_evalMvPolySystem (a₁ a₂ a₃ : Fin 2 → ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    quadStep a₁ a₂ a₃ x n =
      evalMvPolySystem (fun m ↦ quadBivarPoly (a₁ m) (a₂ m) (a₃ m)) x n := by
  rw [evalMvPolySystem_def, quadBivarPoly_eval]

/-- Every `quadBivarPoly a₁ a₂ a₃` has total degree at most `2`. -/
theorem quadBivarPoly_totalDegree_le_two (a₁ a₂ a₃ : ℂ) :
    totalDegree (quadBivarPoly a₁ a₂ a₃) ≤ 2 := by
  rw [quadBivarPoly_def]
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_mul _ _) ?_
      have h1 : totalDegree (C a₁ : MvPolynomial (Fin 2) ℂ) = 0 := totalDegree_C a₁
      have h2 : totalDegree ((X 0 : MvPolynomial (Fin 2) ℂ) ^ 2) ≤ 2 * 1 := by simp
      omega
    · refine le_trans (totalDegree_mul _ _) ?_
      have h1 : totalDegree (C a₂ : MvPolynomial (Fin 2) ℂ) = 0 := totalDegree_C a₂
      have h2 : totalDegree ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) ≤ 2 * 1 := by simp
      omega
  · refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
    simp [totalDegree_C, totalDegree_X]

/-- Every `quadBivarPoly a₁ a₂ a₃` is a homogeneous polynomial of degree `2`. -/
theorem isHomogeneous_quadBivarPoly (a₁ a₂ a₃ : ℂ) :
    IsHomogeneous (quadBivarPoly a₁ a₂ a₃) 2 := by
  rw [quadBivarPoly_def]
  have h0 : IsHomogeneous (C a₁ * (X 0 : MvPolynomial (Fin 2) ℂ) ^ 2) 2 := by
    have hx2 : IsHomogeneous ((X 0 : MvPolynomial (Fin 2) ℂ) ^ 2) 2 := by
      simpa [sq] using IsHomogeneous.mul (isHomogeneous_X ℂ (0 : Fin 2))
        (isHomogeneous_X ℂ (0 : Fin 2))
    simpa using IsHomogeneous.mul (isHomogeneous_C (Fin 2) a₁) hx2
  have h1 : IsHomogeneous (C a₂ * (X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) 2 := by
    have hx2 : IsHomogeneous ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) 2 := by
      simpa [sq] using IsHomogeneous.mul (isHomogeneous_X ℂ (1 : Fin 2))
        (isHomogeneous_X ℂ (1 : Fin 2))
    simpa using IsHomogeneous.mul (isHomogeneous_C (Fin 2) a₂) hx2
  have h2 : IsHomogeneous (C a₃ * (X 0 : MvPolynomial (Fin 2) ℂ) * X 1) 2 := by
    have ha : IsHomogeneous (C a₃ * (X 0 : MvPolynomial (Fin 2) ℂ)) 1 := by
      simpa using IsHomogeneous.mul (isHomogeneous_C (Fin 2) a₃) (isHomogeneous_X ℂ (0 : Fin 2))
    simpa using IsHomogeneous.mul ha (isHomogeneous_X ℂ (1 : Fin 2))
  exact IsHomogeneous.add (IsHomogeneous.add h0 h1) h2

/-! ### 2. Derivation of the `(x₁, x₂)` Quadratic System and Eq. (13c) Sign Repair -/

/-- Sign convention `(-1) ^ (n + 1)` matching `n = 1, 2` for `Fin 2` (`-1` at `0`, `+1` at `1`). -/
def paperSign (n : Fin 2) : ℂ := (-1 : ℂ) ^ ((n : ℕ) + 1)

/-- Definitional unfolding of `paperSign`. -/
theorem paperSign_def (n : Fin 2) : paperSign n = (-1 : ℂ) ^ ((n : ℕ) + 1) := by
  unfold paperSign
  rfl

@[simp]
theorem paperSign_zero : paperSign 0 = -1 := by
  rw [paperSign_def]
  norm_num

@[simp]
theorem paperSign_one : paperSign 1 = 1 := by
  rw [paperSign_def]
  norm_num

@[simp]
theorem paperSign_sq (n : Fin 2) : (paperSign n) ^ 2 = 1 := by
  fin_cases n <;> simp

/-- The two root signs `paperSign 0` and `paperSign 1` sum to `0`. -/
theorem paperSign_zero_add_one : paperSign 0 + paperSign 1 = 0 := by
  simp

/-- Quadratic equation
`xNext ^ 2 + α * (x₁ + x₂) ^ 2 * xNext + (x₁ + x₂) ^ 2 * (β ^ 2 * x₁ * x₂ + γ * (x₁ + x₂) ^ 2) = 0`
satisfied by each updated root `xNext` when `y₁ = -(x₁ + x₂)`, `y₂ = x₁ x₂`,
`yNext₁ = α y₁^2`, `yNext₂ = β^2 y₁^2 y₂ + γ y₁^4`, and `xNext^2 + yNext₁ xNext + yNext₂ = 0`. -/
theorem xNext_quadratic_eq {α β γ x₁ x₂ y₁ y₂ yNext₁ yNext₂ xNext : ℂ}
    (hy₁ : y₁ = -(x₁ + x₂)) (hy₂ : y₂ = x₁ * x₂)
    (hyNext₁ : yNext₁ = α * y₁ ^ 2) (hyNext₂ : yNext₂ = β ^ 2 * y₁ ^ 2 * y₂ + γ * y₁ ^ 4)
    (hroot : xNext ^ 2 + yNext₁ * xNext + yNext₂ = 0) :
    xNext ^ 2 + α * (x₁ + x₂) ^ 2 * xNext +
      (x₁ + x₂) ^ 2 * (β ^ 2 * x₁ * x₂ + γ * (x₁ + x₂) ^ 2) = 0 := by
  rw [hyNext₁, hyNext₂, hy₁, hy₂] at hroot
  linear_combination hroot

/-- Squared discriminant
`(x₁ + x₂)^2 * ((α^2 - 4 γ) * (x₁ + x₂)^2 - 4 β^2 x₁ x₂)` of the quadratic equation for `xNext`. -/
def discriminantSq (α β γ x₁ x₂ : ℂ) : ℂ :=
  (x₁ + x₂) ^ 2 * ((α ^ 2 - 4 * γ) * (x₁ + x₂) ^ 2 - 4 * β ^ 2 * x₁ * x₂)

/-- Definitional unfolding of `discriminantSq`. -/
theorem discriminantSq_def (α β γ x₁ x₂ : ℂ) :
    discriminantSq α β γ x₁ x₂ =
      (x₁ + x₂) ^ 2 * ((α ^ 2 - 4 * γ) * (x₁ + x₂) ^ 2 - 4 * β ^ 2 * x₁ * x₂) := by
  unfold discriminantSq
  rfl

/-- Quadratic root formula for `xNext` in terms of any square root `Δ` of
`discriminantSq α β γ x₁ x₂`. -/
theorem xNext_quadratic_roots_of_discriminantSq {α β γ x₁ x₂ xNext Δ : ℂ}
    (hΔ : Δ ^ 2 = discriminantSq α β γ x₁ x₂) :
    xNext ^ 2 + α * (x₁ + x₂) ^ 2 * xNext +
        (x₁ + x₂) ^ 2 * (β ^ 2 * x₁ * x₂ + γ * (x₁ + x₂) ^ 2) = 0 ↔
      xNext = -(α * (x₁ + x₂) ^ 2 + paperSign 0 * Δ) / 2 ∨
        xNext = -(α * (x₁ + x₂) ^ 2 + paperSign 1 * Δ) / 2 := by
  have hfac :
      xNext ^ 2 + α * (x₁ + x₂) ^ 2 * xNext +
          (x₁ + x₂) ^ 2 * (β ^ 2 * x₁ * x₂ + γ * (x₁ + x₂) ^ 2) =
        (xNext - (-(α * (x₁ + x₂) ^ 2 + paperSign 0 * Δ) / 2)) *
          (xNext - (-(α * (x₁ + x₂) ^ 2 + paperSign 1 * Δ) / 2)) := by
    simp only [paperSign_zero, paperSign_one]
    calc
      xNext ^ 2 + α * (x₁ + x₂) ^ 2 * xNext +
          (x₁ + x₂) ^ 2 * (β ^ 2 * x₁ * x₂ + γ * (x₁ + x₂) ^ 2)
        = (xNext + α * (x₁ + x₂) ^ 2 / 2) ^ 2 - discriminantSq α β γ x₁ x₂ / 4 := by
            rw [discriminantSq_def]; ring
      _ = (xNext + α * (x₁ + x₂) ^ 2 / 2) ^ 2 - Δ ^ 2 / 4 := by rw [hΔ]
      _ = (xNext - (-(α * (x₁ + x₂) ^ 2 + -1 * Δ) / 2)) *
            (xNext - (-(α * (x₁ + x₂) ^ 2 + 1 * Δ) / 2)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exact-square discriminant identity: when `γ = (α^2 - β^2) / 4`,
`discriminantSq α β γ x₁ x₂ = (β * (x₁ ^ 2 - x₂ ^ 2)) ^ 2`. -/
theorem discriminantSq_gamma_spec (α β x₁ x₂ : ℂ) :
    discriminantSq α β ((α ^ 2 - β ^ 2) / 4) x₁ x₂ =
      (β * (x₁ ^ 2 - x₂ ^ 2)) ^ 2 := by
  rw [discriminantSq_def]
  ring

/-- Square-root characterization under `γ = (α^2 - β^2) / 4`: `Δ ^ 2` equals `discriminantSq`
if and only if `Δ = β * (x₁ ^ 2 - x₂ ^ 2)` or `Δ = -(β * (x₁ ^ 2 - x₂ ^ 2))`. -/
theorem eq_or_eq_neg_of_discriminantSq_gamma_spec (α β x₁ x₂ Δ : ℂ) :
    Δ ^ 2 = discriminantSq α β ((α ^ 2 - β ^ 2) / 4) x₁ x₂ ↔
      Δ = β * (x₁ ^ 2 - x₂ ^ 2) ∨ Δ = -(β * (x₁ ^ 2 - x₂ ^ 2)) := by
  rw [discriminantSq_gamma_spec, sq_eq_sq_iff_eq_or_eq_neg]

/-- Solvable homogeneous quadratic step map for `(x₁, x₂)`:
`xStep α β x n = -(α * (x 0 + x 1)^2 + (-1)^(n+1) * β * ((x 0)^2 - (x 1)^2)) / 2`. -/
noncomputable def xStep (α β : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) : ℂ :=
  -(α * (x 0 + x 1) ^ 2 + paperSign n * β * ((x 0) ^ 2 - (x 1) ^ 2)) / 2

/-- Definitional unfolding of `xStep`. -/
theorem xStep_def (α β : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    xStep α β x n =
      -(α * (x 0 + x 1) ^ 2 + paperSign n * β * ((x 0) ^ 2 - (x 1) ^ 2)) / 2 := by
  unfold xStep
  rfl

/-- First homogeneous quadratic coefficient `-(α + (-1)^(n+1) β) / 2` of `xStep`. -/
noncomputable def baseCoeff1 (α β : ℂ) (n : Fin 2) : ℂ :=
  -(α + paperSign n * β) / 2

/-- Definitional unfolding of `baseCoeff1`. -/
theorem baseCoeff1_def (α β : ℂ) (n : Fin 2) :
    baseCoeff1 α β n = -(α + paperSign n * β) / 2 := by
  unfold baseCoeff1
  rfl

/-- Second homogeneous quadratic coefficient `-(α - (-1)^(n+1) β) / 2` of `xStep`. -/
noncomputable def baseCoeff2 (α β : ℂ) (n : Fin 2) : ℂ :=
  -(α - paperSign n * β) / 2

/-- Definitional unfolding of `baseCoeff2`. -/
theorem baseCoeff2_def (α β : ℂ) (n : Fin 2) :
    baseCoeff2 α β n = -(α - paperSign n * β) / 2 := by
  unfold baseCoeff2
  rfl

/-- Cross-term quadratic coefficient `-α` of `xStep`. -/
def baseCoeff3 (α : ℂ) (_n : Fin 2) : ℂ := -α

/-- Definitional unfolding of `baseCoeff3`. -/
theorem baseCoeff3_def (α : ℂ) (n : Fin 2) : baseCoeff3 α n = -α := by
  unfold baseCoeff3
  rfl

/-- **Homogeneous quadratic form of `xStep`**: `xStep α β` equals
`quadStep (baseCoeff1 α β) (baseCoeff2 α β) (baseCoeff3 α)`. -/
theorem xStep_eq_quadStep (α β : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    xStep α β x n =
      quadStep (baseCoeff1 α β) (baseCoeff2 α β) (baseCoeff3 α) x n := by
  rw [xStep_def, quadStep_def, baseCoeff1_def, baseCoeff2_def, baseCoeff3_def]
  ring

/-- Vieta sum compatibility of `xStep`:
`-(xStep α β x 0 + xStep α β x 1) = α * (-(x 0 + x 1)) ^ 2`. -/
theorem xStep_vieta_sum (α β : ℂ) (x : Fin 2 → ℂ) :
    -(xStep α β x 0 + xStep α β x 1) = α * (-(x 0 + x 1)) ^ 2 := by
  rw [xStep_def, xStep_def, paperSign_zero, paperSign_one]
  ring

/-- Vieta product compatibility of `xStep` with `γ = (α ^ 2 - β ^ 2) / 4`. -/
theorem xStep_vieta_mul (α β : ℂ) (x : Fin 2 → ℂ) :
    xStep α β x 0 * xStep α β x 1 =
      β ^ 2 * (-(x 0 + x 1)) ^ 2 * (x 0 * x 1) +
        ((α ^ 2 - β ^ 2) / 4) * (-(x 0 + x 1)) ^ 4 := by
  rw [xStep_def, xStep_def, paperSign_zero, paperSign_one]
  ring

/-- Both components of `xStep α β x` satisfy the quadratic root-evolution equation with
`γ = (α ^ 2 - β ^ 2) / 4`. -/
theorem xStep_satisfies_quadratic (α β : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    (xStep α β x n) ^ 2 + α * (x 0 + x 1) ^ 2 * (xStep α β x n) +
      (x 0 + x 1) ^ 2 * (β ^ 2 * x 0 * x 1 + ((α ^ 2 - β ^ 2) / 4) * (x 0 + x 1) ^ 2) = 0 := by
  rw [xNext_quadratic_roots_of_discriminantSq (discriminantSq_gamma_spec α β (x 0) (x 1)).symm]
  fin_cases n
  · left
    change xStep α β x 0 = _
    rw [xStep_def, paperSign_zero]
    ring
  · right
    change xStep α β x 1 = _
    rw [xStep_def, paperSign_one]
    ring

/-- Unrepaired plus-sign variant `-(α + (-1)^(n+1) β) / 2` for the second quadratic coefficient,
defined to witness its discrepancy against `xStep` and the Vieta product recursion. -/
noncomputable def printedBaseCoeff2 (α β : ℂ) (n : Fin 2) : ℂ :=
  -(α + paperSign n * β) / 2

/-- Definitional unfolding of `printedBaseCoeff2`. -/
theorem printedBaseCoeff2_def (α β : ℂ) (n : Fin 2) :
    printedBaseCoeff2 α β n = -(α + paperSign n * β) / 2 := by
  unfold printedBaseCoeff2
  rfl

/-- **Counterexample to the plus-sign variant `printedBaseCoeff2`**: on generic non-resonant
parameters `α = 2`, `β = 1` (`α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`) and non-degenerate state
`x = ![1, 2]` (`x 0 ≠ x 1`, `x 0 + x 1 ≠ 0`), replacing `baseCoeff2` by `printedBaseCoeff2`
disagrees with `xStep` on both components and violates the Vieta product update
`β ^ 2 * y₁ ^ 2 * y₂ + ((α ^ 2 - β ^ 2) / 4) * y₁ ^ 4`. -/
theorem printedBaseCoeff2_counterexample :
    let α : ℂ := 2
    let β : ℂ := 1
    let x : Fin 2 → ℂ := ![1, 2]
    let xNextPrinted := quadStep (baseCoeff1 α β) (printedBaseCoeff2 α β) (baseCoeff3 α) x
    α ≠ 0 ∧ β ≠ 0 ∧ α ^ 2 ≠ β ^ 2 ∧ x 0 ≠ x 1 ∧ x 0 + x 1 ≠ 0 ∧
      xStep α β x 0 ≠ xNextPrinted 0 ∧
      xStep α β x 1 ≠ xNextPrinted 1 ∧
      xNextPrinted 0 * xNextPrinted 1 ≠
        β ^ 2 * (-(x 0 + x 1)) ^ 2 * (x 0 * x 1) +
          ((α ^ 2 - β ^ 2) / 4) * (-(x 0 + x 1)) ^ 4 := by
  dsimp only
  rw [xStep_def, xStep_def, quadStep_def, quadStep_def,
    baseCoeff1_def, baseCoeff1_def, printedBaseCoeff2_def, printedBaseCoeff2_def,
    baseCoeff3_def, baseCoeff3_def, paperSign_zero, paperSign_one]
  norm_num

/-! ### 3. Linear Change of Variables (`z = A *ᵥ x`) and 6-Parameter Quadratic System -/

/-- Explicit Cramer's rule expression for `A⁻¹ *ᵥ z` on `Matrix (Fin 2) (Fin 2) ℂ`:
`A⁻¹ *ᵥ z = ![(A₂₂ z₁ - A₁₂ z₂) / det A, (-A₂₁ z₁ + A₁₁ z₂) / det A]`. -/
theorem cramerInv_eq_inv_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    A⁻¹ *ᵥ z =
      ![(A 1 1 * z 0 - A 0 1 * z 1) / A.det,
        (-A 1 0 * z 0 + A 0 0 * z 1) / A.det] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Ring.inverse_eq_inv', div_eq_inv_mul] <;>
    ring

/-- Recovering `x` from `z = A *ᵥ x` via Cramer's rule when `A.det ≠ 0`. -/
theorem eq_cramer_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    {x z : Fin 2 → ℂ} (hz : z = A *ᵥ x) :
    x 0 = (A 1 1 * z 0 - A 0 1 * z 1) / A.det ∧
      x 1 = (-A 1 0 * z 0 + A 0 0 * z 1) / A.det := by
  have hunit : IsUnit A.det := Ne.isUnit hA
  have hx : x = A⁻¹ *ᵥ z := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
  rw [hx, cramerInv_eq_inv_mulVec A]
  exact ⟨rfl, rfl⟩

/-- First transformed quadratic coefficient `a_{n1}` under `z = A *ᵥ x`. -/
noncomputable def transCoeff1 (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (n : Fin 2) : ℂ :=
  (A.det)⁻¹ ^ 2 *
    ((A 1 1) ^ 2 * (A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) +
      (A 1 0) ^ 2 * (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) -
      A 1 1 * A 1 0 * (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1))

/-- Definitional unfolding of `transCoeff1`. -/
theorem transCoeff1_def (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (n : Fin 2) :
    transCoeff1 A α β n =
      (A.det)⁻¹ ^ 2 *
        ((A 1 1) ^ 2 * (A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) +
          (A 1 0) ^ 2 * (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) -
          A 1 1 * A 1 0 * (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1)) := by
  unfold transCoeff1
  rfl

/-- Second transformed quadratic coefficient `a_{n2}` under `z = A *ᵥ x`. -/
noncomputable def transCoeff2 (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (n : Fin 2) : ℂ :=
  (A.det)⁻¹ ^ 2 *
    ((A 0 1) ^ 2 * (A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) +
      (A 0 0) ^ 2 * (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) -
      A 0 0 * A 0 1 * (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1))

/-- Definitional unfolding of `transCoeff2`. -/
theorem transCoeff2_def (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (n : Fin 2) :
    transCoeff2 A α β n =
      (A.det)⁻¹ ^ 2 *
        ((A 0 1) ^ 2 * (A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) +
          (A 0 0) ^ 2 * (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) -
          A 0 0 * A 0 1 * (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1)) := by
  unfold transCoeff2
  rfl

/-- Cross-term transformed quadratic coefficient `a_{n3}` under `z = A *ᵥ x`. -/
noncomputable def transCoeff3 (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (n : Fin 2) : ℂ :=
  (A.det)⁻¹ ^ 2 *
    (-2 * A 0 1 * A 1 1 * (A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) -
      2 * A 1 0 * A 0 0 * (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) +
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1))

/-- Definitional unfolding of `transCoeff3`. -/
theorem transCoeff3_def (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (n : Fin 2) :
    transCoeff3 A α β n =
      (A.det)⁻¹ ^ 2 *
        (-2 * A 0 1 * A 1 1 * (A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) -
          2 * A 1 0 * A 0 0 * (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) +
          (A 0 0 * A 1 1 + A 0 1 * A 1 0) *
            (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1)) := by
  unfold transCoeff3
  rfl

/-- Step map of the 6-parameter homogeneous quadratic system
`zStep A α β z n = a_{n1} z₁² + a_{n2} z₂² + a_{n3} z₁ z₂`. -/
noncomputable def zStep (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (z : Fin 2 → ℂ) (n : Fin 2) : ℂ :=
  quadStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) z n

/-- Definitional unfolding of `zStep`. -/
theorem zStep_def (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (z : Fin 2 → ℂ) (n : Fin 2) :
    zStep A α β z n =
      quadStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) z n := by
  unfold zStep
  rfl

/-- **Algebraic conjugacy identity** (`zStep ∘ (A *ᵥ ·) = (A *ᵥ ·) ∘ xStep`): for any `2 × 2`
complex matrix `A` with `A.det ≠ 0`, pushing `xStep α β` forward along `z = A *ᵥ x` produces
`zStep A α β`. -/
theorem mulVec_xStep_eq_zStep {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    (α β : ℂ) (x : Fin 2 → ℂ) :
    A *ᵥ xStep α β x = zStep A α β (A *ᵥ x) := by
  ext n
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det := (Matrix.det_fin_two A).symm
  rw [zStep_def, quadStep_def, transCoeff1_def, transCoeff2_def, transCoeff3_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xStep_eq_quadStep, quadStep_def]
  have hx0 : (A 1 1 * (A 0 0 * x 0 + A 0 1 * x 1) - A 0 1 * (A 1 0 * x 0 + A 1 1 * x 1)) =
      A.det * x 0 := by
    rw [← hdet]; ring
  have hx1 : (-A 1 0 * (A 0 0 * x 0 + A 0 1 * x 1) + A 0 0 * (A 1 0 * x 0 + A 1 1 * x 1)) =
      A.det * x 1 := by
    rw [← hdet]; ring
  have hD2 : (A.det) ^ 2 * (A.det)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hA, one_pow]
  calc
    A n 0 * (baseCoeff1 α β 0 * x 0 ^ 2 + baseCoeff2 α β 0 * x 1 ^ 2 +
        baseCoeff3 α 0 * x 0 * x 1) +
      A n 1 * (baseCoeff1 α β 1 * x 0 ^ 2 + baseCoeff2 α β 1 * x 1 ^ 2 +
        baseCoeff3 α 1 * x 0 * x 1)
      = ((A.det) ^ 2 * (A.det)⁻¹ ^ 2) *
          ((A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) * x 0 ^ 2 +
            (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) * x 1 ^ 2 +
            (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1) * x 0 * x 1) := by
          rw [hD2]; ring
    _ = (A.det)⁻¹ ^ 2 *
          ((A n 0 * baseCoeff1 α β 0 + A n 1 * baseCoeff1 α β 1) * (A.det * x 0) ^ 2 +
            (A n 0 * baseCoeff2 α β 0 + A n 1 * baseCoeff2 α β 1) * (A.det * x 1) ^ 2 +
            (A n 0 * baseCoeff3 α 0 + A n 1 * baseCoeff3 α 1) *
              (A.det * x 0) * (A.det * x 1)) := by ring
    _ = _ := by
          rw [← hx0, ← hx1]
          ring

/-- Equivalence of trajectories under `z ℓ = A *ᵥ x ℓ` when `A.det ≠ 0`. -/
theorem z_evolution_iff_x_evolution {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    (α β : ℂ) {x z : ℕ → Fin 2 → ℂ} (hz : ∀ ℓ, z ℓ = A *ᵥ x ℓ) :
    (∀ ℓ, z (ℓ + 1) = zStep A α β (z ℓ)) ↔ (∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) := by
  have hunit : IsUnit A.det := Ne.isUnit hA
  constructor
  · intro hz_evol ℓ
    have hstep := hz_evol ℓ
    rw [hz (ℓ + 1), hz ℓ, ← mulVec_xStep_eq_zStep hA α β (x ℓ)] at hstep
    have hinv := congrArg (A⁻¹ *ᵥ ·) hstep
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit] using hinv
  · intro hx_evol ℓ
    rw [hz (ℓ + 1), hx_evol ℓ, mulVec_xStep_eq_zStep hA α β (x ℓ), ← hz ℓ]

/-! ### 4. Assigned Shift Generalization (`z = w + f`) -/

/-- Time-dependent first linear coefficient `g_{n1}(ℓ) = 2 a_{n1} f₁(ℓ) + a_{n3} f₂(ℓ)`. -/
def shiftLin1 (a₁ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) : ℂ :=
  2 * a₁ n * f ℓ 0 + a₃ n * f ℓ 1

/-- Definitional unfolding of `shiftLin1`. -/
theorem shiftLin1_def (a₁ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) :
    shiftLin1 a₁ a₃ f ℓ n = 2 * a₁ n * f ℓ 0 + a₃ n * f ℓ 1 := by
  unfold shiftLin1
  rfl

/-- Time-dependent second linear coefficient `g_{n2}(ℓ) = 2 a_{n2} f₂(ℓ) + a_{n3} f₁(ℓ)`. -/
def shiftLin2 (a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) : ℂ :=
  2 * a₂ n * f ℓ 1 + a₃ n * f ℓ 0

/-- Definitional unfolding of `shiftLin2`. -/
theorem shiftLin2_def (a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) :
    shiftLin2 a₂ a₃ f ℓ n = 2 * a₂ n * f ℓ 1 + a₃ n * f ℓ 0 := by
  unfold shiftLin2
  rfl

/-- Time-dependent inhomogeneous term
`h_n(ℓ) = a_{n1} f₁(ℓ)² + a_{n2} f₂(ℓ)² + a_{n3} f₁(ℓ) f₂(ℓ) - f_n(ℓ + 1)`. -/
def shiftInhom (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) : ℂ :=
  a₁ n * (f ℓ 0) ^ 2 + a₂ n * (f ℓ 1) ^ 2 + a₃ n * f ℓ 0 * f ℓ 1 - f (ℓ + 1) n

/-- Definitional unfolding of `shiftInhom`. -/
theorem shiftInhom_def (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) :
    shiftInhom a₁ a₂ a₃ f ℓ n =
      a₁ n * (f ℓ 0) ^ 2 + a₂ n * (f ℓ 1) ^ 2 + a₃ n * f ℓ 0 * f ℓ 1 - f (ℓ + 1) n := by
  unfold shiftInhom
  rfl

/-- Non-autonomous quadratic-plus-affine discrete-time update for `w(ℓ)`. -/
def wStep (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ)
    (w : Fin 2 → ℂ) (n : Fin 2) : ℂ :=
  quadStep a₁ a₂ a₃ w n + shiftLin1 a₁ a₃ f ℓ n * w 0 +
    shiftLin2 a₂ a₃ f ℓ n * w 1 + shiftInhom a₁ a₂ a₃ f ℓ n

/-- Definitional unfolding of `wStep`. -/
theorem wStep_def (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ) (ℓ : ℕ)
    (w : Fin 2 → ℂ) (n : Fin 2) :
    wStep a₁ a₂ a₃ f ℓ w n =
      quadStep a₁ a₂ a₃ w n + shiftLin1 a₁ a₃ f ℓ n * w 0 +
        shiftLin2 a₂ a₃ f ℓ n * w 1 + shiftInhom a₁ a₂ a₃ f ℓ n := by
  unfold wStep
  rfl

/-- Bivariate quadratic-plus-affine polynomial in `MvPolynomial (Fin 2) ℂ` representing the
right-hand side of `wStep` at discrete time `ℓ`. -/
noncomputable def shiftedBivarPoly (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ)
    (ℓ : ℕ) (n : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  quadBivarPoly (a₁ n) (a₂ n) (a₃ n) +
    C (shiftLin1 a₁ a₃ f ℓ n) * X 0 +
    C (shiftLin2 a₂ a₃ f ℓ n) * X 1 +
    C (shiftInhom a₁ a₂ a₃ f ℓ n)

/-- Definitional unfolding of `shiftedBivarPoly`. -/
theorem shiftedBivarPoly_def (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ)
    (ℓ : ℕ) (n : Fin 2) :
    shiftedBivarPoly a₁ a₂ a₃ f ℓ n =
      quadBivarPoly (a₁ n) (a₂ n) (a₃ n) +
        C (shiftLin1 a₁ a₃ f ℓ n) * X 0 +
        C (shiftLin2 a₂ a₃ f ℓ n) * X 1 +
        C (shiftInhom a₁ a₂ a₃ f ℓ n) := by
  unfold shiftedBivarPoly
  rfl

/-- At every discrete time `ℓ`, `wStep` evaluates `shiftedBivarPoly` via `evalMvPolySystem`. -/
theorem wStep_eq_evalMvPolySystem (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ)
    (ℓ : ℕ) (w : Fin 2 → ℂ) (n : Fin 2) :
    wStep a₁ a₂ a₃ f ℓ w n =
      evalMvPolySystem (shiftedBivarPoly a₁ a₂ a₃ f ℓ) w n := by
  rw [evalMvPolySystem_def, shiftedBivarPoly_def, wStep_def]
  simp only [map_add, map_mul, eval_C, eval_X, quadBivarPoly_eval]

/-- Every `shiftedBivarPoly a₁ a₂ a₃ f ℓ n` has total degree at most `2`. -/
theorem shiftedBivarPoly_totalDegree_le_two (a₁ a₂ a₃ : Fin 2 → ℂ) (f : ℕ → Fin 2 → ℂ)
    (ℓ : ℕ) (n : Fin 2) :
    totalDegree (shiftedBivarPoly a₁ a₂ a₃ f ℓ n) ≤ 2 := by
  rw [shiftedBivarPoly_def]
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_add _ _) (max_le (quadBivarPoly_totalDegree_le_two _ _ _) ?_)
      refine le_trans (totalDegree_mul _ _) ?_
      simp [totalDegree_C, totalDegree_X]
    · refine le_trans (totalDegree_mul _ _) ?_
      simp [totalDegree_C, totalDegree_X]
  · simp [totalDegree_C]

/-- **Shift equivalence**: under `z ℓ n = w ℓ n + f ℓ n`, `z` satisfies the homogeneous quadratic
recursion `z (ℓ + 1) = quadStep a₁ a₂ a₃ (z ℓ)` if and only if `w` satisfies the non-autonomous
recursion `w (ℓ + 1) = wStep a₁ a₂ a₃ f ℓ (w ℓ)`. -/
theorem w_evolution_iff_z_evolution (a₁ a₂ a₃ : Fin 2 → ℂ) (f w z : ℕ → Fin 2 → ℂ)
    (hzw : ∀ ℓ n, z ℓ n = w ℓ n + f ℓ n) :
    (∀ ℓ, w (ℓ + 1) = wStep a₁ a₂ a₃ f ℓ (w ℓ)) ↔
      (∀ ℓ, z (ℓ + 1) = quadStep a₁ a₂ a₃ (z ℓ)) := by
  have hstep : ∀ ℓ n,
      quadStep a₁ a₂ a₃ (z ℓ) n - f (ℓ + 1) n = wStep a₁ a₂ a₃ f ℓ (w ℓ) n := by
    intro ℓ n
    rw [wStep_def, quadStep_def, quadStep_def, shiftLin1_def, shiftLin2_def, shiftInhom_def,
      hzw ℓ 0, hzw ℓ 1]
    ring
  constructor
  · intro hw ℓ
    ext n
    have hwn := congrFun (hw ℓ) n
    rw [← hstep ℓ n] at hwn
    rw [hzw (ℓ + 1) n]
    linear_combination hwn
  · intro hz ℓ
    ext n
    have hzn := congrFun (hz ℓ) n
    rw [← hstep ℓ n, ← hzn, hzw (ℓ + 1) n]
    ring

end Papers.arxiv_1904_02706
