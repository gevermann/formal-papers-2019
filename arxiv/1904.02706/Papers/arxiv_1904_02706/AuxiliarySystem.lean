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

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit Solution of the Auxiliary Discrete-Time System (Appendix A)

This module formalizes Appendix A and Eq. (8) of Calogero and Payandeh (`arXiv:1904.02706v1`),
solving the initial-value problem for the coupled discrete-time system
`y₁ (ℓ + 1) = α * (y₁ ℓ) ^ 2`, `y₂ (ℓ + 1) = β ^ 2 * (y₁ ℓ) ^ 2 * y₂ ℓ + γ * (y₁ ℓ) ^ 4`.

## Main declarations

* `Papers.arxiv_1904_02706.y₁Step`, `Papers.arxiv_1904_02706.y₂Step`: step maps.
* `Papers.arxiv_1904_02706.IsAuxSystemSolution`: solution predicate for `(y₁, y₂)`.
* `Papers.arxiv_1904_02706.auxSolution`: canonical iterated solution from initial data.
* `Papers.arxiv_1904_02706.y₁Explicit`: closed-form solution for `y₁`.
* `Papers.arxiv_1904_02706.y₂Explicit`: closed-form solution for `y₂` (`α ≠ 0`, `β ≠ 0`,
  `α ^ 2 ≠ β ^ 2`).
* `Papers.arxiv_1904_02706.y₂ExplicitGammaSpec`: unified closed-form solution when
  `γ = (α ^ 2 - β ^ 2) / 4` and `α ≠ 0` (covering all `β : ℂ`).
* `Papers.arxiv_1904_02706.y₁_eq_explicit`, `Papers.arxiv_1904_02706.y₂_eq_explicit`,
  `Papers.arxiv_1904_02706.y₂_eq_explicit_gamma_spec`: exact solution theorems.

## Source correspondence

In `main.tex` (`arXiv:1904.02706v1`):

* Eq. (8) (lines 337–339): `y₁Step`, `y₂Step`, `IsAuxSystemSolution`.
* Eqs. (17a)–(17b) (lines 551–558): `y₁Explicit`, `y₁_eq_explicit`, `y₁_eq_zero_of_alpha_zero`.
* Eqs. (18), (19a)–(19b), (20) & Remark A-1 empty sum/product convention on `Finset.range 0`
  (lines 564–588): `auxY`, `y₂_eq_prod_mul_auxY`, `auxY_zero`, `auxY_eq_sum`.
* Eqs. (21a)–(21c) (lines 594–607): `auxF`, `auxY_succ`, `auxF_eq_explicit`.
* Eqs. (22a)–(22b) (lines 614–627): `auxY_eq_explicit`, `y₂Explicit`, `y₂_eq_explicit`,
  `y₂_eq_explicit_resonant`, `y₂_eq_explicit_beta_zero`.
* Specialization `γ = (α ^ 2 - β ^ 2) / 4`, Eq. (12a) (lines 631–633): `y₂ExplicitGammaSpec`,
  `y₂_eq_explicit_gamma_spec`, `y₂Explicit_eq_gammaSpec`.
-/

public section

namespace Papers.arxiv_1904_02706

/-! ### 1. Step Maps, Solution Predicate, and Canonical Iteration -/

/-- Single discrete-time update for `y₁`: `α * y₁ ^ 2`. -/
def y₁Step (α y₁ : ℂ) : ℂ := α * y₁ ^ 2

/-- Definitional unfolding of `y₁Step`. -/
theorem y₁Step_def (α y₁ : ℂ) : y₁Step α y₁ = α * y₁ ^ 2 := by
  unfold y₁Step
  rfl

/-- Single discrete-time update for `y₂`: `β ^ 2 * y₁ ^ 2 * y₂ + γ * y₁ ^ 4`. -/
def y₂Step (β γ y₁ y₂ : ℂ) : ℂ := β ^ 2 * y₁ ^ 2 * y₂ + γ * y₁ ^ 4

/-- Definitional unfolding of `y₂Step`. -/
theorem y₂Step_def (β γ y₁ y₂ : ℂ) :
    y₂Step β γ y₁ y₂ = β ^ 2 * y₁ ^ 2 * y₂ + γ * y₁ ^ 4 := by
  unfold y₂Step
  rfl

/-- Joint discrete-time step map on `ℂ × ℂ` for `(y₁, y₂)`. -/
def auxStep (α β γ : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (y₁Step α p.1, y₂Step β γ p.1 p.2)

/-- Definitional unfolding of `auxStep`. -/
theorem auxStep_def (α β γ : ℂ) (p : ℂ × ℂ) :
    auxStep α β γ p = (y₁Step α p.1, y₂Step β γ p.1 p.2) := by
  unfold auxStep
  rfl

/-- Canonical iterated trajectory of `(y₁, y₂)` from initial state `(y₁₀, y₂₀)`. -/
def auxSolution (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) : ℂ × ℂ :=
  (auxStep α β γ)^[ℓ] (y₁₀, y₂₀)

/-- Definitional unfolding of `auxSolution`. -/
theorem auxSolution_def (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) :
    auxSolution α β γ y₁₀ y₂₀ ℓ = (auxStep α β γ)^[ℓ] (y₁₀, y₂₀) := by
  unfold auxSolution
  rfl

@[simp]
theorem auxSolution_zero (α β γ y₁₀ y₂₀ : ℂ) :
    auxSolution α β γ y₁₀ y₂₀ 0 = (y₁₀, y₂₀) := by
  rw [auxSolution_def, Function.iterate_zero, id_eq]

@[simp]
theorem auxSolution_succ (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) :
    auxSolution α β γ y₁₀ y₂₀ (ℓ + 1) =
      auxStep α β γ (auxSolution α β γ y₁₀ y₂₀ ℓ) := by
  rw [auxSolution_def, Function.iterate_succ_apply', auxSolution_def]

/-- Predicate asserting that `(y₁, y₂)` satisfies the auxiliary discrete-time system. -/
def IsAuxSystemSolution (α β γ : ℂ) (y₁ y₂ : ℕ → ℂ) : Prop :=
  (∀ ℓ, y₁ (ℓ + 1) = y₁Step α (y₁ ℓ)) ∧ (∀ ℓ, y₂ (ℓ + 1) = y₂Step β γ (y₁ ℓ) (y₂ ℓ))

/-- Characterization of `IsAuxSystemSolution`. -/
@[simp]
theorem isAuxSystemSolution_iff (α β γ : ℂ) (y₁ y₂ : ℕ → ℂ) :
    IsAuxSystemSolution α β γ y₁ y₂ ↔
      (∀ ℓ, y₁ (ℓ + 1) = y₁Step α (y₁ ℓ)) ∧
        (∀ ℓ, y₂ (ℓ + 1) = y₂Step β γ (y₁ ℓ) (y₂ ℓ)) := by
  unfold IsAuxSystemSolution
  rfl

/-- The canonical iterated trajectory `auxSolution` satisfies `IsAuxSystemSolution`. -/
theorem auxSolution_isAuxSystemSolution (α β γ y₁₀ y₂₀ : ℂ) :
    IsAuxSystemSolution α β γ
      (fun ℓ ↦ (auxSolution α β γ y₁₀ y₂₀ ℓ).1)
      (fun ℓ ↦ (auxSolution α β γ y₁₀ y₂₀ ℓ).2) := by
  rw [isAuxSystemSolution_iff]
  constructor <;> intro ℓ <;> simp [auxStep_def]

/-- Uniqueness of the initial-value problem for the auxiliary system. -/
theorem eq_auxSolution_of_isAuxSystemSolution {α β γ : ℂ} {y₁ y₂ : ℕ → ℂ}
    (hsol : IsAuxSystemSolution α β γ y₁ y₂) (ℓ : ℕ) :
    (y₁ ℓ, y₂ ℓ) = auxSolution α β γ (y₁ 0) (y₂ 0) ℓ := by
  rw [isAuxSystemSolution_iff] at hsol
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [auxSolution_succ, ← ih, auxStep_def, hsol.1 k, hsol.2 k]

/-! ### 2. Closed-Form Expressions and Explicit Solution for `y₁` -/

/-- Closed-form solution for `y₁(ℓ)`: `α⁻¹ * (α * y₁₀) ^ (2 ^ ℓ)`. -/
noncomputable def y₁Explicit (α y₁₀ : ℂ) (ℓ : ℕ) : ℂ :=
  α⁻¹ * (α * y₁₀) ^ (2 ^ ℓ)

/-- Definitional unfolding of `y₁Explicit`. -/
theorem y₁Explicit_def (α y₁₀ : ℂ) (ℓ : ℕ) :
    y₁Explicit α y₁₀ ℓ = α⁻¹ * (α * y₁₀) ^ (2 ^ ℓ) := by
  unfold y₁Explicit
  rfl

/-- Closed-form solution for `y₂(ℓ)` in the generic regime (`α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`). -/
noncomputable def y₂Explicit (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) : ℂ :=
  (β / α) ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) *
    (y₂₀ + γ * (α * β)⁻¹ ^ 2 * (((α / β) ^ (2 * ℓ) - 1) / ((α / β) ^ 2 - 1)) *
      (α * y₁₀) ^ 2)

/-- Definitional unfolding of `y₂Explicit`. -/
theorem y₂Explicit_def (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) :
    y₂Explicit α β γ y₁₀ y₂₀ ℓ =
      (β / α) ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) *
        (y₂₀ + γ * (α * β)⁻¹ ^ 2 * (((α / β) ^ (2 * ℓ) - 1) / ((α / β) ^ 2 - 1)) *
          (α * y₁₀) ^ 2) := by
  unfold y₂Explicit
  rfl

/-- Closed-form solution for `y₂(ℓ)` in the resonant regime `α ^ 2 = β ^ 2` (`α ≠ 0`). -/
noncomputable def y₂ExplicitResonant (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) : ℂ :=
  (β / α) ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) *
    (y₂₀ + (ℓ : ℂ) * γ * α⁻¹ ^ 4 * (α * y₁₀) ^ 2)

/-- Definitional unfolding of `y₂ExplicitResonant`. -/
theorem y₂ExplicitResonant_def (α β γ y₁₀ y₂₀ : ℂ) (ℓ : ℕ) :
    y₂ExplicitResonant α β γ y₁₀ y₂₀ ℓ =
      (β / α) ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) *
        (y₂₀ + (ℓ : ℂ) * γ * α⁻¹ ^ 4 * (α * y₁₀) ^ 2) := by
  unfold y₂ExplicitResonant
  rfl

/-- Unified closed-form solution for `y₂(ℓ)` when `γ = (α ^ 2 - β ^ 2) / 4` and `α ≠ 0`, valid
for every `β : ℂ` (including `β = 0` and `α ^ 2 = β ^ 2`). -/
noncomputable def y₂ExplicitGammaSpec (α β y₁₀ y₂₀ : ℂ) (ℓ : ℕ) : ℂ :=
  (β / α) ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) * y₂₀ +
    (1 - (β / α) ^ (2 * ℓ)) * (4 * α ^ 2)⁻¹ * (α * y₁₀) ^ (2 ^ (ℓ + 1))

/-- Definitional unfolding of `y₂ExplicitGammaSpec`. -/
theorem y₂ExplicitGammaSpec_def (α β y₁₀ y₂₀ : ℂ) (ℓ : ℕ) :
    y₂ExplicitGammaSpec α β y₁₀ y₂₀ ℓ =
      (β / α) ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) * y₂₀ +
        (1 - (β / α) ^ (2 * ℓ)) * (4 * α ^ 2)⁻¹ * (α * y₁₀) ^ (2 ^ (ℓ + 1)) := by
  unfold y₂ExplicitGammaSpec
  rfl

/-- When `α ≠ 0`, `y₁(ℓ + 1) = α * y₁(ℓ)^2` has the explicit solution
`y₁(ℓ) = α⁻¹ * (α * y₁ 0) ^ (2 ^ ℓ)`. -/
theorem y₁_eq_explicit {α : ℂ} (hα : α ≠ 0) {y₁ : ℕ → ℂ}
    (hy₁ : ∀ ℓ, y₁ (ℓ + 1) = y₁Step α (y₁ ℓ)) (ℓ : ℕ) :
    y₁ ℓ = y₁Explicit α (y₁ 0) ℓ := by
  induction ℓ with
  | zero =>
    rw [y₁Explicit_def]
    simp only [pow_zero, pow_one]
    field_simp [hα]
  | succ k ih =>
    rw [hy₁ k, ih, y₁Step_def, y₁Explicit_def, y₁Explicit_def]
    have hsq : (α⁻¹ * (α * y₁ 0) ^ (2 ^ k)) ^ 2 =
        α⁻¹ ^ 2 * (α * y₁ 0) ^ (2 ^ (k + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_succ]
    rw [hsq]
    field_simp [hα]

/-- When `α = 0`, `y₁(ℓ) = 0` for every `ℓ ≥ 1`. -/
theorem y₁_eq_zero_of_alpha_zero {y₁ : ℕ → ℂ}
    (hy₁ : ∀ ℓ, y₁ (ℓ + 1) = y₁Step 0 (y₁ ℓ)) (ℓ : ℕ) :
    y₁ (ℓ + 1) = 0 := by
  rw [hy₁ ℓ, y₁Step_def, zero_mul]

/-- If `α ≠ 0` and `y₁₀ ≠ 0`, then `y₁Explicit α y₁₀ ℓ ≠ 0` for all `ℓ`. -/
theorem y₁Explicit_ne_zero {α y₁₀ : ℂ} (hα : α ≠ 0) (hy : y₁₀ ≠ 0) (ℓ : ℕ) :
    y₁Explicit α y₁₀ ℓ ≠ 0 := by
  rw [y₁Explicit_def]
  exact mul_ne_zero (inv_ne_zero hα) (pow_ne_zero _ (mul_ne_zero hα hy))

/-- Non-vanishing of `y₁ ℓ` along a solution when `α ≠ 0` and `y₁ 0 ≠ 0`. -/
theorem y₁_ne_zero {α : ℂ} (hα : α ≠ 0) {y₁ : ℕ → ℂ}
    (hy₁ : ∀ ℓ, y₁ (ℓ + 1) = y₁Step α (y₁ ℓ)) (hy₀ : y₁ 0 ≠ 0) (ℓ : ℕ) :
    y₁ ℓ ≠ 0 := by
  rw [y₁_eq_explicit hα hy₁ ℓ]
  exact y₁Explicit_ne_zero hα hy₀ ℓ

/-! ### 3. Rescaled Sequence `Y(ℓ)` and Forcing Term `F(ℓ)` -/

/-- Auxiliary rescaled variable
`Y(ℓ) = (β ^ (2 * ℓ) * ∏ s < ℓ, (y₁ s) ^ 2)⁻¹ * y₂ ℓ`. -/
noncomputable def auxY (β : ℂ) (y₁ y₂ : ℕ → ℂ) (ℓ : ℕ) : ℂ :=
  (β ^ (2 * ℓ) * ∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2)⁻¹ * y₂ ℓ

/-- Definitional unfolding of `auxY`. -/
theorem auxY_def (β : ℂ) (y₁ y₂ : ℕ → ℂ) (ℓ : ℕ) :
    auxY β y₁ y₂ ℓ =
      (β ^ (2 * ℓ) * ∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2)⁻¹ * y₂ ℓ := by
  unfold auxY
  rfl

/-- Auxiliary forcing sequence
`F(ℓ) = γ * (y₁ ℓ) ^ 4 * β⁻¹ ^ (2 * (ℓ + 1)) * (∏ s ≤ ℓ, (y₁ s) ^ 2)⁻¹`. -/
noncomputable def auxF (β γ : ℂ) (y₁ : ℕ → ℂ) (ℓ : ℕ) : ℂ :=
  γ * (y₁ ℓ) ^ 4 * β⁻¹ ^ (2 * (ℓ + 1)) *
    (∏ s ∈ Finset.range (ℓ + 1), (y₁ s) ^ 2)⁻¹

/-- Definitional unfolding of `auxF`. -/
theorem auxF_def (β γ : ℂ) (y₁ : ℕ → ℂ) (ℓ : ℕ) :
    auxF β γ y₁ ℓ =
      γ * (y₁ ℓ) ^ 4 * β⁻¹ ^ (2 * (ℓ + 1)) *
        (∏ s ∈ Finset.range (ℓ + 1), (y₁ s) ^ 2)⁻¹ := by
  unfold auxF
  rfl

/-- Recovering `y₂(ℓ)` from the auxiliary variable `Y(ℓ)`. -/
theorem y₂_eq_prod_mul_auxY {β : ℂ} (hβ : β ≠ 0) {y₁ : ℕ → ℂ} (y₂ : ℕ → ℂ) {ℓ : ℕ}
    (hy₁ : ∀ s < ℓ, y₁ s ≠ 0) :
    y₂ ℓ = (β ^ (2 * ℓ) * ∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) * auxY β y₁ y₂ ℓ := by
  have hprod_ne : (β ^ (2 * ℓ) * ∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hβ) ?_
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact pow_ne_zero 2 (hy₁ s (Finset.mem_range.mp hs))
  rw [auxY_def, ← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]

/-- Initial condition `Y(0) = y₂(0)`. -/
@[simp]
theorem auxY_zero (β : ℂ) (y₁ y₂ : ℕ → ℂ) : auxY β y₁ y₂ 0 = y₂ 0 := by
  simp [auxY_def]

/-- First-order additive recurrence `Y(ℓ + 1) = Y(ℓ) + F(ℓ)`. -/
theorem auxY_succ {β γ : ℂ} (hβ : β ≠ 0) {y₁ y₂ : ℕ → ℂ} {ℓ : ℕ}
    (hy₁ : ∀ s ≤ ℓ, y₁ s ≠ 0) (hy₂ : y₂ (ℓ + 1) = y₂Step β γ (y₁ ℓ) (y₂ ℓ)) :
    auxY β y₁ y₂ (ℓ + 1) = auxY β y₁ y₂ ℓ + auxF β γ y₁ ℓ := by
  have hP0 : (∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact pow_ne_zero 2 (hy₁ s (Nat.le_of_lt (Finset.mem_range.mp hs)))
  have hyl : y₁ ℓ ≠ 0 := hy₁ ℓ le_rfl
  rw [auxY_def, auxY_def, auxF_def, hy₂, y₂Step_def]
  have hrange :
      (∏ s ∈ Finset.range (ℓ + 1), (y₁ s) ^ 2) =
        (∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) * (y₁ ℓ) ^ 2 := Finset.prod_range_succ _ _
  have hpow : β ^ (2 * (ℓ + 1)) = β ^ (2 * ℓ) * β ^ 2 := by
    rw [mul_add, mul_one, pow_add]
  have hpow_inv : β⁻¹ ^ (2 * (ℓ + 1)) = (β ^ (2 * (ℓ + 1)))⁻¹ := by
    rw [inv_pow]
  rw [hrange, hpow, hpow_inv]
  have hβpow : β ^ (2 * ℓ) ≠ 0 := pow_ne_zero _ hβ
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  field_simp [hβpow, hβ2, hP0, hyl]
  ring

private lemma two_le_two_pow_succ (ℓ : ℕ) : 2 ≤ 2 ^ (ℓ + 1) := by
  have h : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by decide)
  rw [pow_succ']
  omega

/-- Closed-form product of squares `∏ s < ℓ, (y₁Explicit α y₁₀ s) ^ 2`. -/
theorem prod_sq_y₁Explicit (α y₁₀ : ℂ) (ℓ : ℕ) :
    (∏ s ∈ Finset.range ℓ, (y₁Explicit α y₁₀ s) ^ 2) =
      α⁻¹ ^ (2 * ℓ) * (α * y₁₀) ^ (2 ^ (ℓ + 1) - 2) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, y₁Explicit_def]
    have h2 : 2 ≤ 2 ^ (k + 1) := two_le_two_pow_succ k
    have hexp : (2 ^ (k + 1) - 2) + 2 ^ (k + 1) = 2 ^ (k + 2) - 2 := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ']
      omega
    have hsq : (α⁻¹ * (α * y₁₀) ^ (2 ^ k)) ^ 2 = α⁻¹ ^ 2 * (α * y₁₀) ^ (2 ^ (k + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_succ]
    rw [hsq]
    calc
      α⁻¹ ^ (2 * k) * (α * y₁₀) ^ (2 ^ (k + 1) - 2) *
          (α⁻¹ ^ 2 * (α * y₁₀) ^ (2 ^ (k + 1)))
        = (α⁻¹ ^ (2 * k) * α⁻¹ ^ 2) *
            ((α * y₁₀) ^ (2 ^ (k + 1) - 2) * (α * y₁₀) ^ (2 ^ (k + 1))) := by ring
      _ = α⁻¹ ^ (2 * (k + 1)) * (α * y₁₀) ^ (2 ^ (k + 2) - 2) := by
          rw [← pow_add, ← pow_add, hexp, show 2 * k + 2 = 2 * (k + 1) by ring]

/-- Explicit formula for `auxF`:
`F(ℓ) = γ * α⁻¹ ^ 4 * (α / β) ^ (2 * (ℓ + 1)) * (α * y₁ 0) ^ 2`. -/
theorem auxF_eq_explicit {α : ℂ} (hα : α ≠ 0) (β γ : ℂ) {y₁ : ℕ → ℂ}
    (hy₁ : ∀ ℓ, y₁ (ℓ + 1) = y₁Step α (y₁ ℓ)) (hy₀ : y₁ 0 ≠ 0) (ℓ : ℕ) :
    auxF β γ y₁ ℓ =
      γ * α⁻¹ ^ 4 * (α / β) ^ (2 * (ℓ + 1)) * (α * y₁ 0) ^ 2 := by
  have hy_eq : ∀ s, y₁ s = y₁Explicit α (y₁ 0) s := y₁_eq_explicit hα hy₁
  rw [auxF_def, hy_eq ℓ]
  have hprod :
      (∏ s ∈ Finset.range (ℓ + 1), (y₁ s) ^ 2) =
        α⁻¹ ^ (2 * (ℓ + 1)) * (α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2) := by
    have hcongr :
        (∏ s ∈ Finset.range (ℓ + 1), (y₁ s) ^ 2) =
          ∏ s ∈ Finset.range (ℓ + 1), (y₁Explicit α (y₁ 0) s) ^ 2 := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [hy_eq s]
    rw [hcongr, prod_sq_y₁Explicit α (y₁ 0) (ℓ + 1)]
  rw [hprod, y₁Explicit_def]
  have h4 : (α⁻¹ * (α * y₁ 0) ^ (2 ^ ℓ)) ^ 4 =
      α⁻¹ ^ 4 * (α * y₁ 0) ^ (2 ^ (ℓ + 2)) := by
    rw [mul_pow, ← pow_mul, show 2 ^ ℓ * 4 = 2 ^ (ℓ + 2) by rw [pow_add]; ring]
  have h2 : 2 ≤ 2 ^ (ℓ + 2) := two_le_two_pow_succ (ℓ + 1)
  have hexp : (α * y₁ 0) ^ (2 ^ (ℓ + 2)) =
      (α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2) * (α * y₁ 0) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  rw [h4, hexp, mul_inv]
  have hu : (α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hα hy₀)
  have hα_inv : (α⁻¹ ^ (2 * (ℓ + 1)))⁻¹ = α ^ (2 * (ℓ + 1)) := by
    rw [inv_pow, inv_inv]
  have hdiv : (α / β) ^ (2 * (ℓ + 1)) = α ^ (2 * (ℓ + 1)) * β⁻¹ ^ (2 * (ℓ + 1)) := by
    rw [div_eq_mul_inv, mul_pow]
  rw [hα_inv, hdiv]
  calc
    γ * (α⁻¹ ^ 4 * ((α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2) * (α * y₁ 0) ^ 2)) *
        β⁻¹ ^ (2 * (ℓ + 1)) * (α ^ (2 * (ℓ + 1)) * ((α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2))⁻¹)
      = γ * α⁻¹ ^ 4 * (α ^ (2 * (ℓ + 1)) * β⁻¹ ^ (2 * (ℓ + 1))) * (α * y₁ 0) ^ 2 *
          ((α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2) * ((α * y₁ 0) ^ (2 ^ (ℓ + 2) - 2))⁻¹) := by ring
    _ = γ * α⁻¹ ^ 4 * (α ^ (2 * (ℓ + 1)) * β⁻¹ ^ (2 * (ℓ + 1))) * (α * y₁ 0) ^ 2 := by
          rw [mul_inv_cancel₀ hu, mul_one]

/-- Summation form `Y(ℓ) = y₂ 0 + ∑ s < ℓ, F(s)`. -/
theorem auxY_eq_sum {α β γ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {y₁ y₂ : ℕ → ℂ}
    (hsol : IsAuxSystemSolution α β γ y₁ y₂) (hy₀ : y₁ 0 ≠ 0) (ℓ : ℕ) :
    auxY β y₁ y₂ ℓ = y₂ 0 + ∑ s ∈ Finset.range ℓ, auxF β γ y₁ s := by
  rw [isAuxSystemSolution_iff] at hsol
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    exact auxY_succ hβ (fun s _ ↦ y₁_ne_zero hα hsol.1 hy₀ s) (hsol.2 k)

/-- Explicit formula for `auxY` when `α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`, and `y₁ 0 ≠ 0`. -/
theorem auxY_eq_explicit {α β γ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α ^ 2 ≠ β ^ 2)
    {y₁ y₂ : ℕ → ℂ} (hsol : IsAuxSystemSolution α β γ y₁ y₂) (hy₀ : y₁ 0 ≠ 0) (ℓ : ℕ) :
    auxY β y₁ y₂ ℓ =
      y₂ 0 + γ * (α * β)⁻¹ ^ 2 * (((α / β) ^ (2 * ℓ) - 1) / ((α / β) ^ 2 - 1)) *
        (α * y₁ 0) ^ 2 := by
  rw [auxY_eq_sum hα hβ hsol hy₀ ℓ]
  rw [isAuxSystemSolution_iff] at hsol
  have hsum :
      (∑ s ∈ Finset.range ℓ, auxF β γ y₁ s) =
        γ * α⁻¹ ^ 4 * (α * y₁ 0) ^ 2 * (α / β) ^ 2 *
          ∑ s ∈ Finset.range ℓ, ((α / β) ^ 2) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [auxF_eq_explicit hα β γ hsol.1 hy₀ s]
    have hpow : (α / β) ^ (2 * (s + 1)) = (α / β) ^ 2 * ((α / β) ^ 2) ^ s := by
      rw [← pow_mul, mul_add, mul_one, add_comm, pow_add]
    rw [hpow]
    ring
  have hr_ne : (α / β) ^ 2 ≠ 1 := by
    intro hr
    apply hab
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hβ)] at hr
    exact hr
  rw [hsum, geom_sum_eq hr_ne, ← pow_mul]
  have hsub : (α / β) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  rw [show 2 * ℓ = ℓ * 2 by ring]
  field_simp [hα, hβ, hsub]

/-! ### 4. Complete Closed-Form Theorems for `y₂` -/

/-- **Closed-form solution for `y₂` in the generic non-resonant regime**: under `α ≠ 0`, `β ≠ 0`,
and `α ^ 2 ≠ β ^ 2`, any solution `(y₁, y₂)` of the auxiliary system satisfies
`y₂ ℓ = y₂Explicit α β γ (y₁ 0) (y₂ 0) ℓ` for all `ℓ : ℕ` and every initial value `y₁ 0 : ℂ`. -/
theorem y₂_eq_explicit {α β γ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α ^ 2 ≠ β ^ 2)
    {y₁ y₂ : ℕ → ℂ} (hsol : IsAuxSystemSolution α β γ y₁ y₂) (ℓ : ℕ) :
    y₂ ℓ = y₂Explicit α β γ (y₁ 0) (y₂ 0) ℓ := by
  by_cases hy₀ : y₁ 0 = 0
  · rw [isAuxSystemSolution_iff] at hsol
    cases ℓ with
    | zero =>
      simp [y₂Explicit_def, hy₀]
    | succ k =>
      have hy₁_zero : ∀ m, y₁ m = 0 := by
        intro m
        rw [y₁_eq_explicit hα hsol.1 m, y₁Explicit_def, hy₀, mul_zero,
          zero_pow (pow_ne_zero m (by decide)), mul_zero]
      have hy₂_succ : y₂ (k + 1) = 0 := by
        rw [hsol.2 k, y₂Step_def, hy₁_zero k]
        simp
      have hexp_ne : 2 ^ (k + 2) - 2 ≠ 0 := by
        have h : 4 ≤ 2 ^ (k + 2) := by
          have := Nat.one_le_pow k 2 (by decide)
          rw [pow_add]
          nlinarith
        omega
      rw [hy₂_succ, y₂Explicit_def, hy₀, mul_zero, zero_pow hexp_ne, mul_zero, zero_mul]
  · have hsol' := (isAuxSystemSolution_iff α β γ y₁ y₂).mp hsol
    rw [y₂_eq_prod_mul_auxY hβ y₂ (fun s _ ↦ y₁_ne_zero hα hsol'.1 hy₀ s)]
    have hprod :
        (∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) =
          α⁻¹ ^ (2 * ℓ) * (α * y₁ 0) ^ (2 ^ (ℓ + 1) - 2) := by
      have hcongr : (∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) =
          ∏ s ∈ Finset.range ℓ, (y₁Explicit α (y₁ 0) s) ^ 2 := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [y₁_eq_explicit hα hsol'.1 s]
      rw [hcongr, prod_sq_y₁Explicit α (y₁ 0) ℓ]
    rw [hprod, auxY_eq_explicit hα hβ hab hsol hy₀ ℓ, y₂Explicit_def]
    have hba : β ^ (2 * ℓ) * α⁻¹ ^ (2 * ℓ) = (β / α) ^ (2 * ℓ) := by
      rw [div_pow, inv_pow, div_eq_mul_inv]
    rw [← mul_assoc, hba]

/-- Closed-form solution for `y₂` in the resonant regime `α ^ 2 = β ^ 2` (`α ≠ 0`, `β ≠ 0`). -/
theorem y₂_eq_explicit_resonant {α β γ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α ^ 2 = β ^ 2)
    {y₁ y₂ : ℕ → ℂ} (hsol : IsAuxSystemSolution α β γ y₁ y₂) (ℓ : ℕ) :
    y₂ ℓ = y₂ExplicitResonant α β γ (y₁ 0) (y₂ 0) ℓ := by
  by_cases hy₀ : y₁ 0 = 0
  · rw [isAuxSystemSolution_iff] at hsol
    cases ℓ with
    | zero => simp [y₂ExplicitResonant_def, hy₀]
    | succ k =>
      have hy₁_zero : ∀ m, y₁ m = 0 := by
        intro m
        rw [y₁_eq_explicit hα hsol.1 m, y₁Explicit_def, hy₀, mul_zero,
          zero_pow (pow_ne_zero m (by decide)), mul_zero]
      have hy₂_succ : y₂ (k + 1) = 0 := by
        rw [hsol.2 k, y₂Step_def, hy₁_zero k]
        simp
      have hexp_ne : 2 ^ (k + 2) - 2 ≠ 0 := by
        have h : 4 ≤ 2 ^ (k + 2) := by
          have := Nat.one_le_pow k 2 (by decide)
          rw [pow_add]
          nlinarith
        omega
      rw [hy₂_succ, y₂ExplicitResonant_def, hy₀, mul_zero, zero_pow hexp_ne, mul_zero, zero_mul]
  · have hsol' := (isAuxSystemSolution_iff α β γ y₁ y₂).mp hsol
    rw [y₂_eq_prod_mul_auxY hβ y₂ (fun s _ ↦ y₁_ne_zero hα hsol'.1 hy₀ s)]
    have hprod :
        (∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) =
          α⁻¹ ^ (2 * ℓ) * (α * y₁ 0) ^ (2 ^ (ℓ + 1) - 2) := by
      have hcongr : (∏ s ∈ Finset.range ℓ, (y₁ s) ^ 2) =
          ∏ s ∈ Finset.range ℓ, (y₁Explicit α (y₁ 0) s) ^ 2 := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [y₁_eq_explicit hα hsol'.1 s]
      rw [hcongr, prod_sq_y₁Explicit α (y₁ 0) ℓ]
    have hF_const : ∀ s, auxF β γ y₁ s = γ * α⁻¹ ^ 4 * (α * y₁ 0) ^ 2 := by
      intro s
      rw [auxF_eq_explicit hα β γ hsol'.1 hy₀ s]
      have hr : (α / β) ^ 2 = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hβ)]
        exact hab
      have hpow : (α / β) ^ (2 * (s + 1)) = 1 := by
        rw [pow_mul, hr, one_pow]
      rw [hpow, mul_one]
    have hsum : auxY β y₁ y₂ ℓ = y₂ 0 + (ℓ : ℂ) * γ * α⁻¹ ^ 4 * (α * y₁ 0) ^ 2 := by
      rw [auxY_eq_sum hα hβ hsol hy₀ ℓ]
      simp_rw [hF_const]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hprod, hsum, y₂ExplicitResonant_def]
    have hba : β ^ (2 * ℓ) * α⁻¹ ^ (2 * ℓ) = (β / α) ^ (2 * ℓ) := by
      rw [div_pow, inv_pow, div_eq_mul_inv]
    rw [← mul_assoc, hba]

/-- Closed-form solution for `y₂ (ℓ + 1)` in the degenerate regime `β = 0` (`α ≠ 0`). -/
theorem y₂_eq_explicit_beta_zero {α γ : ℂ} (hα : α ≠ 0) {y₁ y₂ : ℕ → ℂ}
    (hsol : IsAuxSystemSolution α 0 γ y₁ y₂) (ℓ : ℕ) :
    y₂ (ℓ + 1) = γ * α⁻¹ ^ 4 * (α * y₁ 0) ^ (2 ^ (ℓ + 2)) := by
  rw [isAuxSystemSolution_iff] at hsol
  rw [hsol.2 ℓ, y₂Step_def, zero_pow (by decide), zero_mul, zero_mul, zero_add]
  rw [y₁_eq_explicit hα hsol.1 ℓ, y₁Explicit_def, mul_pow, ← pow_mul]
  rw [show 2 ^ ℓ * 4 = 2 ^ (ℓ + 2) by rw [pow_add]; ring]
  ring

/-- Unified explicit solution for `y₂(ℓ)` under the specialization `γ = (α ^ 2 - β ^ 2) / 4`
and `α ≠ 0`, valid for every `β : ℂ` and every initial value `y₁ 0 : ℂ`. -/
theorem y₂_eq_explicit_gamma_spec {α : ℂ} (hα : α ≠ 0) (β : ℂ) {y₁ y₂ : ℕ → ℂ}
    (hsol : IsAuxSystemSolution α β ((α ^ 2 - β ^ 2) / 4) y₁ y₂) (ℓ : ℕ) :
    y₂ ℓ = y₂ExplicitGammaSpec α β (y₁ 0) (y₂ 0) ℓ := by
  rw [isAuxSystemSolution_iff] at hsol
  induction ℓ with
  | zero => simp [y₂ExplicitGammaSpec_def]
  | succ k ih =>
    rw [hsol.2 k, ih, y₂Step_def, y₁_eq_explicit hα hsol.1 k, y₁Explicit_def,
      y₂ExplicitGammaSpec_def, y₂ExplicitGammaSpec_def]
    have h2 : 2 ≤ 2 ^ (k + 1) := two_le_two_pow_succ k
    have hexp1 : 2 ^ (k + 1) + (2 ^ (k + 1) - 2) = 2 ^ (k + 2) - 2 := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ']
      omega
    have hexp2 : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ']
      ring
    have hy1_sq : (α⁻¹ * (α * y₁ 0) ^ (2 ^ k)) ^ 2 =
        α⁻¹ ^ 2 * (α * y₁ 0) ^ (2 ^ (k + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_succ]
    have hy1_four : (α⁻¹ * (α * y₁ 0) ^ (2 ^ k)) ^ 4 =
        α⁻¹ ^ 4 * (α * y₁ 0) ^ (2 ^ (k + 2)) := by
      rw [mul_pow, ← pow_mul, show 2 ^ k * 4 = 2 ^ (k + 2) by rw [pow_add]; ring]
    rw [hy1_sq, hy1_four, show k + 1 + 1 = k + 2 from rfl]
    have hp1 : (α * y₁ 0) ^ (2 ^ (k + 1)) * (α * y₁ 0) ^ (2 ^ (k + 1) - 2) =
        (α * y₁ 0) ^ (2 ^ (k + 2) - 2) := by
      rw [← pow_add, hexp1]
    have hp2 : (α * y₁ 0) ^ (2 ^ (k + 1)) * (α * y₁ 0) ^ (2 ^ (k + 1)) =
        (α * y₁ 0) ^ (2 ^ (k + 2)) := by
      rw [← pow_add, hexp2]
    have hba_succ : (β / α) ^ (2 * (k + 1)) = (β / α) ^ 2 * (β / α) ^ (2 * k) := by
      rw [mul_add, mul_one, add_comm, pow_add]
    have hterm1 :
        β ^ 2 * (α⁻¹ ^ 2 * (α * y₁ 0) ^ (2 ^ (k + 1))) *
            ((β / α) ^ (2 * k) * (α * y₁ 0) ^ (2 ^ (k + 1) - 2) * y₂ 0) =
          (β / α) ^ (2 * (k + 1)) * (α * y₁ 0) ^ (2 ^ (k + 2) - 2) * y₂ 0 := by
      have hb2 : β ^ 2 * α⁻¹ ^ 2 = (β / α) ^ 2 := by
        rw [div_eq_mul_inv, mul_pow]
      calc
        β ^ 2 * (α⁻¹ ^ 2 * (α * y₁ 0) ^ (2 ^ (k + 1))) *
            ((β / α) ^ (2 * k) * (α * y₁ 0) ^ (2 ^ (k + 1) - 2) * y₂ 0)
          = ((β ^ 2 * α⁻¹ ^ 2) * (β / α) ^ (2 * k)) *
              ((α * y₁ 0) ^ (2 ^ (k + 1)) * (α * y₁ 0) ^ (2 ^ (k + 1) - 2)) * y₂ 0 := by ring
        _ = (β / α) ^ (2 * (k + 1)) * (α * y₁ 0) ^ (2 ^ (k + 2) - 2) * y₂ 0 := by
              rw [hb2, ← hba_succ, hp1]
    have hterm2 :
        β ^ 2 * (α⁻¹ ^ 2 * (α * y₁ 0) ^ (2 ^ (k + 1))) *
            ((1 - (β / α) ^ (2 * k)) * (4 * α ^ 2)⁻¹ * (α * y₁ 0) ^ (2 ^ (k + 1))) +
          (α ^ 2 - β ^ 2) / 4 * (α⁻¹ ^ 4 * (α * y₁ 0) ^ (2 ^ (k + 2))) =
          (1 - (β / α) ^ (2 * (k + 1))) * (4 * α ^ 2)⁻¹ * (α * y₁ 0) ^ (2 ^ (k + 2)) := by
      calc
        β ^ 2 * (α⁻¹ ^ 2 * (α * y₁ 0) ^ (2 ^ (k + 1))) *
            ((1 - (β / α) ^ (2 * k)) * (4 * α ^ 2)⁻¹ * (α * y₁ 0) ^ (2 ^ (k + 1))) +
          (α ^ 2 - β ^ 2) / 4 * (α⁻¹ ^ 4 * (α * y₁ 0) ^ (2 ^ (k + 2)))
          = (β ^ 2 * α⁻¹ ^ 2 * (1 - (β / α) ^ (2 * k)) * (4 * α ^ 2)⁻¹) *
              ((α * y₁ 0) ^ (2 ^ (k + 1)) * (α * y₁ 0) ^ (2 ^ (k + 1))) +
            ((α ^ 2 - β ^ 2) / 4 * α⁻¹ ^ 4) * (α * y₁ 0) ^ (2 ^ (k + 2)) := by ring
        _ = (β ^ 2 * α⁻¹ ^ 2 * (1 - (β / α) ^ (2 * k)) * (4 * α ^ 2)⁻¹ +
              (α ^ 2 - β ^ 2) / 4 * α⁻¹ ^ 4) * (α * y₁ 0) ^ (2 ^ (k + 2)) := by
                rw [hp2]; ring
        _ = (1 - (β / α) ^ (2 * (k + 1))) * (4 * α ^ 2)⁻¹ * (α * y₁ 0) ^ (2 ^ (k + 2)) := by
              rw [hba_succ, div_pow]
              field_simp [hα]
              ring
    rw [mul_add, add_assoc, hterm1, hterm2]

/-- Agreement between `y₂Explicit` and `y₂ExplicitGammaSpec` under `α ≠ 0`, `β ≠ 0`,
`α ^ 2 ≠ β ^ 2`, and `γ = (α ^ 2 - β ^ 2) / 4`. -/
theorem y₂Explicit_eq_gammaSpec {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α ^ 2 ≠ β ^ 2)
    (y₁₀ y₂₀ : ℂ) (ℓ : ℕ) :
    y₂Explicit α β ((α ^ 2 - β ^ 2) / 4) y₁₀ y₂₀ ℓ =
      y₂ExplicitGammaSpec α β y₁₀ y₂₀ ℓ := by
  have hsol := auxSolution_isAuxSystemSolution α β ((α ^ 2 - β ^ 2) / 4) y₁₀ y₂₀
  have h1 := y₂_eq_explicit hα hβ hab hsol ℓ
  have h2 := y₂_eq_explicit_gamma_spec hα β hsol ℓ
  simpa using h1.symm.trans h2

end Papers.arxiv_1904_02706
