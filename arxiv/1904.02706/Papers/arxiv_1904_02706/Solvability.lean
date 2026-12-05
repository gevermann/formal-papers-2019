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

public import Papers.arxiv_1904_02706.AuxiliarySystem
public import Papers.arxiv_1904_02706.PolynomialIdentity
public import Papers.arxiv_1904_02706.QuadraticSystem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Algebraic Solvability of the Coupled Discrete-Time Systems

This module combines the Vieta root–coefficient identities (`PolynomialIdentity`), the Appendix A
closed-form auxiliary solutions (`AuxiliarySystem`), and the coupled quadratic, linearly
transformed, and shifted discrete-time systems (`QuadraticSystem`) to prove the main algebraic
solvability theorems of Calogero and Payandeh (`arXiv:1904.02706v1`):

1. **Three-step Vieta algebraic solvability of `(x₁, x₂)`**:
   * Every trajectory `x : ℕ → Fin 2 → ℂ` evolving via `x (ℓ + 1) = xStep α β (x ℓ)` has Vieta
     symmetric functions `y₁(ℓ) = -(x₁(ℓ) + x₂(ℓ))` and `y₂(ℓ) = x₁(ℓ) x₂(ℓ)` evolving via the
     solvable auxiliary system `IsAuxSystemSolution α β ((α ^ 2 - β ^ 2) / 4) y₁ y₂`, hence given
     explicitly by `y₁Explicit` and `y₂Explicit` / `y₂ExplicitGammaSpec`, and at every step `ℓ`
     the monic quadratic `X ^ 2 + C (y₁ ℓ) * X + C (y₂ ℓ)` factors as
     `(X - C (x ℓ 0)) * (X - C (x ℓ 1))`.
   * Moreover, the branch-resolved difference `x ℓ 0 - x ℓ 1` satisfies a closed-form algebraic
     formula for `ℓ ≥ 1`, yielding a single-valued explicit closed-form trajectory `xExplicit`
     agreeing identically with `(xStep α β)^[ℓ] x₀` for all `ℓ : ℕ`, together with explicit
     quadratic root splitting over `ℂ`.
2. **Explicit algebraic solvability of the 6-parameter system `z (ℓ + 1) = zStep A α β (z ℓ)`**:
   closed-form solution `zExplicit A α β z₀ ℓ = A *ᵥ xExplicit α β (A⁻¹ *ᵥ z₀) ℓ` and quadratic
   polynomial factorization for the underlying Vieta variables when `A.det ≠ 0` and `α ≠ 0`.
3. **Explicit algebraic solvability of the non-autonomous shifted system `w (ℓ + 1) = wStep ...`**:
   closed-form solution `wExplicit A α β f w₀ ℓ = zExplicit A α β (w₀ + f 0) ℓ - f ℓ`.
4. **Joint non-vacuity and intended-domain witnesses**: concrete non-real complex parameters
   `(α, β, A, f, z₀, w₀)` with `A.det ≠ 0`, `α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`, and non-collinear
   initial data simultaneously inhabiting all hypotheses of the main theorems.

## Main declarations

* `Papers.arxiv_1904_02706.xTrajectory_vieta_isAuxSystemSolution`,
  `Papers.arxiv_1904_02706.xTrajectory_quadratic_factorization`,
  `Papers.arxiv_1904_02706.xTrajectory_quadratic_factorization_generic`: Vieta polynomial
  solvability of the `x`-system.
* `Papers.arxiv_1904_02706.xExplicit`, `Papers.arxiv_1904_02706.xTrajectory_eq_xExplicit`:
  branch-resolved closed-form algebraic solution for `x(ℓ)`.
* `Papers.arxiv_1904_02706.zExplicit`, `Papers.arxiv_1904_02706.zTrajectory_eq_zExplicit`,
  `Papers.arxiv_1904_02706.zTrajectory_vieta_solvable`: closed-form and Vieta solvability of the
  6-parameter system, Eq. (7).
* `Papers.arxiv_1904_02706.wExplicit`, `Papers.arxiv_1904_02706.wTrajectory_eq_wExplicit`:
  closed-form algebraic solution of the shifted system, Eq. (16b).
* `Papers.arxiv_1904_02706.exists_nondegenerate_complex_solvable_system`: joint non-vacuity
  witness on non-real complex data.

## Source correspondence

In `main.tex` (`arXiv:1904.02706v1`):

* Remark 1-1 & 3-step solvability scheme (Section 1.1, Remark 2-1, Eqs. (1a)–(1b), (10),
  (11a)–(11c); lines 119–122, 159–180, 351–387): `xTrajectory_satisfies_general_quadratic`,
  `xTrajectory_vieta_isAuxSystemSolution`, `xTrajectory_quadratic_factorization`,
  `xTrajectory_quadratic_factorization_generic`, `xTrajectory_exists_quadratic_roots`.
* Section 2 main solvable systems, Eqs. (6)–(7), (13a)–(13c), (14a)–(14c), (15a)–(15c)
  (lines 314–330, 405–478): `xExplicit`, `xTrajectory_eq_xExplicit`, `zExplicit`,
  `zTrajectory_eq_zExplicit`, `zTrajectory_vieta_solvable`.
* Section 3 shifted solvable system, Eqs. (16a)–(16b) (lines 508–526): `wExplicit`,
  `wTrajectory_eq_wExplicit`.

## Formalization notes

See `QuadraticSystem.lean` and `README.md#formalization-notes` regarding the sign of `a₂^(n)` in
Eq. (13c).
-/

public section

namespace Papers.arxiv_1904_02706

open Matrix Polynomial

/-! ### 1. Three-Step Vieta Solvability and Closed-Form Trajectory of the `x`-System -/

/-- Canonical iterated trajectory of `xStep α β` from initial state `x₀ : Fin 2 → ℂ`. -/
noncomputable def xOrbit (α β : ℂ) (x₀ : Fin 2 → ℂ) (ℓ : ℕ) : Fin 2 → ℂ :=
  (xStep α β)^[ℓ] x₀

/-- Definitional unfolding of `xOrbit`. -/
theorem xOrbit_def (α β : ℂ) (x₀ : Fin 2 → ℂ) (ℓ : ℕ) :
    xOrbit α β x₀ ℓ = (xStep α β)^[ℓ] x₀ := by
  unfold xOrbit
  rfl

@[simp]
theorem xOrbit_zero (α β : ℂ) (x₀ : Fin 2 → ℂ) : xOrbit α β x₀ 0 = x₀ := by
  rw [xOrbit_def, Function.iterate_zero, id_eq]

@[simp]
theorem xOrbit_succ (α β : ℂ) (x₀ : Fin 2 → ℂ) (ℓ : ℕ) :
    xOrbit α β x₀ (ℓ + 1) = xStep α β (xOrbit α β x₀ ℓ) := by
  rw [xOrbit_def, Function.iterate_succ_apply', xOrbit_def]

/-- **General Vieta-to-root quadratic evolution equation**: if `y₁ ℓ = -(x ℓ 0 + x ℓ 1)` and
`y₂ ℓ = x ℓ 0 * x ℓ 1` satisfy `IsAuxSystemSolution α β γ y₁ y₂`, then at every discrete time `ℓ`
and root index `n : Fin 2`, `x (ℓ + 1) n` satisfies
`(x (ℓ + 1) n) ^ 2 + α * (x ℓ 0 + x ℓ 1) ^ 2 * x (ℓ + 1) n +`
`(x ℓ 0 + x ℓ 1) ^ 2 * (β ^ 2 * x ℓ 0 * x ℓ 1 + γ * (x ℓ 0 + x ℓ 1) ^ 2) = 0`. -/
theorem xTrajectory_satisfies_general_quadratic {α β γ : ℂ}
    {x : ℕ → Fin 2 → ℂ} {y₁ y₂ : ℕ → ℂ}
    (hy₁ : ∀ ℓ, y₁ ℓ = -(x ℓ 0 + x ℓ 1)) (hy₂ : ∀ ℓ, y₂ ℓ = x ℓ 0 * x ℓ 1)
    (hsol : IsAuxSystemSolution α β γ y₁ y₂) (ℓ : ℕ) (n : Fin 2) :
    (x (ℓ + 1) n) ^ 2 + α * (x ℓ 0 + x ℓ 1) ^ 2 * x (ℓ + 1) n +
      (x ℓ 0 + x ℓ 1) ^ 2 * (β ^ 2 * x ℓ 0 * x ℓ 1 + γ * (x ℓ 0 + x ℓ 1) ^ 2) = 0 := by
  rw [isAuxSystemSolution_iff] at hsol
  have hdiff := discrete_time_two_roots_eq_zero (hy₁ ℓ) (hy₂ ℓ) (hy₁ (ℓ + 1)) (hy₂ (ℓ + 1)) n
  have hroot : (x (ℓ + 1) n) ^ 2 + y₁ (ℓ + 1) * x (ℓ + 1) n + y₂ (ℓ + 1) = 0 := by
    rw [← discrete_time_two_roots_identity (hy₁ ℓ) (hy₂ ℓ)]
    exact hdiff
  have hyNext₁ : y₁ (ℓ + 1) = α * (y₁ ℓ) ^ 2 := by
    rw [hsol.1 ℓ, y₁Step_def]
  have hyNext₂ : y₂ (ℓ + 1) = β ^ 2 * (y₁ ℓ) ^ 2 * y₂ ℓ + γ * (y₁ ℓ) ^ 4 := by
    rw [hsol.2 ℓ, y₂Step_def]
  exact xNext_quadratic_eq (hy₁ ℓ) (hy₂ ℓ) hyNext₁ hyNext₂ hroot

/-- For any trajectory `x` satisfying `x (ℓ + 1) = xStep α β (x ℓ)`, its Vieta symmetric
functions `y₁ ℓ = -(x ℓ 0 + x ℓ 1)` and `y₂ ℓ = x ℓ 0 * x ℓ 1` satisfy the auxiliary system
`IsAuxSystemSolution α β ((α ^ 2 - β ^ 2) / 4) y₁ y₂`. -/
theorem xTrajectory_vieta_isAuxSystemSolution {α β : ℂ} {x : ℕ → Fin 2 → ℂ}
    (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) :
    IsAuxSystemSolution α β ((α ^ 2 - β ^ 2) / 4)
      (fun ℓ ↦ -(x ℓ 0 + x ℓ 1)) (fun ℓ ↦ x ℓ 0 * x ℓ 1) := by
  rw [isAuxSystemSolution_iff]
  constructor
  · intro ℓ
    rw [hx ℓ, y₁Step_def]
    exact xStep_vieta_sum α β (x ℓ)
  · intro ℓ
    rw [hx ℓ, y₂Step_def]
    exact xStep_vieta_mul α β (x ℓ)

private lemma xTrajectory_y₁_eq {α : ℂ} (hα : α ≠ 0) (β : ℂ) {x : ℕ → Fin 2 → ℂ}
    (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) (ℓ : ℕ) :
    -(x ℓ 0 + x ℓ 1) = y₁Explicit α (-(x 0 0 + x 0 1)) ℓ :=
  y₁_eq_explicit (y₁ := fun m ↦ -(x m 0 + x m 1)) hα
    ((isAuxSystemSolution_iff _ _ _ _ _).mp (xTrajectory_vieta_isAuxSystemSolution hx)).1 ℓ

/-- **Vieta polynomial factorization along the `x`-evolution** (valid for all `α ≠ 0` and all
`β : ℂ`): at every discrete time `ℓ`, `x ℓ 0` and `x ℓ 1` are the two roots (counting
multiplicity) of the monic quadratic polynomial whose coefficients are given in closed form by
`y₁Explicit` and `y₂ExplicitGammaSpec` evaluated on the initial Vieta data. -/
theorem xTrajectory_quadratic_factorization {α : ℂ} (hα : α ≠ 0) (β : ℂ)
    {x : ℕ → Fin 2 → ℂ} (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) (ℓ : ℕ) :
    let y₁₀ := -(x 0 0 + x 0 1)
    let y₂₀ := x 0 0 * x 0 1
    (X ^ 2 + C (y₁Explicit α y₁₀ ℓ) * X +
      C (y₂ExplicitGammaSpec α β y₁₀ y₂₀ ℓ) : ℂ[X]) =
      (X - C (x ℓ 0)) * (X - C (x ℓ 1)) := by
  have hy₁ := xTrajectory_y₁_eq hα β hx ℓ
  have hy₂ := y₂_eq_explicit_gamma_spec hα β (xTrajectory_vieta_isAuxSystemSolution hx) ℓ
  exact quadratic_vieta_poly_eq hy₁.symm hy₂.symm

/-- **Vieta polynomial factorization via `y₂Explicit`** in the generic non-resonant regime
(`α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`). -/
theorem xTrajectory_quadratic_factorization_generic {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α ^ 2 ≠ β ^ 2)
    {x : ℕ → Fin 2 → ℂ} (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) (ℓ : ℕ) :
    let y₁₀ := -(x 0 0 + x 0 1)
    let y₂₀ := x 0 0 * x 0 1
    let γ := (α ^ 2 - β ^ 2) / 4
    (X ^ 2 + C (y₁Explicit α y₁₀ ℓ) * X + C (y₂Explicit α β γ y₁₀ y₂₀ ℓ) : ℂ[X]) =
      (X - C (x ℓ 0)) * (X - C (x ℓ 1)) := by
  have hy₁ := xTrajectory_y₁_eq hα β hx ℓ
  have hy₂ := y₂_eq_explicit hα hβ hab (xTrajectory_vieta_isAuxSystemSolution hx) ℓ
  exact quadratic_vieta_poly_eq hy₁.symm hy₂.symm

/-- Quadratic root splitting over `ℂ` along the `x`-trajectory: the closed-form Vieta
coefficients at time `ℓ` factor over `ℂ` with explicit roots `x ℓ 0` and `x ℓ 1`, and the
polynomial's root multiset equals `{x ℓ 0, x ℓ 1}`. -/
theorem xTrajectory_exists_quadratic_roots {α : ℂ} (hα : α ≠ 0) (β : ℂ)
    {x : ℕ → Fin 2 → ℂ} (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) (ℓ : ℕ) :
    let y₁ := y₁Explicit α (-(x 0 0 + x 0 1)) ℓ
    let y₂ := y₂ExplicitGammaSpec α β (-(x 0 0 + x 0 1)) (x 0 0 * x 0 1) ℓ
    (∃ r₁ r₂ : ℂ,
      (∀ r : ℂ, (1 : ℂ) * r ^ 2 + y₁ * r + y₂ = (1 : ℂ) * (r - r₁) * (r - r₂)) ∧
      y₁ = -(1 : ℂ) * (r₁ + r₂) ∧ y₂ = (1 : ℂ) * (r₁ * r₂)) ∧
    (X ^ 2 + C y₁ * X + C y₂ : ℂ[X]).roots = {x ℓ 0, x ℓ 1} := by
  have hy₁ := xTrajectory_y₁_eq hα β hx ℓ
  have hy₂ := y₂_eq_explicit_gamma_spec hα β (xTrajectory_vieta_isAuxSystemSolution hx) ℓ
  refine ⟨⟨x ℓ 0, x ℓ 1, fun r ↦ ?_, ?_, ?_⟩, quadratic_vieta_roots_eq hy₁.symm hy₂.symm⟩
  · rw [← hy₁, ← hy₂]
    ring
  · rw [← hy₁]
    ring
  · rw [← hy₂]
    ring

/-- Exact one-step difference identity:
`xStep α β x 0 - xStep α β x 1 = β * (x 0 - x 1) * (x 0 + x 1)`. -/
theorem xStep_sub_eq (α β : ℂ) (x : Fin 2 → ℂ) :
    xStep α β x 0 - xStep α β x 1 = β * (x 0 - x 1) * (x 0 + x 1) := by
  rw [xStep_def, xStep_def, paperSign_zero, paperSign_one]
  ring

/-- Exact closed-form root-difference along a trajectory of `xStep α β`: for every `k : ℕ` and
`α ≠ 0`, `x (k + 1) 0 - x (k + 1) 1` is given algebraically by the initial data `x 0`. -/
theorem xTrajectory_diff_succ {α : ℂ} (hα : α ≠ 0) (β : ℂ) {x : ℕ → Fin 2 → ℂ}
    (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) (k : ℕ) :
    x (k + 1) 0 - x (k + 1) 1 =
      (-β / α) ^ (k + 1) * (x 0 0 - x 0 1) *
        (-α * (x 0 0 + x 0 1)) ^ (2 ^ (k + 1) - 1) := by
  induction k with
  | zero =>
    rw [hx 0, xStep_sub_eq]
    simp only [zero_add, pow_one, Nat.reduceSub]
    field_simp [hα]
  | succ m ih =>
    rw [hx (m + 1), xStep_sub_eq, ih]
    have hsum_eq : x (m + 1) 0 + x (m + 1) 1 = -y₁Explicit α (-(x 0 0 + x 0 1)) (m + 1) := by
      have hm := xTrajectory_y₁_eq hα β hx (m + 1)
      linear_combination -hm
    rw [hsum_eq, y₁Explicit_def]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    have hexp : (2 ^ (m + 1) - 1) + 2 ^ (m + 1) = 2 ^ (m + 2) - 1 := by
      rw [show m + 2 = (m + 1) + 1 by ring, pow_succ']
      omega
    have hu : α * -(x 0 0 + x 0 1) = -α * (x 0 0 + x 0 1) := by ring
    rw [hu]
    calc
      β * ((-β / α) ^ (m + 1) * (x 0 0 - x 0 1) *
          (-α * (x 0 0 + x 0 1)) ^ (2 ^ (m + 1) - 1)) *
          -(α⁻¹ * (-α * (x 0 0 + x 0 1)) ^ (2 ^ (m + 1)))
        = ((-β / α) ^ (m + 1) * (-β * α⁻¹)) * (x 0 0 - x 0 1) *
            ((-α * (x 0 0 + x 0 1)) ^ (2 ^ (m + 1) - 1) *
              (-α * (x 0 0 + x 0 1)) ^ (2 ^ (m + 1))) := by ring
      _ = (-β / α) ^ (m + 2) * (x 0 0 - x 0 1) *
            (-α * (x 0 0 + x 0 1)) ^ (2 ^ (m + 2) - 1) := by
            rw [← pow_add, hexp, ← div_eq_mul_inv, ← pow_succ]

/-- Single-valued closed-form algebraic expression for the `x`-trajectory at any discrete time `ℓ`
when `α ≠ 0` (and for `α = 0` via the one-step collapse to `± β (x₀₁² - x₀₂²) / 2` then `0`). -/
noncomputable def xExplicit (α β : ℂ) (x₀ : Fin 2 → ℂ) : ℕ → Fin 2 → ℂ
  | 0 => x₀
  | k + 1 => fun n ↦
      if α = 0 then
        match k with
        | 0 => xStep 0 β x₀ n
        | _ + 1 => 0
      else
        (-y₁Explicit α (-(x₀ 0 + x₀ 1)) (k + 1) -
          paperSign n * ((-β / α) ^ (k + 1) * (x₀ 0 - x₀ 1) *
            (-α * (x₀ 0 + x₀ 1)) ^ (2 ^ (k + 1) - 1))) / 2

/-- Definitional unfolding of `xExplicit` at `ℓ = 0`. -/
@[simp]
theorem xExplicit_zero (α β : ℂ) (x₀ : Fin 2 → ℂ) :
    xExplicit α β x₀ 0 = x₀ := by
  unfold xExplicit
  rfl

/-- Definitional unfolding of `xExplicit` at `k + 1` when `α ≠ 0`. -/
theorem xExplicit_succ_of_ne_zero {α : ℂ} (hα : α ≠ 0) (β : ℂ)
    (x₀ : Fin 2 → ℂ) (k : ℕ) (n : Fin 2) :
    xExplicit α β x₀ (k + 1) n =
      (-y₁Explicit α (-(x₀ 0 + x₀ 1)) (k + 1) -
        paperSign n * ((-β / α) ^ (k + 1) * (x₀ 0 - x₀ 1) *
          (-α * (x₀ 0 + x₀ 1)) ^ (2 ^ (k + 1) - 1))) / 2 := by
  unfold xExplicit
  simp [hα]

/-- **Exact closed-form solvability of the `x`-system** (valid unconditionally for all complex
parameters `α, β : ℂ` and all initial states `x 0 : Fin 2 → ℂ`): every solution of
`x (ℓ + 1) = xStep α β (x ℓ)` equals `xExplicit α β (x 0) ℓ` for all `ℓ : ℕ`. -/
theorem xTrajectory_eq_xExplicit (α β : ℂ) {x : ℕ → Fin 2 → ℂ}
    (hx : ∀ ℓ, x (ℓ + 1) = xStep α β (x ℓ)) (ℓ : ℕ) :
    x ℓ = xExplicit α β (x 0) ℓ := by
  cases ℓ with
  | zero => simp
  | succ k =>
    by_cases hα : α = 0
    · subst hα
      have hx_zero_ge2 : ∀ m : ℕ, x (m + 2) = 0 := by
        intro m
        induction m with
        | zero =>
          have hx1 : ∀ i, x 1 i = -paperSign i * β * ((x 0 0) ^ 2 - (x 0 1) ^ 2) / 2 := by
            intro i
            rw [hx 0, xStep_def]
            ring
          have hsum1 : x 1 0 + x 1 1 = 0 := by
            rw [hx1 0, hx1 1, paperSign_zero, paperSign_one]
            ring
          have hsq1 : (x 1 0) ^ 2 - (x 1 1) ^ 2 = 0 := by
            rw [hx1 0, hx1 1, paperSign_zero, paperSign_one]
            ring
          ext i
          rw [hx 1, xStep_def, hsum1, hsq1]
          simp
        | succ r ih =>
          ext i
          rw [show r + 1 + 2 = (r + 2) + 1 by ring, hx (r + 2), ih, xStep_def]
          simp
      ext n
      unfold xExplicit
      simp only [↓reduceIte]
      cases k with
      | zero => rw [hx 0]
      | succ m => exact congrFun (hx_zero_ge2 m) n
    · ext n
      rw [xExplicit_succ_of_ne_zero hα]
      have hy₁ := xTrajectory_y₁_eq hα β hx (k + 1)
      have hdiff := xTrajectory_diff_succ hα β hx k
      rw [← hy₁, ← hdiff]
      fin_cases n
      · simp only [Fin.zero_eta, paperSign_zero]
        ring
      · simp only [Fin.mk_one, paperSign_one]
        ring

/-! ### 2. Explicit Solvability of the 6-Parameter Homogeneous Quadratic System -/

/-- Closed-form algebraic solution of the 6-parameter homogeneous quadratic system
`z (ℓ + 1) = zStep A α β (z ℓ)` via `zExplicit A α β z₀ ℓ = A *ᵥ xExplicit α β (A⁻¹ *ᵥ z₀) ℓ`. -/
noncomputable def zExplicit (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (z₀ : Fin 2 → ℂ) (ℓ : ℕ) : Fin 2 → ℂ :=
  A *ᵥ xExplicit α β (A⁻¹ *ᵥ z₀) ℓ

/-- Definitional unfolding of `zExplicit`. -/
theorem zExplicit_def (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (z₀ : Fin 2 → ℂ) (ℓ : ℕ) :
    zExplicit A α β z₀ ℓ = A *ᵥ xExplicit α β (A⁻¹ *ᵥ z₀) ℓ := by
  unfold zExplicit
  rfl

/-- **Closed-form algebraic solvability of `zStep`**: for any `2 × 2` complex matrix `A` with
`A.det ≠ 0` and any complex parameters `α, β : ℂ`, every trajectory `z` satisfying
`z (ℓ + 1) = zStep A α β (z ℓ)` is given explicitly for all `ℓ : ℕ` by `zExplicit A α β (z 0) ℓ`. -/
theorem zTrajectory_eq_zExplicit {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    (α β : ℂ) {z : ℕ → Fin 2 → ℂ}
    (hz : ∀ ℓ, z (ℓ + 1) = zStep A α β (z ℓ)) (ℓ : ℕ) :
    z ℓ = zExplicit A α β (z 0) ℓ := by
  have hunit : IsUnit A.det := Ne.isUnit hA
  let x : ℕ → Fin 2 → ℂ := fun m ↦ A⁻¹ *ᵥ z m
  have hzx : ∀ m, z m = A *ᵥ x m := by
    intro m
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hx : ∀ m, x (m + 1) = xStep α β (x m) :=
    (z_evolution_iff_x_evolution hA α β hzx).mp hz
  rw [hzx ℓ, xTrajectory_eq_xExplicit α β hx ℓ, zExplicit_def]

/-- **Three-step Vieta polynomial solvability of `zStep`**: for any `A : Matrix (Fin 2) (Fin 2) ℂ`
with `A.det ≠ 0` and `α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`, every trajectory `z` satisfying
`z (ℓ + 1) = zStep A α β (z ℓ)` is obtained as `z ℓ = A *ᵥ x ℓ` where `(x ℓ 0, x ℓ 1)` are the two
roots of the monic quadratic polynomial with closed-form coefficients `y₁Explicit` and
`y₂Explicit` determined from `x 0 = A⁻¹ *ᵥ z 0`. -/
theorem zTrajectory_vieta_solvable {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α ^ 2 ≠ β ^ 2)
    {z : ℕ → Fin 2 → ℂ} (hz : ∀ ℓ, z (ℓ + 1) = zStep A α β (z ℓ)) :
    let x₀ := A⁻¹ *ᵥ z 0
    let y₁₀ := -(x₀ 0 + x₀ 1)
    let y₂₀ := x₀ 0 * x₀ 1
    let γ := (α ^ 2 - β ^ 2) / 4
    ∃ x : ℕ → Fin 2 → ℂ,
      x 0 = x₀ ∧
      (∀ ℓ, z ℓ = A *ᵥ x ℓ) ∧
      (∀ ℓ, (X ^ 2 + C (y₁Explicit α y₁₀ ℓ) * X + C (y₂Explicit α β γ y₁₀ y₂₀ ℓ) : ℂ[X]) =
        (X - C (x ℓ 0)) * (X - C (x ℓ 1))) := by
  have hunit : IsUnit A.det := Ne.isUnit hA
  let x : ℕ → Fin 2 → ℂ := fun m ↦ A⁻¹ *ᵥ z m
  have hzx : ∀ m, z m = A *ᵥ x m := by
    intro m
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hx : ∀ m, x (m + 1) = xStep α β (x m) :=
    (z_evolution_iff_x_evolution hA α β hzx).mp hz
  exact ⟨x, rfl, hzx, fun ℓ ↦ xTrajectory_quadratic_factorization_generic hα hβ hab hx ℓ⟩

/-! ### 3. Explicit Solvability of the Shifted Non-Autonomous System -/

/-- Closed-form algebraic solution of the shifted non-autonomous discrete-time system:
`wExplicit A α β f w₀ ℓ n = zExplicit A α β (w₀ + f 0) ℓ n - f ℓ n`. -/
noncomputable def wExplicit (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (f : ℕ → Fin 2 → ℂ) (w₀ : Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) : ℂ :=
  zExplicit A α β (fun j ↦ w₀ j + f 0 j) ℓ n - f ℓ n

/-- Definitional unfolding of `wExplicit`. -/
theorem wExplicit_def (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ)
    (f : ℕ → Fin 2 → ℂ) (w₀ : Fin 2 → ℂ) (ℓ : ℕ) (n : Fin 2) :
    wExplicit A α β f w₀ ℓ n =
      zExplicit A α β (fun j ↦ w₀ j + f 0 j) ℓ n - f ℓ n := by
  unfold wExplicit
  rfl

/-- **Closed-form algebraic solvability of `wStep`**: for any `A` with `A.det ≠ 0`, any `α, β : ℂ`,
and any assigned discrete-time shift `f : ℕ → Fin 2 → ℂ`, every trajectory `w` satisfying
`w (ℓ + 1) = wStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) f ℓ (w ℓ)` equals
`wExplicit A α β f (w 0) ℓ` for all `ℓ : ℕ`. -/
theorem wTrajectory_eq_wExplicit {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    (α β : ℂ) (f : ℕ → Fin 2 → ℂ) {w : ℕ → Fin 2 → ℂ}
    (hw : ∀ ℓ, w (ℓ + 1) =
      wStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) f ℓ (w ℓ))
    (ℓ : ℕ) :
    w ℓ = wExplicit A α β f (w 0) ℓ := by
  let z : ℕ → Fin 2 → ℂ := fun m n ↦ w m n + f m n
  have hzw : ∀ m n, z m n = w m n + f m n := fun _ _ ↦ rfl
  have hz_quad : ∀ m, z (m + 1) =
      quadStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) (z m) :=
    (w_evolution_iff_z_evolution _ _ _ f w z hzw).mp hw
  have hz : ∀ m, z (m + 1) = zStep A α β (z m) := by
    intro m
    ext n
    rw [zStep_def]
    exact congrFun (hz_quad m) n
  have hz_exp := zTrajectory_eq_zExplicit hA α β hz ℓ
  ext n
  rw [wExplicit_def, ← congrFun hz_exp n]
  dsimp [z]
  ring

/-! ### 4. Joint Non-Vacuity Witness on Genuine Non-Real Complex Data -/

/-- **Intended-domain joint non-vacuity witness**: there exist concrete non-real complex
parameters `α = 1 + I`, `β = 1 - 2I`, an invertible non-diagonal complex matrix `A`, a
time-varying shift `f`, and non-degenerate initial data `w₀` simultaneously inhabiting all
hypotheses (`A.det ≠ 0`, `α ≠ 0`, `β ≠ 0`, `α ^ 2 ≠ β ^ 2`, `α.im ≠ 0`, `β.im ≠ 0`, distinct
initial roots with non-zero sum, and non-zero cross-coupling `transCoeff3 A α β 0 ≠ 0`) and
producing genuine coupled nonlinear trajectories matching `zExplicit` and `wExplicit`. -/
theorem exists_nondegenerate_complex_solvable_system :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) (f : ℕ → Fin 2 → ℂ) (w₀ : Fin 2 → ℂ),
      A.det ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ α ^ 2 ≠ β ^ 2 ∧ α.im ≠ 0 ∧ β.im ≠ 0 ∧
      transCoeff3 A α β 0 ≠ 0 ∧
      (∃ z w : ℕ → Fin 2 → ℂ,
        w 0 = w₀ ∧
        (∀ ℓ n, z ℓ n = w ℓ n + f ℓ n) ∧
        z 0 0 ≠ z 0 1 ∧
        (A⁻¹ *ᵥ z 0) 0 ≠ (A⁻¹ *ᵥ z 0) 1 ∧
        -((A⁻¹ *ᵥ z 0) 0 + (A⁻¹ *ᵥ z 0) 1) ≠ 0 ∧
        (∀ ℓ, z (ℓ + 1) = zStep A α β (z ℓ)) ∧
        (∀ ℓ, w (ℓ + 1) =
          wStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) f ℓ (w ℓ)) ∧
        (∀ ℓ, z ℓ = zExplicit A α β (z 0) ℓ) ∧
        (∀ ℓ, w ℓ = wExplicit A α β f w₀ ℓ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 2]]
  let α : ℂ := 1 + Complex.I
  let β : ℂ := 1 - 2 * Complex.I
  let f : ℕ → Fin 2 → ℂ := fun ℓ n ↦ ((ℓ : ℂ) + 1) * (if n = 0 then 1 else Complex.I)
  let w₀ : Fin 2 → ℂ := ![2, 0]
  have hdet_eq : A.det = 2 := by
    dsimp [A]
    rw [Matrix.det_fin_two]
    norm_num
  have hA : A.det ≠ 0 := by rw [hdet_eq]; norm_num
  have hα : α ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [α] at him
  have hβ : β ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [β] at hre
  have hab : α ^ 2 ≠ β ^ 2 := by
    intro h
    have hre := congrArg Complex.re h
    simp [α, β, sq] at hre
    norm_num at hre
  have hα_im : α.im ≠ 0 := by simp [α]
  have hβ_im : β.im ≠ 0 := by simp [β]
  have hc3 : transCoeff3 A α β 0 ≠ 0 := by
    rw [transCoeff3_def, hdet_eq, baseCoeff1_def, baseCoeff1_def,
      baseCoeff2_def, baseCoeff2_def, baseCoeff3_def, baseCoeff3_def,
      paperSign_zero, paperSign_one]
    dsimp [A, α, β]
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.I_sq] at hre
  let z₀ : Fin 2 → ℂ := fun n ↦ w₀ n + f 0 n
  let z : ℕ → Fin 2 → ℂ := fun ℓ ↦ (zStep A α β)^[ℓ] z₀
  let w : ℕ → Fin 2 → ℂ := fun ℓ n ↦ z ℓ n - f ℓ n
  have hz_evol : ∀ ℓ, z (ℓ + 1) = zStep A α β (z ℓ) := fun ℓ ↦
    Function.iterate_succ_apply' (zStep A α β) ℓ z₀
  have hzw : ∀ ℓ n, z ℓ n = w ℓ n + f ℓ n := by
    intro ℓ n
    dsimp [w]
    ring
  have hw0 : w 0 = w₀ := by
    ext n
    dsimp [w, z, z₀]
    ring
  have hz0_ne : z 0 0 ≠ z 0 1 := by
    dsimp [z, z₀, w₀, f]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hx0_ne : (A⁻¹ *ᵥ z 0) 0 ≠ (A⁻¹ *ᵥ z 0) 1 := by
    rw [cramerInv_eq_inv_mulVec, hdet_eq]
    dsimp [A, z, z₀, w₀, f]
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.I_sq] at hre
  have hy10_ne : -((A⁻¹ *ᵥ z 0) 0 + (A⁻¹ *ᵥ z 0) 1) ≠ 0 := by
    rw [cramerInv_eq_inv_mulVec, hdet_eq]
    dsimp [A, z, z₀, w₀, f]
    intro h
    have hre := congrArg Complex.re h
    norm_num [Complex.I_sq] at hre
  have hw_evol : ∀ ℓ, w (ℓ + 1) =
      wStep (transCoeff1 A α β) (transCoeff2 A α β) (transCoeff3 A α β) f ℓ (w ℓ) := by
    refine (w_evolution_iff_z_evolution _ _ _ f w z hzw).mpr fun ℓ ↦ ?_
    ext n
    rw [← zStep_def]
    exact congrFun (hz_evol ℓ) n
  refine ⟨A, α, β, f, w₀, hA, hα, hβ, hab, hα_im, hβ_im, hc3, z, w, hw0, hzw, hz0_ne,
    hx0_ne, hy10_ne, hz_evol, hw_evol, zTrajectory_eq_zExplicit hA α β hz_evol, ?_⟩
  rw [← hw0]
  exact wTrajectory_eq_wExplicit hA α β f hw_evol

end Papers.arxiv_1904_02706
