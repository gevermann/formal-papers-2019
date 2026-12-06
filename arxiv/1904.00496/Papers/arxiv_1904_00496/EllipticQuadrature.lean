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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Newtonian Reduction, Elliptic Solutions, and Hyperelliptic Quadratures (`arXiv:1904.00496v1`)

Case A.3 (including Subcases A.3.1, A.3.2, and A.3.3) of Appendix A of `arXiv:1904.00496v1`:
reduction to an autonomous Newtonian second-order ODE, Jacobi elliptic `sn` / `cn` / `dn` solutions
and quartic modulus relation (Case A.3.1), energy first integrals and hyperelliptic quadratures
(Cases A.3.2 and A.3.3) over `ℝ` and `ℂ`, and counterexamples to the printed Case A.3 discrepancies,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.caseA3_second_order_deriv`,
  `Papers.arxiv_1904_00496.caseA3_second_order_deriv_natPow`,
  `Papers.arxiv_1904_00496.caseA3_recover_y₂`,
  `Papers.arxiv_1904_00496.caseA3_printed_recover_y₂_counterexample`.
- `Papers.arxiv_1904_00496.caseA31W`, `Papers.arxiv_1904_00496.caseA31U`,
  `Papers.arxiv_1904_00496.caseA31WC`, `Papers.arxiv_1904_00496.caseA31UC`,
  `Papers.arxiv_1904_00496.hasDerivAt_caseA31W`, `Papers.arxiv_1904_00496.hasDerivAt_caseA31U`,
  `Papers.arxiv_1904_00496.hasDerivAt_deriv_caseA31W`,
  `Papers.arxiv_1904_00496.hasDerivAt_caseA31WC`, `Papers.arxiv_1904_00496.hasDerivAt_caseA31UC`,
  `Papers.arxiv_1904_00496.hasDerivAt_deriv_caseA31WC`,
  `Papers.arxiv_1904_00496.caseA31_modulus_quadratic`,
  `Papers.arxiv_1904_00496.caseA31_modulus_quadraticC`,
  `Papers.arxiv_1904_00496.caseA31_printed_lambda_counterexample`,
  `Papers.arxiv_1904_00496.caseA31_printed_u_counterexample`,
  `Papers.arxiv_1904_00496.caseA31_printed_c2_counterexample`.
- `Papers.arxiv_1904_00496.caseA3_first_integral`,
  `Papers.arxiv_1904_00496.caseA3_hyperelliptic_integral`,
  `Papers.arxiv_1904_00496.caseA3_hyperelliptic_integral_complex`,
  `Papers.arxiv_1904_00496.caseA32_first_integral`,
  `Papers.arxiv_1904_00496.caseA32_hyperelliptic_integral`,
  `Papers.arxiv_1904_00496.caseA32_hyperelliptic_integral_complex`,
  `Papers.arxiv_1904_00496.caseA33_first_integral`,
  `Papers.arxiv_1904_00496.caseA33_hyperelliptic_integral`,
  `Papers.arxiv_1904_00496.caseA33_hyperelliptic_integral_complex`,
  `Papers.arxiv_1904_00496.caseA32_printed_const_counterexample`,
  `Papers.arxiv_1904_00496.caseA33_printed_const_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Appendix A, Case A.3, Eqs. (95a)–(95b)
(`A3SolvSysta`, `A3SolvSystb`, `main.tex:2358–2378`), Case A.3.1, Eqs. (96)–(98) (`A1a1w1`,
`A1a1w2`, `main.tex:2395–2435`), Case A.3.2, Eqs. (99a)–(99b) (`main.tex:2449–2461`), and Case
A.3.3, Eqs. (100a)–(100b) (`main.tex:2474–2486`); lines 2354–2489).

## Formalization Notes

- Case A.3 (`main.tex:2383–2385`, `arXiv:1904.00496v1`): algebraic recovery
  `y₂(t) = (y₁'(t) - α₀) / α₁` rather than `y₂'(t) = (y₁'(t) - α₀) / α₁`
  (`caseA3_printed_recover_y₂_counterexample`).
- Case A.3.1, Eqs. (97b)–(98) (`A1a1w2`, `main.tex:2417–2435`, `arXiv:1904.00496v1`): repaired
  `λ^2 = -α₁ β₀ / (1 + k^2)`, `u(t) = α₁⁻¹ (λ μ cn dn - α₀)`, and `c₂`
  (`caseA31_printed_lambda_counterexample`, `caseA31_printed_u_counterexample`,
  `caseA31_printed_c2_counterexample`). Because `TauCeti.Real.jacobiSn`/`Cn`/`Dn` are defined for
  real arguments and modulus `k ^ 2 < 1`, `caseA31WC`/`caseA31UC` generalize dependent fields and
  parameters `α₀, α₁, β₀, β₁, μ : ℂ` over real elliptic phase `λ t + ρ` and modulus `k`.
- Cases A.3.2 and A.3.3, Eqs. (99b) and (100b) (`main.tex:2454–2461`, `main.tex:2479–2486`,
  `arXiv:1904.00496v1`): kinetic term `(deriv y₁ 0)^2` rather than `y₁(0)^2`
  (`caseA32_printed_const_counterexample`, `caseA33_printed_const_counterexample`).
- General Case A.3 ODE reductions and first integrals (`caseA3_second_order_deriv`,
  `caseA3_recover_y₂`, `caseA3_first_integral`, `caseA32_first_integral`, `caseA33_first_integral`)
  are polymorphic over any normed `ℝ`-algebra field `𝕜` (including both `ℝ` and `ℂ`), and
  `caseA3_hyperelliptic_integral_complex` (`caseA32_`/`caseA33_hyperelliptic_integral_complex`)
  formalizes the principal-branch complex quadrature along `y₁ : ℝ → ℂ` with `0 < (deriv y₁ s).re`.
-/

public section

noncomputable section

namespace Papers.arxiv_1904_00496

open scoped Interval

private lemma eq_of_hasDerivAt_zero_on_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ s ∈ Set.uIcc a b, HasDerivAt f 0 s) : f b = f a := by
  have hnorm : ‖f b - f a‖ ≤ 0 * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hf s hs).differentiableAt)
      (fun s hs ↦ by simp [(hf s hs).deriv])
      (convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm


/-! ### Case A.3: Autonomous Newtonian reduction, Jacobi elliptic & hyperelliptic quadratures -/

/-- General Newtonian reduction for Case A.3 over any normed `ℝ`-algebra field `𝕜` (in particular
`ℝ` and `ℂ`): if `y₁' = α₀ + α₁ * y₂` everywhere and
`y₂' = β₀ * y₁ ^ (r - 1) + β₁ * y₁ ^ (2 * r - 1)` at `t` with `1 ≤ r`, then
`y₁'' = α₁ * (β₀ * y₁ ^ (r - 1) + β₁ * y₁ ^ (2 * r - 1))` at `t`. -/
theorem caseA3_second_order_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α₀ α₁ β₀ β₁ : 𝕜} {t : ℝ} {r : ℕ} (hr : 1 ≤ r) {y₁ y₂ : ℝ → 𝕜}
    (hy₁ : ∀ s, HasDerivAt y₁ (α₀ + α₁ * y₂ s) s)
    (hy₂ : HasDerivAt y₂ (β₀ * y₁ t ^ ((r : ℤ) - 1) + β₁ * y₁ t ^ (2 * (r : ℤ) - 1)) t) :
    HasDerivAt (deriv y₁)
      (α₁ * (β₀ * y₁ t ^ (r - 1) + β₁ * y₁ t ^ (2 * r - 1))) t := by
  have hderiv : deriv y₁ = fun s ↦ α₀ + α₁ * y₂ s := funext fun s ↦ (hy₁ s).deriv
  rw [hderiv]
  have h := (hy₂.const_mul α₁).const_add α₀
  have hr1 : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
  have hr2 : (2 * (r : ℤ) - 1) = ((2 * r - 1 : ℕ) : ℤ) := by omega
  rw [hr1, hr2, zpow_natCast, zpow_natCast] at h
  exact h

/-- Polynomial-power form of the Case A.3 Newtonian reduction (`m = r - 1 ≥ 0`) over any normed
`ℝ`-algebra field `𝕜` (in particular `ℝ` and `ℂ`): if `y₁' = α₀ + α₁ * y₂` everywhere and
`y₂' = β₀ * y₁ ^ m + β₁ * y₁ ^ (2 * m + 1)` at `t`, then
`y₁'' = α₁ * (β₀ * y₁ ^ m + β₁ * y₁ ^ (2 * m + 1))` at `t`. -/
theorem caseA3_second_order_deriv_natPow {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α₀ α₁ β₀ β₁ : 𝕜} {t : ℝ} {m : ℕ} {y₁ y₂ : ℝ → 𝕜}
    (hy₁ : ∀ s, HasDerivAt y₁ (α₀ + α₁ * y₂ s) s)
    (hy₂ : HasDerivAt y₂ (β₀ * y₁ t ^ m + β₁ * y₁ t ^ (2 * m + 1)) t) :
    HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ t ^ m + β₁ * y₁ t ^ (2 * m + 1))) t := by
  have hderiv : deriv y₁ = fun s ↦ α₀ + α₁ * y₂ s := funext fun s ↦ (hy₁ s).deriv
  rw [hderiv]
  exact (hy₂.const_mul α₁).const_add α₀

/-- Recovery of `y₂` from `y₁'` in Case A.3 over any normed `ℝ`-algebra field `𝕜` when `α₁ ≠ 0`:
if `y₁'(t) = α₀ + α₁ * y₂(t)`, then `y₂(t) = (deriv y₁ t - α₀) / α₁`. -/
theorem caseA3_recover_y₂ {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α₀ α₁ : 𝕜} {t : ℝ} {y₁ y₂ : ℝ → 𝕜} (hα₁ : α₁ ≠ 0)
    (hy₁ : HasDerivAt y₁ (α₀ + α₁ * y₂ t) t) :
    y₂ t = (deriv y₁ t - α₀) / α₁ := by
  rw [hy₁.deriv]
  field_simp [hα₁]
  ring

/-- Case A.3.1 Jacobi elliptic `sn` solution `w(t) = μ * sn(λ * t + ρ, k)`. -/
def caseA31W (lam μ ρ k t : ℝ) : ℝ :=
  μ * TauCeti.Real.jacobiSn k (lam * t + ρ)

theorem caseA31W_def (lam μ ρ k t : ℝ) :
    caseA31W lam μ ρ k t = μ * TauCeti.Real.jacobiSn k (lam * t + ρ) := by
  rfl

/-- Case A.3.1 companion variable `u(t) = (λ * μ * cn(λ * t + ρ, k) * dn(λ * t + ρ, k) - α₀) / α₁`
solving `w' = α₀ + α₁ * u`. -/
def caseA31U (α₀ α₁ lam μ ρ k t : ℝ) : ℝ :=
  (lam * μ * TauCeti.Real.jacobiCn k (lam * t + ρ) *
    TauCeti.Real.jacobiDn k (lam * t + ρ) - α₀) / α₁

theorem caseA31U_def (α₀ α₁ lam μ ρ k t : ℝ) :
    caseA31U α₀ α₁ lam μ ρ k t =
      (lam * μ * TauCeti.Real.jacobiCn k (lam * t + ρ) *
        TauCeti.Real.jacobiDn k (lam * t + ρ) - α₀) / α₁ := by
  rfl

private lemma hasDerivAt_caseA31W_raw (lam μ ρ : ℝ) {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (caseA31W lam μ ρ k)
      (lam * μ * TauCeti.Real.jacobiCn k (lam * t + ρ) *
        TauCeti.Real.jacobiDn k (lam * t + ρ)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lam * s + ρ) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const ρ
  have hsn := ((TauCeti.Real.hasDerivAt_jacobiSn hk (lam * t + ρ)).comp t harg).const_mul μ
  convert hsn using 1
  · ext s
    rfl
  · ring

private lemma hasDerivAt_caseA31_cndn (lam μ ρ : ℝ) {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt
      (fun s ↦ lam * μ * TauCeti.Real.jacobiCn k (lam * s + ρ) *
        TauCeti.Real.jacobiDn k (lam * s + ρ))
      (-lam ^ 2 * (1 + k ^ 2) * caseA31W lam μ ρ k t +
        2 * k ^ 2 * lam ^ 2 * μ * TauCeti.Real.jacobiSn k (lam * t + ρ) ^ 3) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lam * s + ρ) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const ρ
  have hcn := (TauCeti.Real.hasDerivAt_jacobiCn hk (lam * t + ρ)).comp t harg
  have hdn := (TauCeti.Real.hasDerivAt_jacobiDn hk (lam * t + ρ)).comp t harg
  have hprod := (hcn.const_mul (lam * μ)).mul hdn
  convert hprod using 1
  · ext s
    simp only [Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply]
    set z := lam * t + ρ
    have hsc : TauCeti.Real.jacobiSn k z ^ 2 + TauCeti.Real.jacobiCn k z ^ 2 = 1 :=
      TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k z
    have hsd : TauCeti.Real.jacobiDn k z ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k z ^ 2 :=
      TauCeti.Real.jacobiDn_sq hk.le z
    rw [caseA31W_def]
    linear_combination
      lam ^ 2 * μ * TauCeti.Real.jacobiSn k z * hsd +
        k ^ 2 * lam ^ 2 * μ * TauCeti.Real.jacobiSn k z * hsc

/-- First ODE of Case A.3.1: for `k ^ 2 < 1` and `α₁ ≠ 0`,
`w'(t) = α₀ + α₁ * u(t)`. -/
theorem hasDerivAt_caseA31W {α₀ α₁ lam μ ρ k : ℝ} (hk : k ^ 2 < 1) (hα₁ : α₁ ≠ 0) (t : ℝ) :
    HasDerivAt (caseA31W lam μ ρ k) (α₀ + α₁ * caseA31U α₀ α₁ lam μ ρ k t) t := by
  convert hasDerivAt_caseA31W_raw lam μ ρ hk t using 1
  rw [caseA31U_def]
  field_simp [hα₁]
  ring

/-- Second-order Duffing ODE of Case A.3.1: for `k ^ 2 < 1`, `β₁ ≠ 0`,
`lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2)`, and `μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))`,
`w''(t) = α₁ * (β₀ * w(t) + β₁ * w(t) ^ 3)`. -/
theorem hasDerivAt_deriv_caseA31W {α₁ β₀ β₁ lam μ ρ k : ℝ} (hk : k ^ 2 < 1) (hβ₁ : β₁ ≠ 0)
    (hlam : lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))) (t : ℝ) :
    HasDerivAt (deriv (caseA31W lam μ ρ k))
      (α₁ * (β₀ * caseA31W lam μ ρ k t + β₁ * caseA31W lam μ ρ k t ^ 3)) t := by
  have hderiv : deriv (caseA31W lam μ ρ k) =
      fun s ↦ lam * μ * TauCeti.Real.jacobiCn k (lam * s + ρ) *
        TauCeti.Real.jacobiDn k (lam * s + ρ) :=
    funext fun s ↦ (hasDerivAt_caseA31W_raw lam μ ρ hk s).deriv
  rw [hderiv]
  convert hasDerivAt_caseA31_cndn lam μ ρ hk t using 1
  have hk1 : 1 + k ^ 2 ≠ 0 := by positivity
  have hlam' : lam ^ 2 * (1 + k ^ 2) = -(α₁ * β₀) := by
    rw [hlam, div_mul_cancel₀ _ hk1]
  have hμ' : μ ^ 2 * (β₁ * (1 + k ^ 2)) = -2 * k ^ 2 * β₀ := by
    rw [hμ, div_mul_cancel₀ _ (mul_ne_zero hβ₁ hk1)]
  have hcubic : 2 * k ^ 2 * lam ^ 2 * μ = α₁ * β₁ * μ ^ 3 := by
    have hmul : (2 * k ^ 2 * lam ^ 2 * μ - α₁ * β₁ * μ ^ 3) * (1 + k ^ 2) = 0 := by
      linear_combination 2 * k ^ 2 * μ * hlam' - α₁ * μ * hμ'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk1)
  rw [caseA31W_def]
  set s := TauCeti.Real.jacobiSn k (lam * t + ρ)
  linear_combination (μ * s) * hlam' - s ^ 3 * hcubic

/-- Second ODE of Case A.3.1: under the repaired parameter relations
`lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2)` and `μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))`,
`u'(t) = β₀ * w(t) + β₁ * w(t) ^ 3`. -/
theorem hasDerivAt_caseA31U {α₀ α₁ β₀ β₁ lam μ ρ k : ℝ} (hk : k ^ 2 < 1) (hα₁ : α₁ ≠ 0)
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))) (t : ℝ) :
    HasDerivAt (caseA31U α₀ α₁ lam μ ρ k)
      (β₀ * caseA31W lam μ ρ k t + β₁ * caseA31W lam μ ρ k t ^ 3) t := by
  have h2 := hasDerivAt_deriv_caseA31W (ρ := ρ) hk hβ₁ hlam hμ t
  have hderiv : deriv (caseA31W lam μ ρ k) =
      fun s ↦ lam * μ * TauCeti.Real.jacobiCn k (lam * s + ρ) *
        TauCeti.Real.jacobiDn k (lam * s + ρ) :=
    funext fun s ↦ (hasDerivAt_caseA31W_raw lam μ ρ hk s).deriv
  rw [hderiv] at h2
  have h3 := (h2.sub_const α₀).div_const α₁
  convert h3 using 1
  · ext s
    rfl
  · field_simp [hα₁]

/-- Repaired Case A.3.1 modulus quadratic equation at `t = 0`:
`(-2 * α₁ * β₀ ^ 2) * k ^ 2 + β₁ * ((α₀ + α₁ * u(0)) ^ 2 - α₁ * β₀ * w(0) ^ 2
- (α₁ * β₁ / 2) * w(0) ^ 4) * (1 + k ^ 2) ^ 2 = 0`. -/
theorem caseA31_modulus_quadratic {α₀ α₁ β₀ β₁ lam μ ρ k : ℝ} (hk : k ^ 2 < 1) (hα₁ : α₁ ≠ 0)
    (hβ₁ : β₁ ≠ 0) (hlam : lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2))
    (hμ : μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))) :
    (-2 * α₁ * β₀ ^ 2) * k ^ 2 +
      (β₁ * ((α₀ + α₁ * caseA31U α₀ α₁ lam μ ρ k 0) ^ 2 -
        α₁ * β₀ * caseA31W lam μ ρ k 0 ^ 2 -
        (α₁ * β₁ / 2) * caseA31W lam μ ρ k 0 ^ 4)) * (1 + k ^ 2) ^ 2 = 0 := by
  have hk1 : 1 + k ^ 2 ≠ 0 := by positivity
  have hU0 : α₀ + α₁ * caseA31U α₀ α₁ lam μ ρ k 0 =
      lam * μ * TauCeti.Real.jacobiCn k ρ * TauCeti.Real.jacobiDn k ρ := by
    rw [caseA31U_def]
    simp only [mul_zero, zero_add]
    field_simp [hα₁]
    ring
  have hW0 : caseA31W lam μ ρ k 0 = μ * TauCeti.Real.jacobiSn k ρ := by
    simp [caseA31W]
  have hsc : TauCeti.Real.jacobiSn k ρ ^ 2 + TauCeti.Real.jacobiCn k ρ ^ 2 = 1 :=
    TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k ρ
  have hsd : TauCeti.Real.jacobiDn k ρ ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k ρ ^ 2 :=
    TauCeti.Real.jacobiDn_sq hk.le ρ
  rw [hU0, hW0]
  set s := TauCeti.Real.jacobiSn k ρ
  set c := TauCeti.Real.jacobiCn k ρ
  set d := TauCeti.Real.jacobiDn k ρ
  have hU0_sq : (lam * μ * c * d) ^ 2 = lam ^ 2 * μ ^ 2 * (1 - s ^ 2) * (1 - k ^ 2 * s ^ 2) := by
    linear_combination
      (lam ^ 2 * μ ^ 2 * d ^ 2) * hsc + (lam ^ 2 * μ ^ 2 * (1 - s ^ 2)) * hsd
  have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
  rw [hU0_sq, mul_pow, mul_pow, hμ4, hlam, hμ]
  field_simp [hβ₁, hk1]
  ring

/-- Complex-coefficient Case A.3.1 Jacobi elliptic `sn` solution
`w(t) = μ * sn(λ * t + ρ, k)` (`μ : ℂ`, real `λ, ρ, k`). -/
def caseA31WC (lam : ℝ) (μ : ℂ) (ρ k t : ℝ) : ℂ :=
  μ * (TauCeti.Real.jacobiSn k (lam * t + ρ) : ℂ)

theorem caseA31WC_def (lam : ℝ) (μ : ℂ) (ρ k t : ℝ) :
    caseA31WC lam μ ρ k t = μ * (TauCeti.Real.jacobiSn k (lam * t + ρ) : ℂ) := by
  rfl

/-- Complex-coefficient Case A.3.1 companion variable
`u(t) = (λ * μ * cn(λ * t + ρ, k) * dn(λ * t + ρ, k) - α₀) / α₁` (`α₀, α₁, μ : ℂ`, real
`λ, ρ, k`) solving `w' = α₀ + α₁ * u`. -/
def caseA31UC (α₀ α₁ : ℂ) (lam : ℝ) (μ : ℂ) (ρ k t : ℝ) : ℂ :=
  ((lam : ℂ) * μ * (TauCeti.Real.jacobiCn k (lam * t + ρ) : ℂ) *
    (TauCeti.Real.jacobiDn k (lam * t + ρ) : ℂ) - α₀) / α₁

theorem caseA31UC_def (α₀ α₁ : ℂ) (lam : ℝ) (μ : ℂ) (ρ k t : ℝ) :
    caseA31UC α₀ α₁ lam μ ρ k t =
      ((lam : ℂ) * μ * (TauCeti.Real.jacobiCn k (lam * t + ρ) : ℂ) *
        (TauCeti.Real.jacobiDn k (lam * t + ρ) : ℂ) - α₀) / α₁ := by
  rfl

private lemma hasDerivAt_caseA31WC_raw (lam : ℝ) (μ : ℂ) (ρ : ℝ) {k : ℝ} (hk : k ^ 2 < 1)
    (t : ℝ) :
    HasDerivAt (caseA31WC lam μ ρ k)
      ((lam : ℂ) * μ * (TauCeti.Real.jacobiCn k (lam * t + ρ) : ℂ) *
        (TauCeti.Real.jacobiDn k (lam * t + ρ) : ℂ)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lam * s + ρ) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const ρ
  have hsnR := (TauCeti.Real.hasDerivAt_jacobiSn hk (lam * t + ρ)).comp t harg
  have hsnC := (hsnR.smul_const (1 : ℂ)).const_mul μ
  convert hsnC using 1
  · ext s
    simp [caseA31WC_def, Complex.real_smul]
  · simp only [Complex.real_smul, mul_one]
    push_cast
    ring

private lemma hasDerivAt_caseA31_cndnC (lam : ℝ) (μ : ℂ) (ρ : ℝ) {k : ℝ} (hk : k ^ 2 < 1)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ (lam : ℂ) * μ * (TauCeti.Real.jacobiCn k (lam * s + ρ) : ℂ) *
        (TauCeti.Real.jacobiDn k (lam * s + ρ) : ℂ))
      (-(lam : ℂ) ^ 2 * (1 + (k : ℂ) ^ 2) * caseA31WC lam μ ρ k t +
        2 * (k : ℂ) ^ 2 * (lam : ℂ) ^ 2 * μ *
          (TauCeti.Real.jacobiSn k (lam * t + ρ) : ℂ) ^ 3) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ lam * s + ρ) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).add_const ρ
  have hcnR := (TauCeti.Real.hasDerivAt_jacobiCn hk (lam * t + ρ)).comp t harg
  have hdnR := (TauCeti.Real.hasDerivAt_jacobiDn hk (lam * t + ρ)).comp t harg
  have hcnC := hcnR.smul_const (1 : ℂ)
  have hdnC := hdnR.smul_const (1 : ℂ)
  have hprod := (hcnC.const_mul ((lam : ℂ) * μ)).mul hdnC
  convert hprod using 1
  · ext s
    simp only [Pi.mul_apply, Function.comp_apply, Complex.real_smul, mul_one]
  · simp only [Function.comp_apply, Complex.real_smul, mul_one]
    rw [caseA31WC_def]
    set z := lam * t + ρ
    have hscR : TauCeti.Real.jacobiSn k z ^ 2 + TauCeti.Real.jacobiCn k z ^ 2 = 1 :=
      TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k z
    have hsdR : TauCeti.Real.jacobiDn k z ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k z ^ 2 :=
      TauCeti.Real.jacobiDn_sq hk.le z
    have hsc : (TauCeti.Real.jacobiSn k z : ℂ) ^ 2 + (TauCeti.Real.jacobiCn k z : ℂ) ^ 2 = 1 := by
      exact_mod_cast hscR
    have hsd : (TauCeti.Real.jacobiDn k z : ℂ) ^ 2 =
        1 - (k : ℂ) ^ 2 * (TauCeti.Real.jacobiSn k z : ℂ) ^ 2 := by
      exact_mod_cast hsdR
    push_cast
    linear_combination
      (lam : ℂ) ^ 2 * μ * (TauCeti.Real.jacobiSn k z : ℂ) * hsd +
        (k : ℂ) ^ 2 * (lam : ℂ) ^ 2 * μ * (TauCeti.Real.jacobiSn k z : ℂ) * hsc

/-- Complex-coefficient first ODE of Case A.3.1: for `k ^ 2 < 1` and `α₁ ≠ 0`,
`w'(t) = α₀ + α₁ * u(t)`. -/
theorem hasDerivAt_caseA31WC {α₀ α₁ μ : ℂ} {lam ρ k : ℝ} (hk : k ^ 2 < 1) (hα₁ : α₁ ≠ 0)
    (t : ℝ) :
    HasDerivAt (caseA31WC lam μ ρ k) (α₀ + α₁ * caseA31UC α₀ α₁ lam μ ρ k t) t := by
  convert hasDerivAt_caseA31WC_raw lam μ ρ hk t using 1
  rw [caseA31UC_def]
  field_simp [hα₁]
  ring

/-- Complex-coefficient second-order Duffing ODE of Case A.3.1: for `k ^ 2 < 1`, `β₁ ≠ 0`,
`lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2)`, and `μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))`,
`w''(t) = α₁ * (β₀ * w(t) + β₁ * w(t) ^ 3)`. -/
theorem hasDerivAt_deriv_caseA31WC {α₁ β₀ β₁ μ : ℂ} {lam ρ k : ℝ} (hk : k ^ 2 < 1) (hβ₁ : β₁ ≠ 0)
    (hlam : (lam : ℂ) ^ 2 = -(α₁ * β₀) / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * (k : ℂ) ^ 2 * β₀ / (β₁ * (1 + (k : ℂ) ^ 2))) (t : ℝ) :
    HasDerivAt (deriv (caseA31WC lam μ ρ k))
      (α₁ * (β₀ * caseA31WC lam μ ρ k t + β₁ * caseA31WC lam μ ρ k t ^ 3)) t := by
  have hderiv : deriv (caseA31WC lam μ ρ k) =
      fun s ↦ (lam : ℂ) * μ * (TauCeti.Real.jacobiCn k (lam * s + ρ) : ℂ) *
        (TauCeti.Real.jacobiDn k (lam * s + ρ) : ℂ) :=
    funext fun s ↦ (hasDerivAt_caseA31WC_raw lam μ ρ hk s).deriv
  rw [hderiv]
  convert hasDerivAt_caseA31_cndnC lam μ ρ hk t using 1
  have hk1R : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
  have hk1 : (1 + (k : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hk1R
  have hlam' : (lam : ℂ) ^ 2 * (1 + (k : ℂ) ^ 2) = -(α₁ * β₀) := by
    rw [hlam, div_mul_cancel₀ _ hk1]
  have hμ' : μ ^ 2 * (β₁ * (1 + (k : ℂ) ^ 2)) = -2 * (k : ℂ) ^ 2 * β₀ := by
    rw [hμ, div_mul_cancel₀ _ (mul_ne_zero hβ₁ hk1)]
  have hcubic : 2 * (k : ℂ) ^ 2 * (lam : ℂ) ^ 2 * μ = α₁ * β₁ * μ ^ 3 := by
    have hmul : (2 * (k : ℂ) ^ 2 * (lam : ℂ) ^ 2 * μ - α₁ * β₁ * μ ^ 3) *
        (1 + (k : ℂ) ^ 2) = 0 := by
      linear_combination 2 * (k : ℂ) ^ 2 * μ * hlam' - α₁ * μ * hμ'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hk1)
  rw [caseA31WC_def]
  set s : ℂ := (TauCeti.Real.jacobiSn k (lam * t + ρ) : ℂ)
  linear_combination (μ * s) * hlam' - s ^ 3 * hcubic

/-- Complex-coefficient second ODE of Case A.3.1: under the repaired parameter relations
`lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2)` and `μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2))`,
`u'(t) = β₀ * w(t) + β₁ * w(t) ^ 3`. -/
theorem hasDerivAt_caseA31UC {α₀ α₁ β₀ β₁ μ : ℂ} {lam ρ k : ℝ} (hk : k ^ 2 < 1) (hα₁ : α₁ ≠ 0)
    (hβ₁ : β₁ ≠ 0) (hlam : (lam : ℂ) ^ 2 = -(α₁ * β₀) / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * (k : ℂ) ^ 2 * β₀ / (β₁ * (1 + (k : ℂ) ^ 2))) (t : ℝ) :
    HasDerivAt (caseA31UC α₀ α₁ lam μ ρ k)
      (β₀ * caseA31WC lam μ ρ k t + β₁ * caseA31WC lam μ ρ k t ^ 3) t := by
  have h2 := hasDerivAt_deriv_caseA31WC (ρ := ρ) hk hβ₁ hlam hμ t
  have hderiv : deriv (caseA31WC lam μ ρ k) =
      fun s ↦ (lam : ℂ) * μ * (TauCeti.Real.jacobiCn k (lam * s + ρ) : ℂ) *
        (TauCeti.Real.jacobiDn k (lam * s + ρ) : ℂ) :=
    funext fun s ↦ (hasDerivAt_caseA31WC_raw lam μ ρ hk s).deriv
  rw [hderiv] at h2
  have h3 := (h2.sub_const α₀).div_const α₁
  convert h3 using 1
  · ext s
    rfl
  · field_simp [hα₁]

/-- Complex-coefficient repaired Case A.3.1 modulus quadratic equation at `t = 0`:
`(-2 * α₁ * β₀ ^ 2) * k ^ 2 + β₁ * ((α₀ + α₁ * u(0)) ^ 2 - α₁ * β₀ * w(0) ^ 2
- (α₁ * β₁ / 2) * w(0) ^ 4) * (1 + k ^ 2) ^ 2 = 0`. -/
theorem caseA31_modulus_quadraticC {α₀ α₁ β₀ β₁ μ : ℂ} {lam ρ k : ℝ} (hk : k ^ 2 < 1)
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hlam : (lam : ℂ) ^ 2 = -(α₁ * β₀) / (1 + (k : ℂ) ^ 2))
    (hμ : μ ^ 2 = -2 * (k : ℂ) ^ 2 * β₀ / (β₁ * (1 + (k : ℂ) ^ 2))) :
    (-2 * α₁ * β₀ ^ 2) * (k : ℂ) ^ 2 +
      (β₁ * ((α₀ + α₁ * caseA31UC α₀ α₁ lam μ ρ k 0) ^ 2 -
        α₁ * β₀ * caseA31WC lam μ ρ k 0 ^ 2 -
        (α₁ * β₁ / 2) * caseA31WC lam μ ρ k 0 ^ 4)) * (1 + (k : ℂ) ^ 2) ^ 2 = 0 := by
  have hk1R : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
  have hk1 : (1 + (k : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hk1R
  have hU0 : α₀ + α₁ * caseA31UC α₀ α₁ lam μ ρ k 0 =
      (lam : ℂ) * μ * (TauCeti.Real.jacobiCn k ρ : ℂ) *
        (TauCeti.Real.jacobiDn k ρ : ℂ) := by
    rw [caseA31UC_def]
    simp only [mul_zero, zero_add]
    field_simp [hα₁]
    ring
  have hW0 : caseA31WC lam μ ρ k 0 = μ * (TauCeti.Real.jacobiSn k ρ : ℂ) := by
    simp [caseA31WC]
  have hsc : (TauCeti.Real.jacobiSn k ρ : ℂ) ^ 2 + (TauCeti.Real.jacobiCn k ρ : ℂ) ^ 2 = 1 := by
    exact_mod_cast TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k ρ
  have hsd : (TauCeti.Real.jacobiDn k ρ : ℂ) ^ 2 =
      1 - (k : ℂ) ^ 2 * (TauCeti.Real.jacobiSn k ρ : ℂ) ^ 2 := by
    exact_mod_cast TauCeti.Real.jacobiDn_sq hk.le ρ
  rw [hU0, hW0]
  set s : ℂ := (TauCeti.Real.jacobiSn k ρ : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k ρ : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k ρ : ℂ)
  have hU0_sq : ((lam : ℂ) * μ * c * d) ^ 2 =
      (lam : ℂ) ^ 2 * μ ^ 2 * (1 - s ^ 2) * (1 - (k : ℂ) ^ 2 * s ^ 2) := by
    linear_combination
      ((lam : ℂ) ^ 2 * μ ^ 2 * d ^ 2) * hsc +
        ((lam : ℂ) ^ 2 * μ ^ 2 * (1 - s ^ 2)) * hsd
  have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
  rw [hU0_sq, mul_pow, mul_pow, hμ4, hlam, hμ]
  field_simp [hβ₁, hk1]
  ring

/-- Counterexample to the printed Case A.3.1 parameter formula
`lam ^ 2 = -α₁ * β₀ * β₁ / (1 + k ^ 2)`: with `α₀ = 0`, `α₁ = 1`, `β₀ = -5 / 4`, `β₁ = 2`,
`k = 1 / 2`, `ρ = 0`, `lam = √2`, and `μ = 1 / 2`, the printed relations hold, yet `w''` fails
`w'' = α₁ * (β₀ * w + β₁ * w ^ 3)` at `t₀ = legendreK (1 / 2) / √2` (and has linear coefficient
`-(1 + k ^ 2) * lam ^ 2 = -5 / 2 ≠ -5 / 4 = α₁ * β₀`). -/
theorem caseA31_printed_lambda_counterexample :
    ∃ (α₁ β₀ β₁ lam μ ρ k t₀ : ℝ),
      k ^ 2 < 1 ∧ α₁ ≠ 0 ∧ β₀ ≠ 0 ∧ β₁ ≠ 0 ∧
      lam ^ 2 = -(α₁ * β₀ * β₁) / (1 + k ^ 2) ∧
      μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2)) ∧
      -(1 + k ^ 2) * lam ^ 2 ≠ α₁ * β₀ ∧
      ¬ HasDerivAt (deriv (caseA31W lam μ ρ k))
        (α₁ * (β₀ * caseA31W lam μ ρ k t₀ + β₁ * caseA31W lam μ ρ k t₀ ^ 3)) t₀ := by
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨1, -5 / 4, 2, Real.sqrt 2, 1 / 2, 0, 1 / 2,
    TauCeti.Real.legendreK (1 / 2) / Real.sqrt 2, hk, one_ne_zero, by norm_num, by norm_num,
    by rw [hsq2]; norm_num, by norm_num, by rw [hsq2]; norm_num, ?_⟩
  intro hbad
  have hderiv : deriv (caseA31W (Real.sqrt 2) (1 / 2) 0 (1 / 2)) =
      fun s ↦ Real.sqrt 2 * (1 / 2) * TauCeti.Real.jacobiCn (1 / 2) (Real.sqrt 2 * s + 0) *
        TauCeti.Real.jacobiDn (1 / 2) (Real.sqrt 2 * s + 0) :=
    funext fun s ↦ (hasDerivAt_caseA31W_raw (Real.sqrt 2) (1 / 2) 0 hk s).deriv
  rw [hderiv] at hbad
  have hact := hasDerivAt_caseA31_cndn (Real.sqrt 2) (1 / 2) 0 hk
    (TauCeti.Real.legendreK (1 / 2) / Real.sqrt 2)
  have heq := hact.unique hbad
  have harg : Real.sqrt 2 * (TauCeti.Real.legendreK (1 / 2) / Real.sqrt 2) + 0 =
      TauCeti.Real.legendreK (1 / 2) := by
    rw [add_zero, mul_div_cancel₀ _ hsq2_ne]
  rw [caseA31W_def, harg, TauCeti.Real.jacobiSn_legendreK hk, hsq2] at heq
  norm_num at heq

/-- Counterexample to the printed Case A.3.1 formula for `u(t)`: even with the repaired
`lam = 1`, `μ = 1 / 2` (for `α₀ = 0`, `α₁ = 1`, `β₀ = -5 / 4`, `β₁ = 2`, `k = 1 / 2`, `ρ = 0`),
the printed function `uPrinted(t) = (α₁ * β₁)⁻¹ * (lam * μ * cn * dn - α₁ * β₀)` gives
`α₀ + α₁ * uPrinted(0) = 7 / 8 ≠ 1 / 2 = w'(0)`. -/
theorem caseA31_printed_u_counterexample :
    ∃ (α₀ α₁ β₀ β₁ lam μ ρ k : ℝ),
      let uPrinted : ℝ → ℝ := fun s ↦
        (α₁ * β₁)⁻¹ * (lam * μ * TauCeti.Real.jacobiCn k (lam * s + ρ) *
          TauCeti.Real.jacobiDn k (lam * s + ρ) - α₁ * β₀)
      k ^ 2 < 1 ∧ α₁ ≠ 0 ∧ β₁ ≠ 0 ∧
      lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2) ∧
      μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2)) ∧
      ¬ HasDerivAt (caseA31W lam μ ρ k) (α₀ + α₁ * uPrinted 0) 0 := by
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  refine ⟨0, 1, -5 / 4, 2, 1, 1 / 2, 0, 1 / 2, hk, one_ne_zero, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro hbad
  have hact := hasDerivAt_caseA31W_raw 1 (1 / 2) 0 hk 0
  have heq := hact.unique hbad
  simp only [mul_zero, zero_add, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero] at heq
  norm_num at heq

/-- Counterexample to the printed Case A.3.1 constant `c₂`: for `α₀ = 0`, `α₁ = 1`,
`β₀ = -5 / 4`, `β₁ = 2`, `lam = 1`, `μ = 1 / 2`, `ρ = 0`, `k = 1 / 2`, the Jacobi elliptic pair
`(caseA31W lam μ ρ k, caseA31U α₀ α₁ lam μ ρ k)` solves the full Case A.3.1 system everywhere on
`ℝ`, yet `c₁ * k ^ 2 + c₂Printed * (1 + k ^ 2) ^ 2 = -175 / 256 ≠ 0`. -/
theorem caseA31_printed_c2_counterexample :
    ∃ (α₀ α₁ β₀ β₁ lam μ ρ k : ℝ),
      let w : ℝ → ℝ := caseA31W lam μ ρ k
      let u : ℝ → ℝ := caseA31U α₀ α₁ lam μ ρ k
      let c₁ : ℝ := -2 * α₁ * β₀ ^ 2
      let c₂Printed : ℝ :=
        α₁ ^ 2 * (β₀ + β₁ * u 0) ^ 2 - α₁ * β₀ * β₁ * w 0 ^ 2 -
          (α₁ * β₁ ^ 2 / 2) * w 0 ^ 4
      k ^ 2 < 1 ∧ α₁ ≠ 0 ∧ β₀ ≠ 0 ∧ β₁ ≠ 0 ∧
      lam ^ 2 = -(α₁ * β₀) / (1 + k ^ 2) ∧
      μ ^ 2 = -2 * k ^ 2 * β₀ / (β₁ * (1 + k ^ 2)) ∧
      (∀ t : ℝ, HasDerivAt w (α₀ + α₁ * u t) t) ∧
      (∀ t : ℝ, HasDerivAt u (β₀ * w t + β₁ * w t ^ 3) t) ∧
      c₁ * k ^ 2 + c₂Printed * (1 + k ^ 2) ^ 2 ≠ 0 := by
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hlam : (1 : ℝ) ^ 2 = -(1 * (-5 / 4)) / (1 + (1 / 2 : ℝ) ^ 2) := by norm_num
  have hμ : (1 / 2 : ℝ) ^ 2 = -2 * (1 / 2 : ℝ) ^ 2 * (-5 / 4) / (2 * (1 + (1 / 2 : ℝ) ^ 2)) := by
    norm_num
  refine ⟨0, 1, -5 / 4, 2, 1, 1 / 2, 0, 1 / 2, hk, one_ne_zero, by norm_num, by norm_num,
    hlam, hμ, fun t ↦ hasDerivAt_caseA31W hk one_ne_zero t,
    fun t ↦ hasDerivAt_caseA31U hk one_ne_zero (by norm_num) hlam hμ t, ?_⟩
  simp only [caseA31W_def, caseA31U_def, mul_zero, zero_add,
    TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero]
  norm_num

/-- Counterexample to the printed Case A.3 recovery formula `y₂'(t) = (y₁'(t) - α₀) / α₁` with an
extraneous overdot on `y₂` (`main.tex`, lines 2383–2385): on the global Case A.3.1 Jacobi elliptic
solution `(w, u)` (`α₀ = 0`, `α₁ = 1`, `β₀ = -5 / 4`, `β₁ = 2`, `lam = 1`, `μ = 1 / 2`, `ρ = 0`,
`k = 1 / 2`), `(deriv w 0 - α₀) / α₁ = u 0 = 1 / 2` whereas `u'(0) = 0`. -/
theorem caseA3_printed_recover_y₂_counterexample :
    ∃ (α₀ α₁ β₀ β₁ : ℝ) (y₁ y₂ : ℝ → ℝ),
      α₁ ≠ 0 ∧ β₀ ≠ 0 ∧ β₁ ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt y₁ (α₀ + α₁ * y₂ t) t) ∧
      (∀ t : ℝ, HasDerivAt y₂ (β₀ * y₁ t + β₁ * y₁ t ^ 3) t) ∧
      y₂ 0 = (deriv y₁ 0 - α₀) / α₁ ∧
      ¬ HasDerivAt y₂ ((deriv y₁ 0 - α₀) / α₁) 0 := by
  have hk : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hlam : (1 : ℝ) ^ 2 = -(1 * (-5 / 4)) / (1 + (1 / 2 : ℝ) ^ 2) := by norm_num
  have hμ : (1 / 2 : ℝ) ^ 2 = -2 * (1 / 2 : ℝ) ^ 2 * (-5 / 4) / (2 * (1 + (1 / 2 : ℝ) ^ 2)) := by
    norm_num
  let w := caseA31W 1 (1 / 2) 0 (1 / 2)
  let u := caseA31U 0 1 1 (1 / 2) 0 (1 / 2)
  have hw : ∀ t : ℝ, HasDerivAt w (0 + 1 * u t) t := fun t ↦ hasDerivAt_caseA31W hk one_ne_zero t
  have hu : ∀ t : ℝ, HasDerivAt u ((-5 / 4) * w t + 2 * w t ^ 3) t :=
    fun t ↦ hasDerivAt_caseA31U hk one_ne_zero (by norm_num) hlam hμ t
  refine ⟨0, 1, -5 / 4, 2, w, u, one_ne_zero, by norm_num, by norm_num, hw, hu,
    caseA3_recover_y₂ one_ne_zero (hw 0), ?_⟩
  intro hbad
  have heq := (hu 0).unique hbad
  rw [(hw 0).deriv] at heq
  simp only [w, u, caseA31W_def, caseA31U_def, mul_zero, zero_add,
    TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero] at heq
  norm_num at heq

/-- General energy conservation (first integral) for the Case A.3 second-order ODE
`y₁'' = α₁ * (β₀ * y₁ ^ (r - 1) + β₁ * y₁ ^ (2 * r - 1))` with `1 ≤ r` over any normed
`ℝ`-algebra field `𝕜` (in particular `ℝ` and `ℂ`):
`deriv y₁ s ^ 2 - (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r)` is constant on `uIcc 0 T`. -/
theorem caseA3_first_integral {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α₁ β₀ β₁ : 𝕜} {T : ℝ} {r : ℕ} (hr : 1 ≤ r) {y₁ : ℝ → 𝕜}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1))) s) :
    ∀ s ∈ Set.uIcc 0 T,
      deriv y₁ s ^ 2 - (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r) =
        deriv y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * β₀ + β₁ * y₁ 0 ^ r) := by
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrK : (r : 𝕜) ≠ 0 := by
    rw [← map_natCast (algebraMap ℝ 𝕜) r]
    exact fun heq ↦ hrR ((algebraMap ℝ 𝕜).injective (heq.trans (map_zero _).symm))
  let E : ℝ → 𝕜 := fun u ↦ deriv y₁ u ^ 2 - (α₁ / r) * y₁ u ^ r * (2 * β₀ + β₁ * y₁ u ^ r)
  have hE : ∀ u ∈ Set.uIcc 0 T, HasDerivAt E 0 u := by
    intro u hu
    have h1 := (hy₁'' u hu).pow 2
    have hpow1 := (hy₁ u hu).hasDerivAt.pow r
    have hpow2 := (hy₁ u hu).hasDerivAt.pow (2 * r)
    have hpot : HasDerivAt
        (fun v ↦ (α₁ / r) * y₁ v ^ r * (2 * β₀ + β₁ * y₁ v ^ r))
        (2 * deriv y₁ u * (α₁ * (β₀ * y₁ u ^ (r - 1) + β₁ * y₁ u ^ (2 * r - 1)))) u := by
      have hcomb := (hpow1.const_mul (2 * α₁ * β₀ / r)).add (hpow2.const_mul (α₁ * β₁ / r))
      convert hcomb using 1
      · ext v
        simp only [Pi.add_apply, Pi.pow_apply]
        have hsq : y₁ v ^ (2 * r) = y₁ v ^ r * y₁ v ^ r := by rw [two_mul, pow_add]
        rw [hsq]
        ring
      · push_cast
        field_simp [hrK]
    convert h1.sub hpot using 1
    ring
  intro s hs
  exact eq_of_hasDerivAt_zero_on_uIcc fun u hu ↦
    hE u (Set.uIcc_subset_uIcc Set.left_mem_uIcc hs hu)

/-- General hyperelliptic quadrature identity for Case A.3 (`1 ≤ r`): if `y₁` solves
`y₁'' = α₁ * (β₀ * y₁ ^ (r - 1) + β₁ * y₁ ^ (2 * r - 1))` on `uIcc 0 T` with `0 < deriv y₁ s`
on `uIcc 0 T`, then with `C = deriv y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * β₀ + β₁ * y₁ 0 ^ r)`,
`∫ y in y₁ 0..y₁ T, (√(C + (α₁ / r) * y ^ r * (2 * β₀ + β₁ * y ^ r)))⁻¹ = T`. -/
theorem caseA3_hyperelliptic_integral {α₁ β₀ β₁ T : ℝ} {r : ℕ} (hr : 1 ≤ r) {y₁ : ℝ → ℝ}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1))) s)
    (hpos : ∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s) :
    let C : ℝ := deriv y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * β₀ + β₁ * y₁ 0 ^ r)
    (∫ y in y₁ 0..y₁ T, (Real.sqrt (C + (α₁ / r) * y ^ r * (2 * β₀ + β₁ * y ^ r)))⁻¹) = T := by
  intro C
  have hcons := caseA3_first_integral hr hy₁ hy₁''
  let g : ℝ → ℝ := fun y ↦ (Real.sqrt (C + (α₁ / r) * y ^ r * (2 * β₀ + β₁ * y ^ r)))⁻¹
  have hcont : ContinuousOn y₁ (Set.uIcc 0 T) :=
    fun s hs ↦ (hy₁ s hs).continuousAt.continuousWithinAt
  have hcov : (∫ s in (0 : ℝ)..T, (g ∘ y₁) s * deriv y₁ s) = ∫ y in y₁ 0..y₁ T, g y :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hcont
      (fun s hs ↦ (hy₁ s (Set.Ioo_subset_Icc_self hs)).hasDerivAt)
      (fun s hs ↦ (hpos s (Set.Ioo_subset_Icc_self hs)).le)
  rw [← hcov]
  have heq : Set.EqOn (fun s ↦ (g ∘ y₁) s * deriv y₁ s) (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 T) := by
    intro s hs
    have hs_eq : C + (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r) = deriv y₁ s ^ 2 := by
      have h := hcons s hs
      dsimp only [C]
      linarith
    simp only [Function.comp_apply, g, hs_eq, Real.sqrt_sq (hpos s hs).le,
      inv_mul_cancel₀ (hpos s hs).ne']
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero]

private lemma complex_sq_cpow_half_eq_self {z : ℂ} (hz : 0 < z.re) :
    (z ^ 2) ^ (1 / 2 : ℂ) = z := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hsq_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
  have harg_abs : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have him : -(Real.pi) < (2 * Complex.log z).im ∧ (2 * Complex.log z).im ≤ Real.pi := by
    obtain ⟨hneg, hpos⟩ := abs_lt.mp harg_abs
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.log_im]
    constructor <;> linarith
  have hexp : z ^ 2 = Complex.exp (2 * Complex.log z) := by
    conv_lhs => rw [sq, ← Complex.exp_log hz_ne, ← Complex.exp_add]
    congr 1
    ring
  rw [Complex.cpow_def_of_ne_zero hsq_ne, hexp, Complex.log_exp him.1 him.2]
  have hhalf : 2 * Complex.log z * (1 / 2 : ℂ) = Complex.log z := by ring
  rw [hhalf, Complex.exp_log hz_ne]

/-- Complex principal-branch hyperelliptic quadrature identity for Case A.3 (`1 ≤ r`): if
`y₁ : ℝ → ℂ` solves `y₁'' = α₁ * (β₀ * y₁ ^ (r - 1) + β₁ * y₁ ^ (2 * r - 1))` on `uIcc 0 T`
with `0 < (deriv y₁ s).re` on `uIcc 0 T`, then with
`C = deriv y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * β₀ + β₁ * y₁ 0 ^ r)`,
`∫ s in 0..T, ((C + (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r)) ^ (1 / 2 : ℂ))⁻¹ *
  deriv y₁ s = T`. -/
theorem caseA3_hyperelliptic_integral_complex {α₁ β₀ β₁ : ℂ} {T : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {y₁ : ℝ → ℂ} (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1))) s)
    (hre : ∀ s ∈ Set.uIcc 0 T, 0 < (deriv y₁ s).re) :
    let C : ℂ := deriv y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * β₀ + β₁ * y₁ 0 ^ r)
    (∫ s in (0 : ℝ)..T,
      ((C + (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r)) ^ (1 / 2 : ℂ))⁻¹ *
        deriv y₁ s) = (T : ℂ) := by
  intro C
  have hcons := caseA3_first_integral hr hy₁ hy₁''
  have heq : Set.EqOn
      (fun s ↦ ((C + (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r)) ^ (1 / 2 : ℂ))⁻¹ *
        deriv y₁ s)
      (fun _ ↦ (1 : ℂ)) (Set.uIcc 0 T) := by
    intro s hs
    have hs_eq : C + (α₁ / r) * y₁ s ^ r * (2 * β₀ + β₁ * y₁ s ^ r) = deriv y₁ s ^ 2 := by
      have h := hcons s hs
      dsimp only [C]
      linear_combination -h
    have hz_ne : deriv y₁ s ≠ 0 := fun hz0 ↦ by
      have h := hre s hs
      simp [hz0] at h
    dsimp only
    rw [hs_eq, complex_sq_cpow_half_eq_self (hre s hs), inv_mul_cancel₀ hz_ne]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul, mul_one]

/-- Case A.3.2 first integral conservation (`r = 3`) over any normed `ℝ`-algebra field `𝕜`:
for `y₁'' = α₁ * (β₀ * y₁ ^ 2 + β₁ * y₁ ^ 5)`,
`deriv y₁ s ^ 2 - (α₁ / 3) * y₁ s ^ 3 * (2 * β₀ + β₁ * y₁ s ^ 3)` is constant on `uIcc 0 T`. -/
theorem caseA32_first_integral {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α₁ β₀ β₁ : 𝕜} {T : ℝ} {y₁ : ℝ → 𝕜}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 2 + β₁ * y₁ s ^ 5)) s) :
    ∀ s ∈ Set.uIcc 0 T,
      deriv y₁ s ^ 2 - (α₁ / 3) * y₁ s ^ 3 * (2 * β₀ + β₁ * y₁ s ^ 3) =
        deriv y₁ 0 ^ 2 - (α₁ / 3) * y₁ 0 ^ 3 * (2 * β₀ + β₁ * y₁ 0 ^ 3) := by
  simpa using caseA3_first_integral (r := 3) (by decide) hy₁ hy₁''

/-- Repaired Case A.3.2 hyperelliptic quadrature identity (`r = 3`): with
`C = deriv y₁ 0 ^ 2 - (α₁ / 3) * y₁ 0 ^ 3 * (2 * β₀ + β₁ * y₁ 0 ^ 3)` and `0 < deriv y₁` on
`uIcc 0 T`, `∫ y in y₁ 0..y₁ T, (√(C + (α₁ / 3) * y ^ 3 * (2 * β₀ + β₁ * y ^ 3)))⁻¹ = T`. -/
theorem caseA32_hyperelliptic_integral {α₁ β₀ β₁ T : ℝ} {y₁ : ℝ → ℝ}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 2 + β₁ * y₁ s ^ 5)) s)
    (hpos : ∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s) :
    let C : ℝ := deriv y₁ 0 ^ 2 - (α₁ / 3) * y₁ 0 ^ 3 * (2 * β₀ + β₁ * y₁ 0 ^ 3)
    (∫ y in y₁ 0..y₁ T, (Real.sqrt (C + (α₁ / 3) * y ^ 3 * (2 * β₀ + β₁ * y ^ 3)))⁻¹) = T := by
  simpa using caseA3_hyperelliptic_integral (r := 3) (by decide) hy₁ hy₁'' hpos

/-- Complex principal-branch Case A.3.2 hyperelliptic quadrature identity (`r = 3`). -/
theorem caseA32_hyperelliptic_integral_complex {α₁ β₀ β₁ : ℂ} {T : ℝ} {y₁ : ℝ → ℂ}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 2 + β₁ * y₁ s ^ 5)) s)
    (hre : ∀ s ∈ Set.uIcc 0 T, 0 < (deriv y₁ s).re) :
    let C : ℂ := deriv y₁ 0 ^ 2 - (α₁ / 3) * y₁ 0 ^ 3 * (2 * β₀ + β₁ * y₁ 0 ^ 3)
    (∫ s in (0 : ℝ)..T,
      ((C + (α₁ / 3) * y₁ s ^ 3 * (2 * β₀ + β₁ * y₁ s ^ 3)) ^ (1 / 2 : ℂ))⁻¹ *
        deriv y₁ s) = (T : ℂ) := by
  simpa using caseA3_hyperelliptic_integral_complex (r := 3) (by decide) hy₁ hy₁'' hre

private lemma caseA3_printed_const_counterexample_aux {r : ℕ} (hr : 3 ≤ r) :
    let α₁ : ℝ := 1
    let p : ℝ := ((r : ℝ) - 1)⁻¹
    let β₁ : ℝ := (r : ℝ) * p ^ 2
    let T : ℝ := 1 / 2
    let y₁ : ℝ → ℝ := fun t ↦ (1 - t) ^ (-p)
    let y₂ : ℝ → ℝ := fun t ↦ p * (1 - t) ^ (-p - 1)
    let CPrinted : ℝ := y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * 0 + β₁ * y₁ 0 ^ r)
    0 < T ∧ α₁ ≠ 0 ∧ β₁ ≠ 0 ∧
    (∀ s ∈ Set.uIcc 0 T, HasDerivAt y₁ (0 + α₁ * y₂ s) s) ∧
    (∀ s ∈ Set.uIcc 0 T, HasDerivAt y₂ (0 * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1)) s) ∧
    (∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (0 * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1))) s) ∧
    (∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s) ∧
    (∀ y ∈ Set.uIcc (y₁ 0) (y₁ T),
      0 < CPrinted + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)) ∧
    (∫ y in y₁ 0..y₁ T,
      (Real.sqrt (CPrinted + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)))⁻¹) ≠ T := by
  intro α₁ p β₁ T y₁ y₂ CPrinted
  have hrR : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hp_pos : 0 < p := inv_pos.mpr hr_sub
  have hp_le : p ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    dsimp only [p]
    rw [inv_le_comm₀ hr_sub (by norm_num)]
    norm_num; exact h2
  have hβ₁_pos : 0 < β₁ := by positivity
  have hrpow_y1 : ∀ s < (1 : ℝ), ∀ n : ℕ, y₁ s ^ n = (1 - s) ^ (-p * (n : ℝ)) := by
    intro s hs n
    have hpos : 0 < 1 - s := sub_pos.mpr hs
    dsimp only [y₁]
    rw [← Real.rpow_natCast ((1 - s) ^ (-p)) n, ← Real.rpow_mul hpos.le]
  have hy₁_lt : ∀ s < (1 : ℝ), HasDerivAt y₁ (0 + α₁ * y₂ s) s := by
    intro s hs
    have hpos : 0 < 1 - s := sub_pos.mpr hs
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hd := hsub.rpow_const (p := -p) (Or.inl hpos.ne')
    convert hd using 1
    dsimp only [α₁, y₂]; ring
  have hy₂_lt : ∀ s < (1 : ℝ), HasDerivAt y₂ (0 * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1)) s := by
    intro s hs
    have hpos : 0 < 1 - s := sub_pos.mpr hs
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hd := (hsub.rpow_const (p := -p - 1) (Or.inl hpos.ne')).const_mul p
    convert hd using 1
    · rw [zero_mul, zero_add, hrpow_y1 s hs (2 * r - 1)]
      have hexp : -p * ((2 * r - 1 : ℕ) : ℝ) = -p - 1 - 1 := by
        have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        dsimp only [p]
        field_simp [hr_sub.ne']
        ring
      have hcoeff : β₁ = p * ((-p - 1) * -1) := by
        dsimp only [β₁, p]
        field_simp [hr_sub.ne']
        ring
      rw [hexp, hcoeff]
      ring
  have hmem_lt : ∀ s ∈ Set.uIcc 0 T, s < 1 := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ T)] at hs
    have hs2 : s ≤ 1 / 2 := hs.2
    linarith
  have hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (0 * y₁ s ^ (r - 1) + β₁ * y₁ s ^ (2 * r - 1))) s := by
    intro s hs
    have hlt := hmem_lt s hs
    have hderiv_ev : deriv y₁ =ᶠ[nhds s] y₂ := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
      have h := (hy₁_lt u hu).deriv
      simpa [α₁] using h
    have h2 := (hy₂_lt s hlt).congr_of_eventuallyEq hderiv_ev
    simpa [α₁] using h2
  have hpos : ∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s := by
    intro s hs
    have hlt := hmem_lt s hs
    have hd : deriv y₁ s = y₂ s := by simpa [α₁] using (hy₁_lt s hlt).deriv
    rw [hd]
    have h1s : 0 < 1 - s := sub_pos.mpr hlt
    dsimp only [y₂]
    exact mul_pos hp_pos (Real.rpow_pos_of_pos h1s _)
  have hy₁0 : y₁ 0 = 1 := by simp [y₁]
  have hderiv0 : deriv y₁ 0 = p := by
    have hd : deriv y₁ 0 = y₂ 0 := by simpa [α₁] using (hy₁_lt 0 (by norm_num)).deriv
    simp [hd, y₂]
  have hC0 : deriv y₁ 0 ^ 2 - (α₁ / r) * y₁ 0 ^ r * (2 * 0 + β₁ * y₁ 0 ^ r) = 0 := by
    rw [hderiv0, hy₁0]
    dsimp only [α₁, β₁]
    have hr0 : (r : ℝ) ≠ 0 := by linarith
    field_simp [hr0]
    ring
  have hCPr_eq : CPrinted = 1 - p ^ 2 := by
    dsimp only [CPrinted]
    rw [hy₁0]
    dsimp only [α₁, β₁]
    have hr0 : (r : ℝ) ≠ 0 := by linarith
    field_simp [hr0]
    ring
  have hCPr_pos : 0 < CPrinted := by
    rw [hCPr_eq]
    nlinarith [hp_pos, hp_le]
  have hy₁T : 1 < y₁ T := by
    dsimp only [y₁, T]
    have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    exact Real.one_lt_rpow (by norm_num) hp_pos
  have huIcc_y : Set.uIcc (y₁ 0) (y₁ T) = Set.Icc (y₁ 0) (y₁ T) :=
    Set.uIcc_of_le (by rw [hy₁0]; exact hy₁T.le)
  have hrad_pos : ∀ y ∈ Set.uIcc (y₁ 0) (y₁ T),
      0 < (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r) := by
    intro y hy
    rw [huIcc_y, hy₁0] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hr0 : (0 : ℝ) < r := by linarith
    have hpow0 : 0 < y ^ r := pow_pos hy0 r
    have h1 : 0 < (α₁ / (r : ℝ)) * y ^ r := mul_pos (div_pos one_pos hr0) hpow0
    have h2 : 0 < 2 * (0 : ℝ) + β₁ * y ^ r := by linarith [mul_pos hβ₁_pos hpow0]
    exact mul_pos h1 h2
  have hCPr_rad_pos : ∀ y ∈ Set.uIcc (y₁ 0) (y₁ T),
      0 < CPrinted + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r) :=
    fun y hy ↦ add_pos hCPr_pos (hrad_pos y hy)
  refine ⟨by norm_num, one_ne_zero, hβ₁_pos.ne',
    fun s hs ↦ hy₁_lt s (hmem_lt s hs),
    fun s hs ↦ hy₂_lt s (hmem_lt s hs),
    hy₁'', hpos, hCPr_rad_pos, ?_⟩
  have htrue : (∫ y in y₁ 0..y₁ T,
      (Real.sqrt (0 + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)))⁻¹) = T := by
    have hi := caseA3_hyperelliptic_integral (α₁ := α₁) (β₀ := 0) (β₁ := β₁) (T := T)
      (by omega : 1 ≤ r)
      (fun s hs ↦ (hy₁_lt s (hmem_lt s hs)).differentiableAt)
      hy₁'' hpos
    dsimp only at hi
    rwa [hC0] at hi
  let gP : ℝ → ℝ := fun y ↦ (Real.sqrt (CPrinted + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)))⁻¹
  let gT : ℝ → ℝ := fun y ↦ (Real.sqrt (0 + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)))⁻¹
  have hgP_cont : ContinuousOn gP (Set.Icc (y₁ 0) (y₁ T)) := by
    refine (ContinuousOn.sqrt (by fun_prop)).inv₀ fun y hy ↦ ?_
    exact Real.sqrt_ne_zero'.mpr (hCPr_rad_pos y (huIcc_y ▸ hy))
  have hgT_cont : ContinuousOn gT (Set.Icc (y₁ 0) (y₁ T)) := by
    refine (ContinuousOn.sqrt (by fun_prop)).inv₀ fun y hy ↦ ?_
    rw [zero_add]
    exact Real.sqrt_ne_zero'.mpr (hrad_pos y (huIcc_y ▸ hy))
  have hlt_pt : ∀ y ∈ Set.Icc (y₁ 0) (y₁ T), gP y < gT y := by
    intro y hy
    have hr1 : 0 < (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r) := hrad_pos y (huIcc_y ▸ hy)
    have hlt_in : 0 + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r) <
        CPrinted + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r) := by linarith
    have hsq_pos : 0 < Real.sqrt (0 + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)) :=
      Real.sqrt_pos.mpr (by linarith)
    have hsq_lt : Real.sqrt (0 + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)) <
        Real.sqrt (CPrinted + (α₁ / r) * y ^ r * (2 * 0 + β₁ * y ^ r)) :=
      Real.sqrt_lt_sqrt (by linarith) hlt_in
    exact inv_strictAnti₀ hsq_pos hsq_lt
  have hlt_int : (∫ y in y₁ 0..y₁ T, gP y) < ∫ y in y₁ 0..y₁ T, gT y :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by rw [hy₁0]; exact hy₁T) hgP_cont hgT_cont
      (fun y hy ↦ (hlt_pt y (Set.Ioc_subset_Icc_self hy)).le)
      ⟨y₁ 0, Set.left_mem_Icc.mpr (by rw [hy₁0]; exact hy₁T.le),
        hlt_pt (y₁ 0) (Set.left_mem_Icc.mpr (by rw [hy₁0]; exact hy₁T.le))⟩
  rw [htrue] at hlt_int
  exact hlt_int.ne

/-- Non-degenerate counterexample (`β₁ ≠ 0`) to the printed Case A.3.2 integration constant
`C = y₁(0) ^ 2 - (α₁ / 3) * y₁(0) ^ 3 * (2 * β₀ + β₁ * y₁(0) ^ 3)`: with `α₀ = 0`, `α₁ = 1`,
`β₀ = 0`, `β₁ = 3 / 4`, `y₁(t) = (1 - t) ^ (-1 / 2)`, `y₂(t) = (1 / 2) * (1 - t) ^ (-3 / 2)`, and
`T = 1 / 2`, the Case A.3.2 system holds on `[0, T]` with `0 < deriv y₁` and positive radicand on
`[y₁ 0, y₁ T]`, yet the printed integral is strictly less than `T`. -/
theorem caseA32_printed_const_counterexample :
    ∃ (α₀ α₁ β₀ β₁ T : ℝ) (y₁ y₂ : ℝ → ℝ),
      let CPrinted : ℝ := y₁ 0 ^ 2 - (α₁ / 3) * y₁ 0 ^ 3 * (2 * β₀ + β₁ * y₁ 0 ^ 3)
      0 < T ∧ α₁ ≠ 0 ∧ β₁ ≠ 0 ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt y₁ (α₀ + α₁ * y₂ s) s) ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt y₂ (β₀ * y₁ s ^ 2 + β₁ * y₁ s ^ 5) s) ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 2 + β₁ * y₁ s ^ 5)) s) ∧
      (∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s) ∧
      (∀ y ∈ Set.uIcc (y₁ 0) (y₁ T),
        0 < CPrinted + (α₁ / 3) * y ^ 3 * (2 * β₀ + β₁ * y ^ 3)) ∧
      (∫ y in y₁ 0..y₁ T,
        (Real.sqrt (CPrinted + (α₁ / 3) * y ^ 3 * (2 * β₀ + β₁ * y ^ 3)))⁻¹) ≠ T := by
  obtain ⟨hT, hα₁, hβ₁, hy₁, hy₂, hy₁'', hpos, hrad, hne⟩ :=
    caseA3_printed_const_counterexample_aux (r := 3) (by decide)
  exact ⟨0, 1, 0, _, _, _, _, hT, hα₁, hβ₁, hy₁, hy₂, hy₁'', hpos,
    by simpa only [Nat.cast_ofNat] using hrad, by simpa only [Nat.cast_ofNat] using hne⟩

/-- Case A.3.3 first integral conservation (`r = 4`) over any normed `ℝ`-algebra field `𝕜`:
for `y₁'' = α₁ * (β₀ * y₁ ^ 3 + β₁ * y₁ ^ 7)`,
`deriv y₁ s ^ 2 - (α₁ / 4) * y₁ s ^ 4 * (2 * β₀ + β₁ * y₁ s ^ 4)` is constant on `uIcc 0 T`. -/
theorem caseA33_first_integral {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α₁ β₀ β₁ : 𝕜} {T : ℝ} {y₁ : ℝ → 𝕜}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 3 + β₁ * y₁ s ^ 7)) s) :
    ∀ s ∈ Set.uIcc 0 T,
      deriv y₁ s ^ 2 - (α₁ / 4) * y₁ s ^ 4 * (2 * β₀ + β₁ * y₁ s ^ 4) =
        deriv y₁ 0 ^ 2 - (α₁ / 4) * y₁ 0 ^ 4 * (2 * β₀ + β₁ * y₁ 0 ^ 4) := by
  simpa using caseA3_first_integral (r := 4) (by decide) hy₁ hy₁''

/-- Repaired Case A.3.3 hyperelliptic quadrature identity (`r = 4`): with
`C = deriv y₁ 0 ^ 2 - (α₁ / 4) * y₁ 0 ^ 4 * (2 * β₀ + β₁ * y₁ 0 ^ 4)` and `0 < deriv y₁` on
`uIcc 0 T`, `∫ y in y₁ 0..y₁ T, (√(C + (α₁ / 4) * y ^ 4 * (2 * β₀ + β₁ * y ^ 4)))⁻¹ = T`. -/
theorem caseA33_hyperelliptic_integral {α₁ β₀ β₁ T : ℝ} {y₁ : ℝ → ℝ}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 3 + β₁ * y₁ s ^ 7)) s)
    (hpos : ∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s) :
    let C : ℝ := deriv y₁ 0 ^ 2 - (α₁ / 4) * y₁ 0 ^ 4 * (2 * β₀ + β₁ * y₁ 0 ^ 4)
    (∫ y in y₁ 0..y₁ T, (Real.sqrt (C + (α₁ / 4) * y ^ 4 * (2 * β₀ + β₁ * y ^ 4)))⁻¹) = T := by
  simpa using caseA3_hyperelliptic_integral (r := 4) (by decide) hy₁ hy₁'' hpos

/-- Complex principal-branch Case A.3.3 hyperelliptic quadrature identity (`r = 4`). -/
theorem caseA33_hyperelliptic_integral_complex {α₁ β₀ β₁ : ℂ} {T : ℝ} {y₁ : ℝ → ℂ}
    (hy₁ : ∀ s ∈ Set.uIcc 0 T, DifferentiableAt ℝ y₁ s)
    (hy₁'' : ∀ s ∈ Set.uIcc 0 T,
      HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 3 + β₁ * y₁ s ^ 7)) s)
    (hre : ∀ s ∈ Set.uIcc 0 T, 0 < (deriv y₁ s).re) :
    let C : ℂ := deriv y₁ 0 ^ 2 - (α₁ / 4) * y₁ 0 ^ 4 * (2 * β₀ + β₁ * y₁ 0 ^ 4)
    (∫ s in (0 : ℝ)..T,
      ((C + (α₁ / 4) * y₁ s ^ 4 * (2 * β₀ + β₁ * y₁ s ^ 4)) ^ (1 / 2 : ℂ))⁻¹ *
        deriv y₁ s) = (T : ℂ) := by
  simpa using caseA3_hyperelliptic_integral_complex (r := 4) (by decide) hy₁ hy₁'' hre

/-- Non-degenerate counterexample (`β₁ ≠ 0`) to the printed Case A.3.3 integration constant
`C = y₁(0) ^ 2 - (α₁ / 4) * y₁(0) ^ 4 * (2 * β₀ + β₁ * y₁(0) ^ 4)`: with `α₀ = 0`, `α₁ = 1`,
`β₀ = 0`, `β₁ = 4 / 9`, `y₁(t) = (1 - t) ^ (-1 / 3)`, `y₂(t) = (1 / 3) * (1 - t) ^ (-4 / 3)`, and
`T = 1 / 2`, the Case A.3.3 system holds on `[0, T]` with `0 < deriv y₁` and positive radicand on
`[y₁ 0, y₁ T]`, yet the printed integral is strictly less than `T`. -/
theorem caseA33_printed_const_counterexample :
    ∃ (α₀ α₁ β₀ β₁ T : ℝ) (y₁ y₂ : ℝ → ℝ),
      let CPrinted : ℝ := y₁ 0 ^ 2 - (α₁ / 4) * y₁ 0 ^ 4 * (2 * β₀ + β₁ * y₁ 0 ^ 4)
      0 < T ∧ α₁ ≠ 0 ∧ β₁ ≠ 0 ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt y₁ (α₀ + α₁ * y₂ s) s) ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt y₂ (β₀ * y₁ s ^ 3 + β₁ * y₁ s ^ 7) s) ∧
      (∀ s ∈ Set.uIcc 0 T, HasDerivAt (deriv y₁) (α₁ * (β₀ * y₁ s ^ 3 + β₁ * y₁ s ^ 7)) s) ∧
      (∀ s ∈ Set.uIcc 0 T, 0 < deriv y₁ s) ∧
      (∀ y ∈ Set.uIcc (y₁ 0) (y₁ T),
        0 < CPrinted + (α₁ / 4) * y ^ 4 * (2 * β₀ + β₁ * y ^ 4)) ∧
      (∫ y in y₁ 0..y₁ T,
        (Real.sqrt (CPrinted + (α₁ / 4) * y ^ 4 * (2 * β₀ + β₁ * y ^ 4)))⁻¹) ≠ T := by
  obtain ⟨hT, hα₁, hβ₁, hy₁, hy₂, hy₁'', hpos, hrad, hne⟩ :=
    caseA3_printed_const_counterexample_aux (r := 4) (by decide)
  exact ⟨0, 1, 0, _, _, _, _, hT, hα₁, hβ₁, hy₁, hy₂, hy₁'', hpos,
    by simpa only [Nat.cast_ofNat] using hrad, by simpa only [Nat.cast_ofNat] using hne⟩

end Papers.arxiv_1904_00496

end

