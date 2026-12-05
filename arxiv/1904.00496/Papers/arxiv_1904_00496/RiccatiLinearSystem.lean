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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangular Linear-in-`y₂` Systems, Riccati Solutions, and Remark A.2-1 (`arXiv:1904.00496v1`)

Case A.2 and Remark A.2-1 of Appendix A of `arXiv:1904.00496v1`: integrating factor, homogeneous
and variation-of-parameters solutions, explicit hyperbolic-tangent Riccati ($L = 2$) solution,
Remark A.2-1 explicit initial-value solution and quadratic recovery, and counterexamples to the two
printed Case A.2 discrepancies, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.caseA2Factor`, `Papers.arxiv_1904_00496.caseA2SolHom`,
  `Papers.arxiv_1904_00496.caseA2Sol`, `Papers.arxiv_1904_00496.hasDerivAt_caseA2SolHom`,
  `Papers.arxiv_1904_00496.hasDerivAt_caseA2Sol`.
- `Papers.arxiv_1904_00496.riccatiTanhSol`, `Papers.arxiv_1904_00496.hasDerivAt_riccatiTanhSol`,
  `Papers.arxiv_1904_00496.caseA2_printed_riccati_counterexample`.
- `Papers.arxiv_1904_00496.remarkA21Y1`, `Papers.arxiv_1904_00496.remarkA21Y2`,
  `Papers.arxiv_1904_00496.hasDerivAt_remarkA21Y1`,
  `Papers.arxiv_1904_00496.hasDerivAt_remarkA21Y2`,
  `Papers.arxiv_1904_00496.section5_to_remarkA21_ode`,
  `Papers.arxiv_1904_00496.remarkA21_printed_gamma2_counterexample`,
  `Papers.arxiv_1904_00496.remarkA21_quadratic_recovery`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Appendix A, Case A.2,
, , Remark A.2-1 ; lines 2206–2351).

## Formalization Notes

- Case A.2 $L = 2$ Riccati formula, lines 2281–2287 (`arXiv:1904.00496v1`): swaps `α₁` and `Δ`,
  flips the sign on `2 α₀`, and omits `1 / 2` in `tanh(Δ t / 2)`
  (`hasDerivAt_riccatiTanhSol`, `caseA2_printed_riccati_counterexample`).
- Remark A.2-1 sign of `γ₂`, lines 2317–2334 (`arXiv:1904.00496v1`): `γ₂ = -3 b₂` rather than
  `3 b₂` (`section5_to_remarkA21_ode`, `remarkA21_printed_gamma2_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_1904_00496

open scoped Interval

private lemma hasDerivAt_real_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  convert hdiv using 1
  · ext t
    exact Real.tanh_eq_sinh_div_cosh t
  · rw [Real.tanh_eq_sinh_div_cosh]
    have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [hc]

private lemma hasDerivAt_real_tanh_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.tanh (f s)) ((1 - Real.tanh (f t) ^ 2) * f') t :=
  HasDerivAt.comp t (hasDerivAt_real_tanh (f t)) hf


/-! ### Case A.2 and Remark A.2-1: Integrating factors, Riccati ODE, and quadratic recovery -/

/-- Integrating factor `F(t) = exp (∫ s in 0..t, ∑ l : Fin L, β l * y₁ s ^ l)` for Case A.2. -/
def caseA2Factor (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (∫ s in (0 : ℝ)..t, ∑ l : Fin L, β l * y₁ s ^ (l : ℕ))

theorem caseA2Factor_def (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) (t : ℝ) :
    caseA2Factor L β y₁ t =
      Complex.exp (∫ s in (0 : ℝ)..t, ∑ l : Fin L, β l * y₁ s ^ (l : ℕ)) := by
  rfl

@[simp]
theorem caseA2Factor_zero (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) :
    caseA2Factor L β y₁ 0 = 1 := by
  simp [caseA2Factor]

/-- The Case A.2 integrating factor `caseA2Factor` never vanishes. -/
theorem caseA2Factor_ne_zero (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) (t : ℝ) :
    caseA2Factor L β y₁ t ≠ 0 :=
  Complex.exp_ne_zero _

/-- For continuous `y₁`, the Case A.2 integrating factor satisfies
`F'(t) = F(t) * ∑ l : Fin L, β l * y₁ t ^ l`. -/
theorem hasDerivAt_caseA2Factor {L : ℕ} (β : Fin L → ℂ) {y₁ : ℝ → ℂ} (hy₁ : Continuous y₁)
    (t : ℝ) :
    HasDerivAt (caseA2Factor L β y₁)
      (caseA2Factor L β y₁ t * ∑ l : Fin L, β l * y₁ t ^ (l : ℕ)) t := by
  have hcont : Continuous (fun s ↦ ∑ l : Fin L, β l * y₁ s ^ (l : ℕ)) := by fun_prop
  have hint : HasDerivAt
      (fun u ↦ ∫ s in (0 : ℝ)..u, ∑ l : Fin L, β l * y₁ s ^ (l : ℕ))
      (∑ l : Fin L, β l * y₁ t ^ (l : ℕ)) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  exact hint.cexp

/-- For continuous `y₁`, the Case A.2 integrating factor `caseA2Factor L β y₁` is continuous. -/
theorem continuous_caseA2Factor {L : ℕ} (β : Fin L → ℂ) {y₁ : ℝ → ℂ} (hy₁ : Continuous y₁) :
    Continuous (caseA2Factor L β y₁) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_caseA2Factor β hy₁ t).continuousAt

/-- Homogeneous Case A.2 solution `y₂(t) = y₂₀ * F(t)`. -/
def caseA2SolHom (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) (y₂₀ : ℂ) (t : ℝ) : ℂ :=
  y₂₀ * caseA2Factor L β y₁ t

theorem caseA2SolHom_def (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) (y₂₀ : ℂ) (t : ℝ) :
    caseA2SolHom L β y₁ y₂₀ t = y₂₀ * caseA2Factor L β y₁ t := by
  rfl

@[simp]
theorem caseA2SolHom_zero (L : ℕ) (β : Fin L → ℂ) (y₁ : ℝ → ℂ) (y₂₀ : ℂ) :
    caseA2SolHom L β y₁ y₂₀ 0 = y₂₀ := by
  simp [caseA2SolHom]

/-- For continuous `y₁`, the homogeneous Case A.2 solution satisfies
`y₂'(t) = y₂(t) * ∑ l : Fin L, β l * y₁ t ^ l`. -/
theorem hasDerivAt_caseA2SolHom {L : ℕ} (β : Fin L → ℂ) {y₁ : ℝ → ℂ} (hy₁ : Continuous y₁)
    (y₂₀ : ℂ) (t : ℝ) :
    HasDerivAt (caseA2SolHom L β y₁ y₂₀)
      (caseA2SolHom L β y₁ y₂₀ t * ∑ l : Fin L, β l * y₁ t ^ (l : ℕ)) t := by
  convert (hasDerivAt_caseA2Factor β hy₁ t).const_mul y₂₀ using 1
  · ext s
    rfl
  · rw [caseA2SolHom_def, mul_assoc]

/-- Inhomogeneous Case A.2 variation-of-parameters solution. -/
def caseA2Sol (L r : ℕ) (β : Fin L → ℂ) (γ : ℕ → ℂ) (y₁ : ℝ → ℂ) (y₂₀ : ℂ) (t : ℝ) : ℂ :=
  caseA2Factor L β y₁ t *
    (y₂₀ + ∫ s in (0 : ℝ)..t,
      (caseA2Factor L β y₁ s)⁻¹ * ∑ l ∈ Finset.range (L + 1), γ l * y₁ s ^ (l + r - 1))

theorem caseA2Sol_def (L r : ℕ) (β : Fin L → ℂ) (γ : ℕ → ℂ) (y₁ : ℝ → ℂ) (y₂₀ : ℂ) (t : ℝ) :
    caseA2Sol L r β γ y₁ y₂₀ t =
      caseA2Factor L β y₁ t *
        (y₂₀ + ∫ s in (0 : ℝ)..t,
          (caseA2Factor L β y₁ s)⁻¹ * ∑ l ∈ Finset.range (L + 1), γ l * y₁ s ^ (l + r - 1)) := by
  rfl

@[simp]
theorem caseA2Sol_zero (L r : ℕ) (β : Fin L → ℂ) (γ : ℕ → ℂ) (y₁ : ℝ → ℂ) (y₂₀ : ℂ) :
    caseA2Sol L r β γ y₁ y₂₀ 0 = y₂₀ := by
  simp [caseA2Sol]

/-- Variation-of-parameters derivative theorem for Case A.2: for continuous `y₁` and `1 ≤ r`,
`caseA2Sol L r β γ y₁ y₂₀` solves the linear inhomogeneous ODE
`y₂'(t) = y₂(t) * ∑ l, β l * y₁(t) ^ l + ∑ l ≤ L, γ l * y₁(t) ^ (l + (r - 1))`. -/
theorem hasDerivAt_caseA2Sol {L r : ℕ} (hr : 1 ≤ r) (β : Fin L → ℂ) (γ : ℕ → ℂ)
    {y₁ : ℝ → ℂ} (hy₁ : Continuous y₁) (y₂₀ : ℂ) (t : ℝ) :
    HasDerivAt (caseA2Sol L r β γ y₁ y₂₀)
      (caseA2Sol L r β γ y₁ y₂₀ t * (∑ l : Fin L, β l * y₁ t ^ (l : ℕ)) +
        ∑ l ∈ Finset.range (L + 1), γ l * y₁ t ^ (l + (r - 1))) t := by
  have hF_cont : Continuous (caseA2Factor L β y₁) := continuous_caseA2Factor β hy₁
  have hsum_cont : Continuous (fun s ↦ ∑ l ∈ Finset.range (L + 1), γ l * y₁ s ^ (l + r - 1)) := by
    fun_prop
  have hg_cont : Continuous (fun s ↦
      (caseA2Factor L β y₁ s)⁻¹ * ∑ l ∈ Finset.range (L + 1), γ l * y₁ s ^ (l + r - 1)) :=
    (hF_cont.inv₀ fun s ↦ caseA2Factor_ne_zero L β y₁ s).mul hsum_cont
  have hint : HasDerivAt
      (fun u ↦ y₂₀ + ∫ s in (0 : ℝ)..u,
        (caseA2Factor L β y₁ s)⁻¹ * ∑ l ∈ Finset.range (L + 1), γ l * y₁ s ^ (l + r - 1))
      ((caseA2Factor L β y₁ t)⁻¹ * ∑ l ∈ Finset.range (L + 1), γ l * y₁ t ^ (l + r - 1)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add y₂₀
  have hmul := (hasDerivAt_caseA2Factor β hy₁ t).mul hint
  convert hmul using 1
  · ext s
    rfl
  · have hFne : caseA2Factor L β y₁ t ≠ 0 := caseA2Factor_ne_zero L β y₁ t
    have hpow_eq :
        (∑ l ∈ Finset.range (L + 1), γ l * y₁ t ^ (l + (r - 1))) =
          ∑ l ∈ Finset.range (L + 1), γ l * y₁ t ^ (l + r - 1) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Nat.add_sub_assoc hr l]
    rw [caseA2Sol_def, hpow_eq, ← mul_assoc (caseA2Factor L β y₁ t) (caseA2Factor L β y₁ t)⁻¹,
      mul_inv_cancel₀ hFne, one_mul]
    ring

/-- Repaired explicit hyperbolic-tangent solution of the `L = 2` Riccati ODE
`y' = α₀ + α₁ * y + α₂ * y ^ 2` with discriminant `Δ ^ 2 = α₁ ^ 2 - 4 * α₀ * α₂`. -/
def riccatiTanhSol (α₀ α₁ α₂ Δ y₀ t : ℝ) : ℝ :=
  (y₀ * (Δ + α₁ * Real.tanh (Δ * t / 2)) + 2 * α₀ * Real.tanh (Δ * t / 2)) /
    (Δ - (2 * α₂ * y₀ + α₁) * Real.tanh (Δ * t / 2))

theorem riccatiTanhSol_def (α₀ α₁ α₂ Δ y₀ t : ℝ) :
    riccatiTanhSol α₀ α₁ α₂ Δ y₀ t =
      (y₀ * (Δ + α₁ * Real.tanh (Δ * t / 2)) + 2 * α₀ * Real.tanh (Δ * t / 2)) /
        (Δ - (2 * α₂ * y₀ + α₁) * Real.tanh (Δ * t / 2)) := by
  rfl

/-- At `t = 0`, `riccatiTanhSol` recovers the initial value `y₀` whenever `Δ ≠ 0`. -/
theorem riccatiTanhSol_zero {α₀ α₁ α₂ Δ y₀ : ℝ} (hΔ : Δ ≠ 0) :
    riccatiTanhSol α₀ α₁ α₂ Δ y₀ 0 = y₀ := by
  simp [riccatiTanhSol, mul_div_cancel_right₀ y₀ hΔ]

/-- Repaired Case A.2 (`L = 2`) Riccati theorem: for `Δ ^ 2 = α₁ ^ 2 - 4 * α₀ * α₂` and nonzero
denominator, `riccatiTanhSol α₀ α₁ α₂ Δ y₀` solves `y' = α₀ + α₁ * y + α₂ * y ^ 2`. -/
theorem hasDerivAt_riccatiTanhSol {α₀ α₁ α₂ Δ y₀ t : ℝ}
    (hΔ : Δ ^ 2 = α₁ ^ 2 - 4 * α₀ * α₂)
    (hden : Δ - (2 * α₂ * y₀ + α₁) * Real.tanh (Δ * t / 2) ≠ 0) :
    HasDerivAt (riccatiTanhSol α₀ α₁ α₂ Δ y₀)
      (α₀ + α₁ * riccatiTanhSol α₀ α₁ α₂ Δ y₀ t +
        α₂ * riccatiTanhSol α₀ α₁ α₂ Δ y₀ t ^ 2) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Δ * s / 2) (Δ / 2) t := by
    simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul Δ).div_const 2
  have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh (Δ * s / 2))
      ((1 - Real.tanh (Δ * t / 2) ^ 2) * (Δ / 2)) t :=
    hasDerivAt_real_tanh_comp harg
  have hnum : HasDerivAt
      (fun s : ℝ ↦ y₀ * (Δ + α₁ * Real.tanh (Δ * s / 2)) + 2 * α₀ * Real.tanh (Δ * s / 2))
      ((y₀ * α₁ + 2 * α₀) * ((1 - Real.tanh (Δ * t / 2) ^ 2) * (Δ / 2))) t := by
    have h1 := ((htanh.const_mul α₁).const_add Δ).const_mul y₀
    have h2 := htanh.const_mul (2 * α₀)
    convert h1.add h2 using 1
    ring
  have hdenom : HasDerivAt
      (fun s : ℝ ↦ Δ - (2 * α₂ * y₀ + α₁) * Real.tanh (Δ * s / 2))
      (-((2 * α₂ * y₀ + α₁) * ((1 - Real.tanh (Δ * t / 2) ^ 2) * (Δ / 2)))) t := by
    simpa using (htanh.const_mul (2 * α₂ * y₀ + α₁)).const_sub Δ
  have hdiv := hnum.div hdenom hden
  convert hdiv using 1
  · ext s
    rfl
  · rw [riccatiTanhSol_def]
    set T := Real.tanh (Δ * t / 2)
    set D := Δ - (2 * α₂ * y₀ + α₁) * T
    have hD : D ≠ 0 := hden
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have hnum_eq :
        (α₀ + α₁ * ((y₀ * (Δ + α₁ * T) + 2 * α₀ * T) / D) +
            α₂ * ((y₀ * (Δ + α₁ * T) + 2 * α₀ * T) / D) ^ 2) * D ^ 2 =
          ((y₀ * α₁ + 2 * α₀) * ((1 - T ^ 2) * (Δ / 2)) * D -
            (y₀ * (Δ + α₁ * T) + 2 * α₀ * T) *
              -((2 * α₂ * y₀ + α₁) * ((1 - T ^ 2) * (Δ / 2)))) := by
      field_simp [hD]
      simp only [D]
      linear_combination (2 * T ^ 2 * (α₀ + α₁ * y₀ + α₂ * y₀ ^ 2)) * hΔ
    exact (eq_div_iff hD2).mpr hnum_eq

/-- Counterexample to the printed Case A.2 Riccati formula: for `α₀ = 1`, `α₁ = 5`, `α₂ = 1`,
`Δ = √21`, and `y₀ = 0`, the printed rational `tanh` function has derivative `-2 * √21 / 5` at
`t = 0`, whereas `α₀ + α₁ * y(0) + α₂ * y(0) ^ 2 = 1`. -/
theorem caseA2_printed_riccati_counterexample :
    ∃ (α₀ α₁ α₂ Δ y₀ t : ℝ),
      let yPrinted : ℝ → ℝ := fun s ↦
        (y₀ * (1 + (Δ / α₁) * Real.tanh (Δ * s)) - 2 * (α₀ / α₁) * Real.tanh (Δ * s)) /
          (1 - ((2 * α₂ * y₀ + Δ) / α₁) * Real.tanh (Δ * s))
      α₀ ≠ 0 ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ Δ ≠ 0 ∧
      Δ ^ 2 = α₁ ^ 2 - 4 * α₀ * α₂ ∧
      1 - ((2 * α₂ * y₀ + Δ) / α₁) * Real.tanh (Δ * t) ≠ 0 ∧
      yPrinted 0 = y₀ ∧
      ¬ HasDerivAt yPrinted (α₀ + α₁ * yPrinted t + α₂ * yPrinted t ^ 2) t := by
  refine ⟨1, 5, 1, Real.sqrt 21, 0, 0, by norm_num, by norm_num, by norm_num,
    by positivity, ?_, by simp, by simp, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · intro h
    have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh (Real.sqrt 21 * s)) (Real.sqrt 21) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt 21 * s) (Real.sqrt 21) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt 21)
      simpa using hasDerivAt_real_tanh_comp harg
    have hnum : HasDerivAt
        (fun s : ℝ ↦ (0 : ℝ) * (1 + (Real.sqrt 21 / 5) * Real.tanh (Real.sqrt 21 * s)) -
          2 * (1 / 5) * Real.tanh (Real.sqrt 21 * s))
        (-(2 / 5 * Real.sqrt 21)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(2 / 5 * Real.tanh (Real.sqrt 21 * s)))
          (-(2 / 5 * Real.sqrt 21)) 0 := (htanh.const_mul (2 / 5)).neg
      convert h1 using 1
      ext s
      ring
    have hden : HasDerivAt
        (fun s : ℝ ↦ (1 : ℝ) - ((2 * 1 * 0 + Real.sqrt 21) / 5) * Real.tanh (Real.sqrt 21 * s))
        (-((Real.sqrt 21 / 5) * Real.sqrt 21)) 0 := by
      have h1 := (htanh.const_mul (Real.sqrt 21 / 5)).const_sub 1
      convert h1 using 1
      ext s
      ring
    have hact := hnum.div hden (by simp)
    have heq := hact.unique h
    have hpos : (0 : ℝ) < 2 / 5 * Real.sqrt 21 := by positivity
    simp only [mul_zero, Real.tanh_zero, zero_mul, sub_zero, div_one, zero_pow two_ne_zero,
      add_zero] at heq
    linarith

/-- Explicit solution `y₁(t) = y₁₀ / (1 - α₂ * y₁₀ * t)` of `y₁' = α₂ * y₁ ^ 2`
(Remark A.2-1). -/
def remarkA21Y1 (α₂ y₁₀ t : ℝ) : ℝ :=
  y₁₀ / (1 - α₂ * y₁₀ * t)

theorem remarkA21Y1_def (α₂ y₁₀ t : ℝ) :
    remarkA21Y1 α₂ y₁₀ t = y₁₀ / (1 - α₂ * y₁₀ * t) := by
  rfl

@[simp]
theorem remarkA21Y1_zero (α₂ y₁₀ : ℝ) : remarkA21Y1 α₂ y₁₀ 0 = y₁₀ := by
  simp [remarkA21Y1]

/-- `remarkA21Y1` solves `y₁' = α₂ * y₁ ^ 2` wherever `1 - α₂ * y₁₀ * t ≠ 0`. -/
theorem hasDerivAt_remarkA21Y1 {α₂ y₁₀ t : ℝ} (hden : 1 - α₂ * y₁₀ * t ≠ 0) :
    HasDerivAt (remarkA21Y1 α₂ y₁₀) (α₂ * remarkA21Y1 α₂ y₁₀ t ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - α₂ * y₁₀ * s) (-(α₂ * y₁₀)) t := by
    simpa using ((hasDerivAt_id t).const_mul (α₂ * y₁₀)).const_sub 1
  have hq := (hasDerivAt_const t y₁₀).div hd hden
  convert hq using 1
  · ext s
    rfl
  · rw [remarkA21Y1_def]
    field_simp [hden]
    ring

/-- General explicit solution `y₂(t)` of the Remark A.2-1 system
`y₁' = α₂ * y₁ ^ 2`, `y₂' = β₂ * y₂ * y₁ + γ₂ * y₁ ^ 3`. -/
def remarkA21Y2 (α₂ β₂ γ₂ y₁₀ y₂₀ t : ℝ) : ℝ :=
  (y₂₀ - (γ₂ / (2 * α₂ - β₂)) * y₁₀ ^ 2) * (1 - α₂ * y₁₀ * t) ^ (-β₂ / α₂) +
    (γ₂ / (2 * α₂ - β₂)) * remarkA21Y1 α₂ y₁₀ t ^ 2

theorem remarkA21Y2_def (α₂ β₂ γ₂ y₁₀ y₂₀ t : ℝ) :
    remarkA21Y2 α₂ β₂ γ₂ y₁₀ y₂₀ t =
      (y₂₀ - (γ₂ / (2 * α₂ - β₂)) * y₁₀ ^ 2) * (1 - α₂ * y₁₀ * t) ^ (-β₂ / α₂) +
        (γ₂ / (2 * α₂ - β₂)) * remarkA21Y1 α₂ y₁₀ t ^ 2 := by
  rfl

@[simp]
theorem remarkA21Y2_zero (α₂ β₂ γ₂ y₁₀ y₂₀ : ℝ) :
    remarkA21Y2 α₂ β₂ γ₂ y₁₀ y₂₀ 0 = y₂₀ := by
  simp [remarkA21Y2]

/-- For `α₂ ≠ 0`, `2 * α₂ - β₂ ≠ 0`, and `0 < 1 - α₂ * y₁₀ * t`, `remarkA21Y2` solves
`y₂' = β₂ * y₂ * y₁ + γ₂ * y₁ ^ 3`. -/
theorem hasDerivAt_remarkA21Y2 {α₂ β₂ γ₂ y₁₀ y₂₀ t : ℝ} (hα₂ : α₂ ≠ 0)
    (hnonres : 2 * α₂ - β₂ ≠ 0) (hpos : 0 < 1 - α₂ * y₁₀ * t) :
    HasDerivAt (remarkA21Y2 α₂ β₂ γ₂ y₁₀ y₂₀)
      (β₂ * remarkA21Y2 α₂ β₂ γ₂ y₁₀ y₂₀ t * remarkA21Y1 α₂ y₁₀ t +
        γ₂ * remarkA21Y1 α₂ y₁₀ t ^ 3) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ 1 - α₂ * y₁₀ * s) (-(α₂ * y₁₀)) t := by
    simpa using ((hasDerivAt_id t).const_mul (α₂ * y₁₀)).const_sub 1
  have h1 := (hu.rpow_const (p := -β₂ / α₂) (Or.inl hpos.ne')).const_mul
    (y₂₀ - (γ₂ / (2 * α₂ - β₂)) * y₁₀ ^ 2)
  have h2 := ((hasDerivAt_remarkA21Y1 hpos.ne').pow 2).const_mul (γ₂ / (2 * α₂ - β₂))
  have hadd := h1.add h2
  convert hadd using 1
  · ext s
    rfl
  · set u := 1 - α₂ * y₁₀ * t with hu_def
    have hur : u ^ (-β₂ / α₂ - 1) = u ^ (-β₂ / α₂) / u := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [remarkA21Y2_def, remarkA21Y1_def, ← hu_def, hur]
    have hu_ne : u ≠ 0 := hpos.ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hα₂, hnonres, hu_ne]
    ring

/-- Specialization of `remarkA21Y2` with the sign `γ₂ = 3 * b₂` printed in Remark A.2-1: for
`α₂ = -(a₂ + 4 * b₂)`, `β₂ = -2 * a₂`, and `b₂ ≠ 0`, the quadratic coefficient equals `-3 / 8`. -/
theorem remarkA21Y2_printed_sign {a₂ b₂ y₁₀ y₂₀ t : ℝ} (hb₂ : b₂ ≠ 0) :
    remarkA21Y2 (-(a₂ + 4 * b₂)) (-2 * a₂) (3 * b₂) y₁₀ y₂₀ t =
      (y₂₀ + (3 / 8 : ℝ) * y₁₀ ^ 2) *
        (1 - (-(a₂ + 4 * b₂)) * y₁₀ * t) ^ (-(-2 * a₂) / (-(a₂ + 4 * b₂))) -
        (3 / 8 : ℝ) * remarkA21Y1 (-(a₂ + 4 * b₂)) y₁₀ t ^ 2 := by
  have hcoeff : (3 * b₂) / (2 * -(a₂ + 4 * b₂) - -2 * a₂) = -(3 / 8 : ℝ) := by
    field_simp [hb₂]
    ring
  rw [remarkA21Y2_def, hcoeff]
  ring

/-- Specialization of `remarkA21Y2` with the sign `γ₂ = -3 * b₂` arising from the homogeneous
quadratic system of Section 5 (Model 4.3): for `α₂ = -(a₂ + 4 * b₂)`, `β₂ = -2 * a₂`, and
`b₂ ≠ 0`, the quadratic coefficient equals `+3 / 8`. -/
theorem remarkA21Y2_section5_sign {a₂ b₂ y₁₀ y₂₀ t : ℝ} (hb₂ : b₂ ≠ 0) :
    remarkA21Y2 (-(a₂ + 4 * b₂)) (-2 * a₂) (-3 * b₂) y₁₀ y₂₀ t =
      (y₂₀ - (3 / 8 : ℝ) * y₁₀ ^ 2) *
        (1 - (-(a₂ + 4 * b₂)) * y₁₀ * t) ^ (-(-2 * a₂) / (-(a₂ + 4 * b₂))) +
        (3 / 8 : ℝ) * remarkA21Y1 (-(a₂ + 4 * b₂)) y₁₀ t ^ 2 := by
  have hcoeff : (-3 * b₂) / (2 * -(a₂ + 4 * b₂) - -2 * a₂) = (3 / 8 : ℝ) := by
    field_simp [hb₂]
    ring
  rw [remarkA21Y2_def, hcoeff]

/-- Derivation of the Remark A.2-1 system from the homogeneous quadratic ODEs
`xₙ' = (a₂ * xₙ + b₂ * X) * X` (`X = 3 * x₁ + x₂`), showing that `y₁ = -X` and
`y₂ = 3 * x₁ * (x₁ + x₂)` satisfy `y₁' = -(a₂ + 4 * b₂) * y₁ ^ 2` and
`y₂' = -2 * a₂ * y₂ * y₁ + (-3 * b₂) * y₁ ^ 3`. -/
theorem section5_to_remarkA21_ode {a₂ b₂ t : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hx₁ : HasDerivAt x₁ ((a₂ * x₁ t + b₂ * (3 * x₁ t + x₂ t)) * (3 * x₁ t + x₂ t)) t)
    (hx₂ : HasDerivAt x₂ ((a₂ * x₂ t + b₂ * (3 * x₁ t + x₂ t)) * (3 * x₁ t + x₂ t)) t) :
    HasDerivAt (fun s ↦ -(3 * x₁ s + x₂ s))
        (-(a₂ + 4 * b₂) * (-(3 * x₁ t + x₂ t)) ^ 2) t ∧
      HasDerivAt (fun s ↦ 3 * x₁ s * (x₁ s + x₂ s))
        ((-2 * a₂) * (3 * x₁ t * (x₁ t + x₂ t)) * (-(3 * x₁ t + x₂ t)) +
          (-3 * b₂) * (-(3 * x₁ t + x₂ t)) ^ 3) t := by
  constructor
  · have h := ((hx₁.const_mul 3).add hx₂).neg
    convert h using 1
    ring
  · have h := (hx₁.const_mul 3).mul (hx₁.add hx₂)
    convert h using 1
    simp only [Pi.add_apply]
    ring

/-- Non-coalescent counterexample showing that Remark A.2-1's printed `γ₂ = 3 * b₂` (and the
resulting `±3/8` solution formula) disagrees with the homogeneous quadratic system of Section 5
when `b₂ ≠ 0`: taking `a₂ = 0`, `b₂ = 1`, `x₁(s) = (4 * (1 - 4 * s))⁻¹ + 1`, and
`x₂(s) = (4 * (1 - 4 * s))⁻¹ - 3` gives an exact solution on `s < 1 / 6` with distinct nonzero
zeros `x₁ s ≠ x₂ s`, `x₁ s ≠ 0`, `x₂ s ≠ 0` whose `y₂` satisfies `γ₂ = -3`, violating `γ₂ = 3` at
`t = 0` and disagreeing with `remarkA21Y2 (-4) 0 3` at `t = 1 / 8`. -/
theorem remarkA21_printed_gamma2_counterexample :
    ∃ (a₂ b₂ : ℝ) (x₁ x₂ : ℝ → ℝ),
      let y₁ : ℝ → ℝ := fun s ↦ -(3 * x₁ s + x₂ s)
      let y₂ : ℝ → ℝ := fun s ↦ 3 * x₁ s * (x₁ s + x₂ s)
      let α₂ : ℝ := -(a₂ + 4 * b₂)
      let β₂ : ℝ := -2 * a₂
      b₂ ≠ 0 ∧
      (∀ s < (1 / 6 : ℝ), x₁ s ≠ 0 ∧ x₂ s ≠ 0 ∧ x₁ s ≠ x₂ s ∧
        HasDerivAt x₁ ((a₂ * x₁ s + b₂ * (3 * x₁ s + x₂ s)) * (3 * x₁ s + x₂ s)) s ∧
        HasDerivAt x₂ ((a₂ * x₂ s + b₂ * (3 * x₁ s + x₂ s)) * (3 * x₁ s + x₂ s)) s) ∧
      HasDerivAt y₂ (β₂ * y₂ 0 * y₁ 0 + (-3 * b₂) * y₁ 0 ^ 3) 0 ∧
      ¬ HasDerivAt y₂ (β₂ * y₂ 0 * y₁ 0 + (3 * b₂) * y₁ 0 ^ 3) 0 ∧
      y₂ (1 / 8) ≠ remarkA21Y2 α₂ β₂ (3 * b₂) (y₁ 0) (y₂ 0) (1 / 8) := by
  let u : ℝ → ℝ := fun s ↦ (4 * (1 - 4 * s))⁻¹
  let x₁ : ℝ → ℝ := fun s ↦ u s + 1
  let x₂ : ℝ → ℝ := fun s ↦ u s - 3
  have hdu : ∀ s < (1 / 6 : ℝ), HasDerivAt u ((3 * x₁ s + x₂ s) ^ 2) s := by
    intro s hs
    have hden : 4 * (1 - 4 * s) ≠ 0 := by linarith
    have hd : HasDerivAt (fun τ : ℝ ↦ 4 * (1 - 4 * τ)) (-16) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - 4 * τ) (-4) s := by
        simpa using ((hasDerivAt_id s).const_mul (4 : ℝ)).const_sub 1
      convert h1.const_mul (4 : ℝ) using 1; norm_num
    convert hd.inv hden using 1
    dsimp only [x₁, x₂, u]
    have hden1 : 1 - 4 * s ≠ 0 := by linarith
    simp only [inv_eq_one_div]
    field_simp [hden1]; ring
  have htraj : ∀ s < (1 / 6 : ℝ), x₁ s ≠ 0 ∧ x₂ s ≠ 0 ∧ x₁ s ≠ x₂ s ∧
      HasDerivAt x₁ ((0 * x₁ s + 1 * (3 * x₁ s + x₂ s)) * (3 * x₁ s + x₂ s)) s ∧
      HasDerivAt x₂ ((0 * x₂ s + 1 * (3 * x₁ s + x₂ s)) * (3 * x₁ s + x₂ s)) s := by
    intro s hs
    have hpos_den : 0 < 4 * (1 - 4 * s) := by linarith
    have hu_pos : 0 < u s := inv_pos.mpr hpos_den
    have hu_lt : u s < 3 := by
      dsimp only [u]
      rw [inv_lt_comm₀ hpos_den (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hx₁_d : HasDerivAt x₁ ((0 * x₁ s + 1 * (3 * x₁ s + x₂ s)) * (3 * x₁ s + x₂ s)) s := by
      convert (hdu s hs).add_const 1 using 1; ring
    have hx₂_d : HasDerivAt x₂ ((0 * x₂ s + 1 * (3 * x₁ s + x₂ s)) * (3 * x₁ s + x₂ s)) s := by
      convert (hdu s hs).sub_const 3 using 1; ring
    refine ⟨by dsimp only [x₁]; linarith, by dsimp only [x₂]; linarith, ?_, hx₁_d, hx₂_d⟩
    dsimp only [x₁, x₂]; linarith
  refine ⟨0, 1, x₁, x₂, one_ne_zero, htraj, ?_, ?_, ?_⟩
  · exact (section5_to_remarkA21_ode (htraj 0 (by norm_num)).2.2.2.1
      (htraj 0 (by norm_num)).2.2.2.2).2
  · intro hbad
    have hgood := (section5_to_remarkA21_ode (htraj 0 (by norm_num)).2.2.2.1
      (htraj 0 (by norm_num)).2.2.2.2).2
    have heq := hgood.unique hbad
    dsimp only [x₁, x₂, u] at heq
    norm_num at heq
  · dsimp only [x₁, x₂, u]
    rw [remarkA21Y2_def, remarkA21Y1_def]
    norm_num

/-- Quadratic recovery of `(x₁, x₂)` from `(y₁, y₂)` in Remark A.2-1:
`y₁ = -(3 * x₁ + x₂)` and `y₂ = 3 * x₁ * (x₁ + x₂)` if and only if
`x₂ = -3 * x₁ - y₁` and `6 * x₁ ^ 2 + 3 * y₁ * x₁ + y₂ = 0`. -/
theorem remarkA21_quadratic_recovery {R : Type*} [CommRing R] (x₁ x₂ y₁ y₂ : R) :
    (y₁ = -(3 * x₁ + x₂) ∧ y₂ = 3 * x₁ * (x₁ + x₂)) ↔
      (x₂ = -3 * x₁ - y₁ ∧ 6 * x₁ ^ 2 + 3 * y₁ * x₁ + y₂ = 0) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring⟩
  · rintro ⟨rfl, hq⟩
    refine ⟨by ring, ?_⟩
    linear_combination hq

end Papers.arxiv_1904_00496

end

