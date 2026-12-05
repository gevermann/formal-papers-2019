module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahsene Altinkaya, Samaneh G. Hamidi, Jay
   M. Jahangiri, Sibel Yalcin, "Inclusion properties for bi-univalent functions of complex order
   defined by combining of Faber polynomial expansions and Fibonacci numbers", arXiv:1901.07367
   (v1), https://arxiv.org/abs/1901.07367v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Fibonacci Generator Function and Its Taylor Coefficients

Formalizes the shell-like Fibonacci generating function
$\widetilde{\mathfrak{p}}(z) = \frac{1 + \tau^2 z^2}{1 - \tau z - \tau^2 z^2}$
($\tau = \frac{1 - \sqrt{5}}{2} = \mathrm{Real.goldenConj}$) from Section 2 (`main.tex:322-389`),
Remark 4 (`main.tex:334-348`), the recurrence `(5)`, and the Binet/Fibonacci series
expansion.

## Main declarations

- `fibGen`, `fibGen_apply`, `fibGen_zero`: $\widetilde{\mathfrak{p}}(z)$.
- `fibGenCoeff`, `fibGenCoeff_eq_fib`, `fibGenCoeff_eq_neg_one_pow_add`,
  `abs_fibGenCoeff_two_gt_one`: Fibonacci recurrence coefficients $\widetilde{\mathfrak{p}}_n$.
- `hasSum_fibGen`, `differentiableOn_fibGen`, `taylorCoeffZero_fibGen`: convergence and Taylor
  coefficients of $\widetilde{\mathfrak{p}}$ on `Metric.ball (0 : ℂ) 1`.
- `not_injOn_fibGen_ball_one`, `fibGen_exp_I_mul_arccos_quarter`,
  `injOn_fibGen_ball_goldenConj_sq`, `inv_abs_goldenConj_eq`: Remark 4 properties.
- `abs_goldenConj_gt`, `abs_goldenConj_lt`: exact rational bounds on $|\tau|$.

## Source correspondence

In `main.tex` (`arXiv:1901.07367v1`):

- Section 2 (`main.tex:322-389`, ): `fibGen`, `fibGenCoeff`, `fibGenCoeff_eq_fib`,
  `hasSum_fibGen`, `taylorCoeffZero_fibGen`.
- Remark 4 (`main.tex:334-348`): `not_injOn_fibGen_ball_one`, `fibGen_exp_I_mul_arccos_quarter`,
  `injOn_fibGen_ball_goldenConj_sq`, `inv_abs_goldenConj_eq`.

## Formalization notes

Remark 4 (`main.tex:337`) prints `≈ -0.38` for `(3 - √5)/2 ≈ 0.382`; we state the exact symbolic
radius `(3 - Real.sqrt 5) / 2`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1901_07367

private noncomputable abbrev tauR : ℝ := Real.goldenConj
private noncomputable abbrev tauC : ℂ := (Real.goldenConj : ℂ)

private lemma tauR_sq : tauR ^ 2 = tauR + 1 := Real.goldenConj_sq

private lemma tauC_sq : tauC ^ 2 = tauC + 1 := by
  have h : (Real.goldenConj : ℂ) ^ 2 = (Real.goldenConj : ℂ) + 1 := by
    exact_mod_cast Real.goldenConj_sq
  exact h

private lemma abs_tauR_eq : |tauR| = -tauR := abs_of_neg Real.goldenConj_neg

private lemma abs_tauR_lt_one : |tauR| < 1 := by
  rw [abs_tauR_eq]
  linarith [Real.neg_one_lt_goldenConj]

private lemma abs_tauR_pos : 0 < |tauR| := abs_pos.mpr Real.goldenConj_ne_zero

private lemma norm_tauC_eq : ‖tauC‖ = |tauR| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The Fibonacci generating function
$\widetilde{\mathfrak{p}}(z) = \frac{1 + \tau^2 z^2}{1 - \tau z - \tau^2 z^2}$
where $\tau = \frac{1 - \sqrt{5}}{2} = \mathrm{Real.goldenConj}$. -/
@[expose] noncomputable def fibGen (z : ℂ) : ℂ :=
  (1 + (Real.goldenConj : ℂ) ^ 2 * z ^ 2) /
    (1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2)

/-- Definitional formula for `fibGen`. -/
theorem fibGen_def :
    fibGen = fun z : ℂ ↦
      (1 + (Real.goldenConj : ℂ) ^ 2 * z ^ 2) /
        (1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2) := rfl

/-- Pointwise evaluation formula for `fibGen`. -/
@[simp, grind =]
theorem fibGen_apply (z : ℂ) :
    fibGen z =
      (1 + (Real.goldenConj : ℂ) ^ 2 * z ^ 2) /
        (1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2) := rfl

/-- `fibGen 0 = 1`. -/
theorem fibGen_zero : fibGen 0 = 1 := by
  simp [fibGen_apply]

/-- Algebraic factorization $1 - \tau z - \tau^2 z^2 = (1 + z)(1 - \tau^2 z)$. -/
theorem fibGenDenom_eq (z : ℂ) :
    1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2 =
      (1 + z) * (1 - (Real.goldenConj : ℂ) ^ 2 * z) := by
  have hsq : (Real.goldenConj : ℂ) ^ 2 = (Real.goldenConj : ℂ) + 1 := tauC_sq
  calc
    1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2
        = 1 + (1 - ((Real.goldenConj : ℂ) + 1)) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2 := by
          ring
    _ = 1 + (1 - (Real.goldenConj : ℂ) ^ 2) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2 := by
          rw [← hsq]
    _ = (1 + z) * (1 - (Real.goldenConj : ℂ) ^ 2 * z) := by ring

/-- The denominator of `fibGen` is nonzero throughout `Metric.ball (0 : ℂ) 1`. -/
theorem fibGenDenom_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
  rw [fibGenDenom_eq]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 1 + z ≠ 0 := by
    rw [show 1 + z = 1 - (-z) by ring]
    exact (isUnit_one_sub_of_norm_lt_one (by simpa using hz1)).ne_zero
  have h2 : 1 - tauC ^ 2 * z ≠ 0 := by
    refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
    rw [norm_mul, norm_pow, norm_tauC_eq]
    have ht1 : |tauR| ^ 2 ≤ 1 := by nlinarith [abs_tauR_lt_one, abs_nonneg tauR]
    calc
      |tauR| ^ 2 * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ < 1 := by linarith
  exact mul_ne_zero h1 h2

/-- The recurrence-defined Taylor coefficients $\widetilde{\mathfrak{p}}_n$ of `fibGen` from (D)
(`main.tex:379-389`), extended with constant term `1` at `n = 0`. -/
@[expose] noncomputable def fibGenCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => Real.goldenConj
  | 2 => 3 * Real.goldenConj ^ 2
  | n + 3 =>
      Real.goldenConj * fibGenCoeff (n + 2) + Real.goldenConj ^ 2 * fibGenCoeff (n + 1)

@[simp]
theorem fibGenCoeff_zero : fibGenCoeff 0 = 1 := rfl

@[simp]
theorem fibGenCoeff_one : fibGenCoeff 1 = Real.goldenConj := rfl

@[simp]
theorem fibGenCoeff_two : fibGenCoeff 2 = 3 * Real.goldenConj ^ 2 := rfl

@[simp]
theorem fibGenCoeff_three : fibGenCoeff 3 = 4 * Real.goldenConj ^ 3 := by
  rw [fibGenCoeff, fibGenCoeff_two, fibGenCoeff_one]
  ring

@[simp]
theorem fibGenCoeff_four : fibGenCoeff 4 = 7 * Real.goldenConj ^ 4 := by
  rw [fibGenCoeff, fibGenCoeff_three, fibGenCoeff_two]
  ring

/-- Recurrence (D) for `n ≥ 3`:
$\widetilde{\mathfrak{p}}_n = \tau \widetilde{\mathfrak{p}}_{n-1} +
\tau^2 \widetilde{\mathfrak{p}}_{n-2}$. -/
theorem fibGenCoeff_add_three (n : ℕ) :
    fibGenCoeff (n + 3) =
      Real.goldenConj * fibGenCoeff (n + 2) + Real.goldenConj ^ 2 * fibGenCoeff (n + 1) := rfl

/-- Closed form `fibGenCoeff n = (-1) ^ n + Real.goldenConj ^ (2 * n)` for all `n ≥ 1`. -/
theorem fibGenCoeff_eq_neg_one_pow_add {n : ℕ} (hn : 1 ≤ n) :
    fibGenCoeff n = (-1 : ℝ) ^ n + Real.goldenConj ^ (2 * n) := by
  have hrec : ∀ k : ℕ, 1 ≤ k →
      (-1 : ℝ) ^ (k + 2) + tauR ^ (2 * (k + 2)) =
        tauR * ((-1 : ℝ) ^ (k + 1) + tauR ^ (2 * (k + 1))) +
          tauR ^ 2 * ((-1 : ℝ) ^ k + tauR ^ (2 * k)) := fun k _ ↦ by
    have hsq := tauR_sq
    have h1 : (-1 : ℝ) ^ (k + 2) = tauR * (-1 : ℝ) ^ (k + 1) + tauR ^ 2 * (-1 : ℝ) ^ k := by
      have hpow1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
      have hpow2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by ring
      rw [hpow1, hpow2]
      calc
        (-1 : ℝ) ^ k = (-tauR + (tauR + 1)) * (-1 : ℝ) ^ k := by ring
        _ = (-tauR + tauR ^ 2) * (-1 : ℝ) ^ k := by rw [← hsq]
        _ = tauR * -((-1 : ℝ) ^ k) + tauR ^ 2 * (-1 : ℝ) ^ k := by ring
    have h2 : tauR ^ (2 * (k + 2)) =
        tauR * tauR ^ (2 * (k + 1)) + tauR ^ 2 * tauR ^ (2 * k) := by
      have hpow4 : tauR ^ 4 = tauR ^ 3 + tauR ^ 2 := by
        calc
          tauR ^ 4 = tauR ^ 2 * tauR ^ 2 := by ring
          _ = (tauR + 1) * tauR ^ 2 := by rw [hsq]
          _ = tauR ^ 3 + tauR ^ 2 := by ring
      calc
        tauR ^ (2 * (k + 2)) = tauR ^ 4 * tauR ^ (2 * k) := by ring
        _ = (tauR ^ 3 + tauR ^ 2) * tauR ^ (2 * k) := by rw [hpow4]
        _ = tauR * tauR ^ (2 * (k + 1)) + tauR ^ 2 * tauR ^ (2 * k) := by ring
    linarith
  match n with
  | 0 => omega
  | 1 =>
    rw [fibGenCoeff_one]
    calc
      tauR = -1 + (tauR + 1) := by ring
      _ = (-1 : ℝ) ^ 1 + tauR ^ (2 * 1) := by rw [← tauR_sq]; ring
  | 2 =>
    rw [fibGenCoeff_two]
    have h4 : tauR ^ 4 = 3 * tauR ^ 2 - 1 := by
      calc
        tauR ^ 4 = (tauR + 1) ^ 2 := by rw [← tauR_sq]; ring
        _ = tauR ^ 2 + 2 * tauR + 1 := by ring
        _ = tauR ^ 2 + 2 * (tauR + 1) - 1 := by ring
        _ = 3 * tauR ^ 2 - 1 := by rw [← tauR_sq]; ring
    calc
      3 * tauR ^ 2 = 1 + (3 * tauR ^ 2 - 1) := by ring
      _ = (-1 : ℝ) ^ 2 + tauR ^ (2 * 2) := by rw [← h4]; norm_num
  | m + 3 =>
    have ih1 := fibGenCoeff_eq_neg_one_pow_add (n := m + 1) (by omega)
    have ih2 := fibGenCoeff_eq_neg_one_pow_add (n := m + 2) (by omega)
    rw [fibGenCoeff_add_three, ih2, ih1]
    exact (hrec (m + 1) (by omega)).symm

/-- Fibonacci expansion formula (`main.tex:371-376`): for `n ≥ 1`,
$\widetilde{\mathfrak{p}}_n = (\Lambda_{n-1} + \Lambda_{n+1}) \tau^n$. -/
theorem fibGenCoeff_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    fibGenCoeff n = ((Nat.fib (n - 1) + Nat.fib (n + 1) : ℕ) : ℝ) * Real.goldenConj ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm0 : 1 + m - 1 = m := by omega
  have hm1 : 1 + m = m + 1 := by omega
  have hm2 : 1 + m + 1 = m + 2 := by omega
  rw [hm0, hm2, hm1, Nat.cast_add]
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := by simp
  have hgr_mul : Real.goldenRatio * tauR = -1 := Real.goldenRatio_mul_goldenConj
  have hgr_sub : Real.goldenRatio - tauR = Real.sqrt 5 := Real.goldenRatio_sub_goldenConj
  have hbin : ∀ k : ℕ, (Nat.fib k : ℝ) = (Real.goldenRatio ^ k - tauR ^ k) / Real.sqrt 5 :=
    Real.coe_fib_eq
  have hlucas : (Nat.fib m : ℝ) + (Nat.fib (m + 2) : ℝ) =
      Real.goldenRatio ^ (m + 1) + tauR ^ (m + 1) := by
    rw [hbin m, hbin (m + 2), ← add_div, div_eq_iff hsqrt5_ne]
    have hgr_sq : Real.goldenRatio ^ 2 + 1 = Real.sqrt 5 * Real.goldenRatio := by
      have h5 : Real.sqrt 5 = 2 * Real.goldenRatio - 1 := by
        linarith [hgr_sub, Real.one_sub_goldenConj]
      rw [h5]
      linear_combination -Real.goldenRatio_sq
    have htc_sq : tauR ^ 2 + 1 = -Real.sqrt 5 * tauR := by
      have h5 : Real.sqrt 5 = 1 - 2 * tauR := by
        linarith [hgr_sub, Real.one_sub_goldenRatio]
      rw [h5]
      linear_combination -tauR_sq
    calc
      Real.goldenRatio ^ m - tauR ^ m + (Real.goldenRatio ^ (m + 2) - tauR ^ (m + 2))
          = (Real.goldenRatio ^ 2 + 1) * Real.goldenRatio ^ m -
              (tauR ^ 2 + 1) * tauR ^ m := by ring
      _ = (Real.sqrt 5 * Real.goldenRatio) * Real.goldenRatio ^ m -
            (-Real.sqrt 5 * tauR) * tauR ^ m := by rw [hgr_sq, htc_sq]
      _ = (Real.goldenRatio ^ (m + 1) + tauR ^ (m + 1)) * Real.sqrt 5 := by ring
  rw [hlucas, fibGenCoeff_eq_neg_one_pow_add (by omega)]
  have htau2 : tauR ^ (2 * (m + 1)) = tauR ^ (m + 1) * tauR ^ (m + 1) := by
    rw [two_mul, pow_add]
  have hm1_eq : (-1 : ℝ) ^ (m + 1) = Real.goldenRatio ^ (m + 1) * tauR ^ (m + 1) := by
    rw [← mul_pow, hgr_mul]
  rw [hm1_eq, htau2, ← add_mul]

/-- Explicit four-term Fibonacci expansion (`main.tex:374-375`) for `n ≥ 3`:
$\widetilde{\mathfrak{p}}_n = (\Lambda_{n-3} + \Lambda_{n-2} + \Lambda_{n-1} + \Lambda_n)\tau^n$.
-/
theorem fibGenCoeff_eq_fib_four {n : ℕ} (hn : 3 ≤ n) :
    fibGenCoeff n =
      ((Nat.fib (n - 3) + Nat.fib (n - 2) + Nat.fib (n - 1) + Nat.fib n : ℕ) : ℝ) *
        Real.goldenConj ^ n := by
  rw [fibGenCoeff_eq_fib (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 : 3 + m - 3 = m := by omega
  have h1 : 3 + m - 2 = m + 1 := by omega
  have h2 : 3 + m - 1 = m + 2 := by omega
  have h4 : 3 + m + 1 = m + 4 := by omega
  have h3 : 3 + m = m + 3 := by omega
  rw [h0, h1, h2, h4, h3]
  have hf1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have hf2 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
    rw [show m + 4 = (m + 2) + 2 by omega, Nat.fib_add_two]
  have heq : Nat.fib (m + 2) + Nat.fib (m + 4) =
      Nat.fib m + Nat.fib (m + 1) + Nat.fib (m + 2) + Nat.fib (m + 3) := by omega
  rw [heq]

/-- Magnitude comparison $|\widetilde{\mathfrak{p}}_2| > |\widetilde{\mathfrak{p}}_1|$
(`main.tex:690, 730`). -/
theorem abs_fibGenCoeff_two_gt_one : |fibGenCoeff 1| < |fibGenCoeff 2| := by
  rw [fibGenCoeff_one, fibGenCoeff_two, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_pow, sq]
  have h3t : 1 < 3 * |tauR| := by
    rw [abs_tauR_eq, tauR, Real.goldenConj]
    have hsq5 : (5 / 3 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  nlinarith [abs_tauR_pos]

/-- Power series expansion of `fibGen` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_fibGen {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (fibGenCoeff n : ℂ) * z ^ n) (fibGen z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hneg_z : ‖-z‖ < 1 := by simpa using hz1
  have htz : ‖tauC ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, norm_tauC_eq]
    have ht1 : |tauR| ^ 2 ≤ 1 := by nlinarith [abs_tauR_lt_one, abs_nonneg tauR]
    calc
      |tauR| ^ 2 * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ < 1 := by linarith
  have hs1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n) (1 + z)⁻¹ := by
    simpa [← mul_pow, sub_eq_add_neg] using hasSum_geometric_of_norm_lt_one hneg_z
  have hs2 : HasSum (fun n : ℕ ↦ tauC ^ (2 * n) * z ^ n) (1 - tauC ^ 2 * z)⁻¹ := by
    simpa [mul_pow, pow_mul] using hasSum_geometric_of_norm_lt_one htz
  have hsplit : (1 + z)⁻¹ + (1 - tauC ^ 2 * z)⁻¹ - 1 = fibGen z := by
    have h1 : 1 + z ≠ 0 := by
      rw [show 1 + z = 1 - (-z) by ring]
      exact (isUnit_one_sub_of_norm_lt_one hneg_z).ne_zero
    have h2 : 1 - tauC ^ 2 * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one htz).ne_zero
    rw [fibGen_apply, fibGenDenom_eq]
    apply eq_div_of_mul_eq (mul_ne_zero h1 h2)
    calc
      ((1 + z)⁻¹ + (1 - tauC ^ 2 * z)⁻¹ - 1) * ((1 + z) * (1 - tauC ^ 2 * z))
          = (1 + z)⁻¹ * (1 + z) * (1 - tauC ^ 2 * z) +
              (1 - tauC ^ 2 * z)⁻¹ * (1 - tauC ^ 2 * z) * (1 + z) -
              (1 + z) * (1 - tauC ^ 2 * z) := by ring
      _ = (1 - tauC ^ 2 * z) + (1 + z) - (1 + z) * (1 - tauC ^ 2 * z) := by
          rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]; ring
      _ = 1 + tauC ^ 2 * z ^ 2 := by ring
  have hsum_add : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n + tauC ^ (2 * n)) * z ^ n)
      ((1 + z)⁻¹ + (1 - tauC ^ 2 * z)⁻¹) :=
    (hs1.add hs2).congr_fun fun n ↦ by ring
  let g : ℕ → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else 0
  have hsum_one : HasSum g 1 := by
    simpa [g] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  have hsum_sub := hsum_add.sub hsum_one
  rw [hsplit] at hsum_sub
  refine hsum_sub.congr_fun fun n ↦ ?_
  rcases n with _ | m
  · simp [g, fibGenCoeff_zero]
  · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
    rw [fibGenCoeff_eq_neg_one_pow_add (by omega)]
    push_cast
    rfl

/-- `fibGen` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_fibGen : DifferentiableOn ℂ fibGen (Metric.ball 0 1) := by
  rw [fibGen_def]
  refine DifferentiableOn.div ?_ ?_ fun z hz ↦ fibGenDenom_ne_zero hz
  · exact (differentiableOn_const 1).add
      ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
  · exact ((differentiableOn_const 1).sub
      ((differentiableOn_const _).mul differentiableOn_id)).sub
      ((differentiableOn_const _).mul (differentiableOn_id.pow 2))

/-- For every `n : ℕ`, `Complex.taylorCoeffZero fibGen n = (fibGenCoeff n : ℂ)`. -/
@[simp]
theorem taylorCoeffZero_fibGen (n : ℕ) :
    Complex.taylorCoeffZero fibGen n = (fibGenCoeff n : ℂ) :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_fibGen hz) n

/-- Remark 4 (`main.tex:335-338`):
$\widetilde{\mathfrak{p}}(0) = \widetilde{\mathfrak{p}}(-1/(2\tau)) = 1$ with
$-1/(2\tau) \in B(0, 1)$, so `fibGen` is not injective on `Metric.ball (0 : ℂ) 1`. -/
theorem fibGen_neg_one_div_two_mul_goldenConj :
    let w : ℂ := ((-(2 * Real.goldenConj)⁻¹ : ℝ) : ℂ)
    w ∈ Metric.ball (0 : ℂ) 1 ∧ w ≠ 0 ∧ fibGen w = fibGen 0 := by
  dsimp only
  set w : ℂ := ((-(2 * Real.goldenConj)⁻¹ : ℝ) : ℂ)
  have h2t_ne : (2 * tauR : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.goldenConj_ne_zero
  have hphi_lt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hw_norm : ‖w‖ = Real.goldenRatio / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_tauR_eq]
    have hinv : (-tauR)⁻¹ = Real.goldenRatio := by
      rw [inv_neg, Real.inv_goldenConj, neg_neg]
    rw [mul_inv, hinv]
    ring
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw_norm]
    linarith
  have hw_ne : w ≠ 0 := by
    intro h0
    have hn : ‖w‖ = 0 := by rw [h0, norm_zero]
    rw [hw_norm] at hn
    linarith [Real.goldenRatio_pos]
  have hw_val : fibGen w = 1 := by
    have hden := fibGenDenom_ne_zero hw_mem
    have h2tC : (2 * (Real.goldenConj : ℂ)) ≠ 0 := by exact_mod_cast h2t_ne
    have hw_eq : w = -(2 * tauC)⁻¹ := by push_cast [w]; rfl
    rw [fibGen_apply, div_eq_one_iff_eq hden, hw_eq]
    field_simp [h2tC]
    ring
  exact ⟨hw_mem, hw_ne, hw_val.trans fibGen_zero.symm⟩

/-- `fibGen` is not univalent on the open unit disc `Metric.ball (0 : ℂ) 1` (`main.tex:335-336`). -/
theorem not_injOn_fibGen_ball_one : ¬ Set.InjOn fibGen (Metric.ball 0 1) := by
  intro hinj
  obtain ⟨hw_mem, hw_ne, hweq⟩ := fibGen_neg_one_div_two_mul_goldenConj
  exact hw_ne (hinj hw_mem (mem_ball_self one_pos) hweq)

/-- Remark 4 (`main.tex:338-340`):
$\widetilde{\mathfrak{p}}(e^{\pm i \arccos(1/4)}) = \frac{\sqrt{5}}{5}$. -/
theorem fibGen_exp_I_mul_arccos_quarter :
    fibGen (Complex.exp (Complex.I * Real.arccos (1 / 4))) = Real.sqrt 5 / 5 ∧
      fibGen (Complex.exp (-Complex.I * Real.arccos (1 / 4))) = Real.sqrt 5 / 5 := by
  have hcos : Real.cos (Real.arccos (1 / 4)) = 1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (1 / 4)) = Real.sqrt 15 / 4 := by
    rw [Real.sin_arccos]
    have h : (1 : ℝ) - (1 / 4 : ℝ) ^ 2 = 15 / 16 := by norm_num
    rw [h, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h_eval : ∀ z : ℂ, z ≠ 0 → z ^ 2 = z / 2 - 1 → fibGen z = (Real.sqrt 5 / 5 : ℂ) := by
    intro z hz0 hzsq
    have hsqrt5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < Real.sqrt 5).ne'
    have h_id : 1 - tauC * z - tauC ^ 2 * z ^ 2 = (Real.sqrt 5 : ℂ) * (1 + tauC ^ 2 * z ^ 2) := by
      have hsq : (Real.goldenConj : ℂ) ^ 2 = (Real.goldenConj : ℂ) + 1 := tauC_sq
      have h2 : (Real.sqrt 5 : ℂ) = 1 - 2 * (Real.goldenConj : ℂ) := by
        have hr : Real.sqrt 5 = 1 - 2 * Real.goldenConj := by
          rw [Real.goldenConj]; ring
        exact_mod_cast hr
      rw [hzsq, h2]
      linear_combination (z - 2) * (Real.goldenConj : ℂ) * hsq
    have hnum_ne : 1 + tauC ^ 2 * z ^ 2 ≠ 0 := by
      intro h0
      have htC_ne : (Real.goldenConj : ℂ) ≠ 0 := by exact_mod_cast Real.goldenConj_ne_zero
      have hsq_val : z ^ 2 = -(tauC ^ 2)⁻¹ := by
        have ht2 : tauC ^ 2 ≠ 0 := pow_ne_zero 2 htC_ne
        calc
          z ^ 2 = ((1 + tauC ^ 2 * z ^ 2) - 1) * (tauC ^ 2)⁻¹ := by
            field_simp [ht2]; ring
          _ = -(tauC ^ 2)⁻¹ := by rw [h0]; ring
      have hz_real : (z ^ 2).im = 0 := by
        rw [hsq_val]
        have : (-(tauC ^ 2)⁻¹) = (((-(tauR ^ 2)⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
      have hz_eq_sq := congrArg Complex.im hzsq
      rw [hz_real, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im] at hz_eq_sq
      have hzim : z.im = 0 := by linarith
      have hre : z.re ^ 2 - z.re / 2 + 1 = 0 := by
        have h1 := congrArg Complex.re hzsq
        simp only [sq, Complex.mul_re, hzim, mul_zero, sub_zero, Complex.sub_re,
          Complex.div_ofNat_re, Complex.one_re] at h1
        linarith [sq z.re]
      nlinarith [sq_nonneg (z.re - 1 / 4)]
    have hden_ne : 1 - tauC * z - tauC ^ 2 * z ^ 2 ≠ 0 := by
      rw [h_id]; exact mul_ne_zero hsqrt5_ne hnum_ne
    rw [fibGen_apply, show 1 - (Real.goldenConj : ℂ) * z - (Real.goldenConj : ℂ) ^ 2 * z ^ 2 =
        (Real.sqrt 5 : ℂ) * (1 + (Real.goldenConj : ℂ) ^ 2 * z ^ 2) from h_id]
    have hnum_ne' : 1 + (Real.goldenConj : ℂ) ^ 2 * z ^ 2 ≠ 0 := hnum_ne
    have hsq5_c : ((Real.sqrt 5 : ℂ) ^ 2) = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    field_simp [hsqrt5_ne, hnum_ne']
    exact hsq5_c.symm
  have hz1 : Complex.exp (Complex.I * Real.arccos (1 / 4)) =
      (1 / 4 : ℂ) + (Real.sqrt 15 / 4 : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; ring
  have hz2 : Complex.exp (-Complex.I * Real.arccos (1 / 4)) =
      (1 / 4 : ℂ) - (Real.sqrt 15 / 4 : ℂ) * Complex.I := by
    rw [show -Complex.I * (Real.arccos (1 / 4) : ℂ) =
      ((-Real.arccos (1 / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin]
    push_cast; ring
  refine ⟨h_eval _ (Complex.exp_ne_zero _) ?_, h_eval _ (Complex.exp_ne_zero _) ?_⟩
  · rw [hz1]
    have h15 : ((Real.sqrt 15 : ℂ) ^ 2) = 15 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    linear_combination (15 / 16 : ℂ) * Complex.I_sq + (1 / 16 : ℂ) * Complex.I ^ 2 * h15
  · rw [hz2]
    have h15 : ((Real.sqrt 15 : ℂ) ^ 2) = 15 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    linear_combination (15 / 16 : ℂ) * Complex.I_sq + (1 / 16 : ℂ) * Complex.I ^ 2 * h15

/-- Remark 4 (`main.tex:336-337`): `fibGen` is univalent on the open disc
$|z| < \frac{3 - \sqrt{5}}{2} = \tau^2$. -/
theorem injOn_fibGen_ball_goldenConj_sq :
    Set.InjOn fibGen (Metric.ball 0 ((3 - Real.sqrt 5) / 2)) := by
  have hrad_eq : (3 - Real.sqrt 5) / 2 = tauR ^ 2 := by
    rw [tauR_sq, tauR, Real.goldenConj]; ring
  have hrad_le_one : (3 - Real.sqrt 5) / 2 ≤ 1 := by
    rw [hrad_eq, ← sq_abs]
    nlinarith [abs_tauR_lt_one, abs_nonneg tauR]
  intro z₁ hz₁ z₂ hz₂ heq
  have hz₁_1 : z₁ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hrad_le_one hz₁
  have hz₂_1 : z₂ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hrad_le_one hz₂
  have hd1 := fibGenDenom_ne_zero hz₁_1
  have hd2 := fibGenDenom_ne_zero hz₂_1
  rw [fibGen_apply, fibGen_apply, div_eq_div_iff hd1 hd2] at heq
  have hdiff : (1 + tauC ^ 2 * z₁ ^ 2) * (1 - tauC * z₂ - tauC ^ 2 * z₂ ^ 2) -
      (1 + tauC ^ 2 * z₂ ^ 2) * (1 - tauC * z₁ - tauC ^ 2 * z₁ ^ 2) =
      tauC * (z₁ - z₂) * (1 + 2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂) := by ring
  have hzero : tauC * (z₁ - z₂) * (1 + 2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂) = 0 := by
    rw [← hdiff, heq, sub_self]
  rcases mul_eq_zero.mp hzero with hmul | hfac
  · rcases mul_eq_zero.mp hmul with ht0 | hz_eq
    · change (Real.goldenConj : ℂ) = 0 at ht0
      exact absurd ht0 (by exact_mod_cast Real.goldenConj_ne_zero)
    · exact sub_eq_zero.mp hz_eq
  · exfalso
    have hz1_lt : ‖z₁‖ < |tauR| ^ 2 := by
      rw [mem_ball_zero_iff, hrad_eq, ← sq_abs] at hz₁; exact hz₁
    have hz2_lt : ‖z₂‖ < |tauR| ^ 2 := by
      rw [mem_ball_zero_iff, hrad_eq, ← sq_abs] at hz₂; exact hz₂
    have htri : ‖2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂‖ < 1 := by
      have h1 : ‖2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂‖ ≤
          2 * |tauR| * (‖z₁‖ + ‖z₂‖) + |tauR| ^ 2 * ‖z₁‖ * ‖z₂‖ := by
        calc
          ‖2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂‖
              ≤ ‖2 * tauC * (z₁ + z₂)‖ + ‖tauC ^ 2 * z₁ * z₂‖ := norm_sub_le _ _
          _ ≤ 2 * |tauR| * (‖z₁‖ + ‖z₂‖) + |tauR| ^ 2 * ‖z₁‖ * ‖z₂‖ := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_tauC_eq,
                norm_mul, norm_mul, norm_pow, norm_tauC_eq]
              gcongr
              exact norm_add_le z₁ z₂
      have h2 : 2 * |tauR| * (‖z₁‖ + ‖z₂‖) + |tauR| ^ 2 * ‖z₁‖ * ‖z₂‖ <
          4 * |tauR| ^ 3 + |tauR| ^ 6 := by
        have ht0 := abs_tauR_pos
        have hz_sum : ‖z₁‖ + ‖z₂‖ < 2 * |tauR| ^ 2 := by linarith
        have hmul1 : 2 * |tauR| * (‖z₁‖ + ‖z₂‖) < 4 * |tauR| ^ 3 := by nlinarith
        have hmul2 : |tauR| ^ 2 * ‖z₁‖ * ‖z₂‖ < |tauR| ^ 6 := by
          have h12 : ‖z₁‖ * ‖z₂‖ < |tauR| ^ 4 := by
            have := mul_lt_mul'' hz1_lt hz2_lt (norm_nonneg z₁) (norm_nonneg z₂)
            nlinarith
          nlinarith [sq_pos_of_pos ht0]
        linarith
      have h_id : 4 * |tauR| ^ 3 + |tauR| ^ 6 = 1 := by
        rw [abs_tauR_eq]
        have h3 : tauR ^ 3 = 2 * tauR + 1 := by
          calc
            tauR ^ 3 = tauR * tauR ^ 2 := by ring
            _ = tauR * (tauR + 1) := by rw [tauR_sq]
            _ = tauR ^ 2 + tauR := by ring
            _ = 2 * tauR + 1 := by rw [tauR_sq]; ring
        calc
          4 * (-tauR) ^ 3 + (-tauR) ^ 6 = -4 * tauR ^ 3 + (tauR ^ 3) ^ 2 := by ring
          _ = -4 * (2 * tauR + 1) + (2 * tauR + 1) ^ 2 := by rw [h3]
          _ = 4 * tauR ^ 2 - 4 * tauR - 3 := by ring
          _ = 4 * (tauR + 1) - 4 * tauR - 3 := by rw [tauR_sq]
          _ = 1 := by ring
      linarith
    have hge : 1 - ‖2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂‖ ≤
        ‖(1 : ℂ) + (2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂)‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (-(2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂))
    rw [show (1 : ℂ) + (2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂) =
        1 + 2 * tauC * (z₁ + z₂) - tauC ^ 2 * z₁ * z₂ by ring, hfac, norm_zero] at hge
    linarith

/-- Remark 4 (`main.tex:342-344`): $\frac{1}{|\tau|} = \frac{|\tau|}{1 - |\tau|}$. -/
theorem inv_abs_goldenConj_eq :
    |Real.goldenConj|⁻¹ = |Real.goldenConj| / (1 - |Real.goldenConj|) := by
  have h1 : 1 - |tauR| = |tauR| ^ 2 := by
    rw [abs_tauR_eq, neg_sq, tauR_sq]; ring
  have hne : |tauR| ≠ 0 := abs_tauR_pos.ne'
  have h1ne : 1 - |tauR| ≠ 0 := by rw [h1]; exact pow_ne_zero 2 hne
  field_simp [hne, h1ne]
  exact h1

/-- Rational lower bound `61803 / 100000 < |Real.goldenConj|`. -/
theorem abs_goldenConj_gt : (61803 / 100000 : ℝ) < |Real.goldenConj| := by
  rw [abs_tauR_eq, tauR, Real.goldenConj]
  have hsq5 : (223606 / 100000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Rational upper bound `|Real.goldenConj| < 61804 / 100000`. -/
theorem abs_goldenConj_lt : |Real.goldenConj| < (61804 / 100000 : ℝ) := by
  rw [abs_tauR_eq, tauR, Real.goldenConj]
  have hsq5 : Real.sqrt 5 < (223608 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Papers.arxiv_1901_07367
