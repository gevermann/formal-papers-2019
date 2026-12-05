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

public import PaperLib.Analysis.Complex.BiUnivalent.Basic
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1901_07367.Fibonacci

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Fractional Operators, the Tremblay Class $\mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}$, and Witnesses

Formalizes Definitions 1–3, 5, and 6 and the Tremblay series identity from Sections 1–2 of
`main.tex` (`arXiv:1901.07367v1`):

1. **Definition 1 (`main.tex:179-196`)**: fractional integral `fractionalIntegral` $I_z^\rho f(z)$
   and fractional derivative `fractionalDeriv` $D_z^\rho f(z)$ along $[0, z]$.
2. **Definition 2 (`main.tex:198-213`, )**: Tremblay fractional derivative operator
   `tremblayFractionalDeriv` $I_z^{\mu,\rho} f(z)$ and its power-series representation
   `tremblayOp` with coefficients `tremblayCoeff`, together with
   `tremblayFractionalDeriv_eq_tremblayOp` for $0 < \mu \le 1$, $0 < \rho \le 1$,
   $0 \le \mu - \rho < 1$, and $f \in \mathcal{A}$.
3. **Definitions 3, 5, and 6 (`main.tex:307-332, 394-428`)**: the bi-univalent subordination
   classes `InTremblayFibClass`
   ($\mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}(\widetilde{\mathfrak{p}})$),
   `InComplexOrderFibClass` ($\mathfrak{R}_{\Sigma,\gamma}(\widetilde{\mathfrak{p}})$), and
   `InBiUnivalentFibClass` ($\mathfrak{R}_{\Sigma}(\widetilde{\mathfrak{p}})$), equivalence lemmas,
   non-vacuity witnesses (`id` and non-trivial `Complex.biUnivalentGeom c`), and negative examples.

## Main declarations

- `fractionalIntegral`, `fractionalDeriv`: Definition 1 fractional integral and derivative.
- `tremblayFractionalDeriv`, `tremblayCoeff`, `tremblayOp`: Definition 2 Tremblay operator.
- `tremblayFractionalDeriv_eq_tremblayOp`: series equivalence on
  `Metric.ball 0 1 ∩ Complex.slitPlane`.
- `tremblaySubordFun`, `InTremblayFibClass`, `InComplexOrderFibClass`, `InBiUnivalentFibClass`:
  Definitions 3, 5, and 6.
- `id_inTremblayFibClass`, `exists_ne_zero_biUnivalentGeom_inTremblayFibClass`,
  `not_inTremblayFibClass_koebeFun`: positive and negative witnesses.

## Source correspondence

In `main.tex` (`arXiv:1901.07367v1`):

- Definition 1 (`main.tex:179-196`): `fractionalDeriv`, `fractionalIntegral`.
- Definition 2 (`main.tex:198-213`, ): `tremblayFractionalDeriv`, `tremblayOp`,
  `tremblayFractionalDeriv_eq_tremblayOp`.
- Definition 3 (`main.tex:307-332`): `InTremblayFibClass`.
- Definition 5 (`main.tex:394-414`): `InComplexOrderFibClass`,
  `inComplexOrderFibClass_iff_inTremblayFibClass`.
- Definition 6 (`main.tex:416-428`): `InBiUnivalentFibClass`,
  `inBiUnivalentFibClass_iff_inComplexOrderFibClass`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1901_07367

/-! ### 1. Fractional Integral, Fractional Derivative, and Tremblay Operator (Defs 1–2) -/

/-- Fractional integral of order `ρ > 0` (`main.tex:191-195`):
$I_z^\rho f(z) = \frac{1}{\Gamma(\rho)} \int_0^z f(\xi)(z - \xi)^{\rho - 1}\,d\xi$
parametrized along the segment $\xi = t z$ ($t \in [0, 1]$). -/
@[expose] noncomputable def fractionalIntegral (ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Complex.Gamma (ρ : ℂ))⁻¹ *
    ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * (z - (t : ℂ) * z) ^ ((ρ : ℂ) - 1) * z

/-- Definitional formula for `fractionalIntegral`. -/
theorem fractionalIntegral_def (ρ : ℝ) (f : ℂ → ℂ) :
    fractionalIntegral ρ f = fun z : ℂ ↦ (Complex.Gamma (ρ : ℂ))⁻¹ *
      ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * (z - (t : ℂ) * z) ^ ((ρ : ℂ) - 1) * z := rfl

/-- Pointwise evaluation formula for `fractionalIntegral`. -/
@[simp, grind =]
theorem fractionalIntegral_apply (ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    fractionalIntegral ρ f z = (Complex.Gamma (ρ : ℂ))⁻¹ *
      ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * (z - (t : ℂ) * z) ^ ((ρ : ℂ) - 1) * z := rfl

/-- Fractional derivative of order `ρ` (`main.tex:187-190`):
$D_z^\rho f(z) = \frac{1}{\Gamma(1 - \rho)} \frac{d}{dz}
\int_0^z \frac{f(\xi)}{(z - \xi)^\rho}\,d\xi$
parametrized along the segment $\xi = t z$ ($t \in [0, 1]$). -/
@[expose] noncomputable def fractionalDeriv (ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Complex.Gamma (1 - (ρ : ℂ)))⁻¹ *
    deriv (fun w : ℂ ↦
      ∫ t in (0 : ℝ)..1, f ((t : ℂ) * w) / (w - (t : ℂ) * w) ^ (ρ : ℂ) * w) z

/-- Definitional formula for `fractionalDeriv`. -/
theorem fractionalDeriv_def (ρ : ℝ) (f : ℂ → ℂ) :
    fractionalDeriv ρ f = fun z : ℂ ↦ (Complex.Gamma (1 - (ρ : ℂ)))⁻¹ *
      deriv (fun w : ℂ ↦
        ∫ t in (0 : ℝ)..1, f ((t : ℂ) * w) / (w - (t : ℂ) * w) ^ (ρ : ℂ) * w) z := rfl

/-- Pointwise evaluation formula for `fractionalDeriv`. -/
@[simp, grind =]
theorem fractionalDeriv_apply (ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    fractionalDeriv ρ f z = (Complex.Gamma (1 - (ρ : ℂ)))⁻¹ *
      deriv (fun w : ℂ ↦
        ∫ t in (0 : ℝ)..1, f ((t : ℂ) * w) / (w - (t : ℂ) * w) ^ (ρ : ℂ) * w) z := rfl

/-- Analytic Tremblay fractional derivative operator `I_z^{μ, ρ} f(z)` (`main.tex:201-205`,
):
$\frac{\Gamma(\rho)}{\Gamma(\mu)} z^{1-\rho} D_z^{\mu-\rho}(z^{\mu-1} f(z))$. -/
@[expose] noncomputable def tremblayFractionalDeriv (μ ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Complex.Gamma (ρ : ℂ) / Complex.Gamma (μ : ℂ)) *
    z ^ ((1 : ℂ) - (ρ : ℂ)) *
    fractionalDeriv (μ - ρ) (fun w ↦ w ^ ((μ : ℂ) - 1) * f w) z

/-- Definitional formula for `tremblayFractionalDeriv`. -/
theorem tremblayFractionalDeriv_def (μ ρ : ℝ) (f : ℂ → ℂ) :
    tremblayFractionalDeriv μ ρ f = fun z : ℂ ↦
      (Complex.Gamma (ρ : ℂ) / Complex.Gamma (μ : ℂ)) *
        z ^ ((1 : ℂ) - (ρ : ℂ)) *
        fractionalDeriv (μ - ρ) (fun w ↦ w ^ ((μ : ℂ) - 1) * f w) z := rfl

/-- Pointwise evaluation formula for `tremblayFractionalDeriv`. -/
@[simp, grind =]
theorem tremblayFractionalDeriv_apply (μ ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    tremblayFractionalDeriv μ ρ f z =
      (Complex.Gamma (ρ : ℂ) / Complex.Gamma (μ : ℂ)) *
        z ^ ((1 : ℂ) - (ρ : ℂ)) *
        fractionalDeriv (μ - ρ) (fun w ↦ w ^ ((μ : ℂ) - 1) * f w) z := rfl

/-- Series multiplier $\frac{\Gamma(\rho)\Gamma(n + \mu)}{\Gamma(\mu)\Gamma(n + \rho)}$ (`0` at
`n = 0`) appearing in the Tremblay operator (`main.tex:210-213`). -/
@[expose] noncomputable def tremblayCoeff (μ ρ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (Real.Gamma ρ * Real.Gamma (n + μ)) / (Real.Gamma μ * Real.Gamma (n + ρ))

/-- Definitional formula for `tremblayCoeff`. -/
theorem tremblayCoeff_def (μ ρ : ℝ) (n : ℕ) :
    tremblayCoeff μ ρ n = if n = 0 then 0
      else (Real.Gamma ρ * Real.Gamma (n + μ)) / (Real.Gamma μ * Real.Gamma (n + ρ)) := rfl

@[simp]
theorem tremblayCoeff_zero (μ ρ : ℝ) : tremblayCoeff μ ρ 0 = 0 := by
  simp [tremblayCoeff_def]

@[simp]
theorem tremblayCoeff_one {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    tremblayCoeff μ ρ 1 = μ / ρ := by
  simp only [tremblayCoeff_def, one_ne_zero, ↓reduceIte]
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hGρ : Real.Gamma ρ ≠ 0 := (Real.Gamma_pos_of_pos hρ).ne'
  have h1μ : Real.Gamma ((1 : ℕ) + μ) = μ * Real.Gamma μ := by
    rw [Nat.cast_one, add_comm]; exact Real.Gamma_add_one hμ.ne'
  have h1ρ : Real.Gamma ((1 : ℕ) + ρ) = ρ * Real.Gamma ρ := by
    rw [Nat.cast_one, add_comm]; exact Real.Gamma_add_one hρ.ne'
  rw [h1μ, h1ρ]
  field_simp [hGμ, hGρ]

/-- Recurrence `tremblayCoeff μ ρ (n + 1) = ((n + μ) / (n + ρ)) * tremblayCoeff μ ρ n` for
`1 ≤ n`. -/
theorem tremblayCoeff_succ {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    tremblayCoeff μ ρ (n + 1) = ((n + μ) / (n + ρ)) * tremblayCoeff μ ρ n := by
  have hn0 : n ≠ 0 := by omega
  have hns : n + 1 ≠ 0 := Nat.succ_ne_zero n
  simp only [tremblayCoeff_def, hns, hn0, ↓reduceIte]
  have hnμ_pos : (0 : ℝ) < n + μ := by positivity
  have hnρ_pos : (0 : ℝ) < n + ρ := by positivity
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hGρ : Real.Gamma ρ ≠ 0 := (Real.Gamma_pos_of_pos hρ).ne'
  have hGnμ : Real.Gamma (n + μ) ≠ 0 := (Real.Gamma_pos_of_pos hnμ_pos).ne'
  have hGnρ : Real.Gamma (n + ρ) ≠ 0 := (Real.Gamma_pos_of_pos hnρ_pos).ne'
  have haddμ : Real.Gamma (((n + 1 : ℕ) : ℝ) + μ) = (n + μ) * Real.Gamma (n + μ) := by
    rw [Nat.cast_succ, add_right_comm]
    exact Real.Gamma_add_one hnμ_pos.ne'
  have haddρ : Real.Gamma (((n + 1 : ℕ) : ℝ) + ρ) = (n + ρ) * Real.Gamma (n + ρ) := by
    rw [Nat.cast_succ, add_right_comm]
    exact Real.Gamma_add_one hnρ_pos.ne'
  rw [haddμ, haddρ]
  field_simp [hGμ, hGρ, hGnμ, hGnρ, hnρ_pos.ne']

/-- Positivity of `tremblayCoeff μ ρ n` for `0 < μ`, `0 < ρ`, and `1 ≤ n`. -/
theorem tremblayCoeff_pos {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    0 < tremblayCoeff μ ρ n := by
  have hn0 : n ≠ 0 := by omega
  simp only [tremblayCoeff_def, hn0, ↓reduceIte]
  have h1 := Real.Gamma_pos_of_pos hρ
  have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + μ)
  have h3 := Real.Gamma_pos_of_pos hμ
  have h4 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + ρ)
  positivity

/-- Unit-square Tremblay coefficient growth bound `tremblayCoeff μ ρ n ≤ (μ / ρ) * n` for
`0 < μ ≤ 1`, `0 < ρ`, and `n : ℕ`. -/
theorem tremblayCoeff_le_mul {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) :
    ∀ n : ℕ, tremblayCoeff μ ρ n ≤ (μ / ρ) * n := by
  intro n
  match n with
  | 0 => simp
  | 1 => simp [tremblayCoeff_one hμ0 hρ0]
  | k + 2 =>
    have ih := tremblayCoeff_le_mul hμ0 hμ1 hρ0 (k + 1)
    have hpos := tremblayCoeff_pos hμ0 hρ0 (n := k + 1) (by omega)
    rw [tremblayCoeff_succ hμ0 hρ0 (n := k + 1) (by omega)]
    have hrat : (((k + 1 : ℕ) : ℝ) + μ) / (((k + 1 : ℕ) : ℝ) + ρ) ≤
        ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hkr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + ρ := by positivity
      rw [div_le_div_iff₀ hkr hk1]
      push_cast
      nlinarith
    have hmul := mul_le_mul hrat ih hpos.le (by positivity)
    calc
      (((k + 1 : ℕ) : ℝ) + μ) / (((k + 1 : ℕ) : ℝ) + ρ) * tremblayCoeff μ ρ (k + 1)
          ≤ ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * ((μ / ρ) * ((k + 1 : ℕ) : ℝ)) := hmul
      _ = (μ / ρ) * ((k + 2 : ℕ) : ℝ) := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk1]

/-- For `μ = ρ > 0`, `tremblayCoeff μ μ n = 1` for all `n ≥ 1`. -/
theorem tremblayCoeff_self {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    tremblayCoeff μ μ n = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [tremblayCoeff_def, hn0, ↓reduceIte]
  have h1 := Real.Gamma_pos_of_pos hμ
  have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + μ)
  have hne : Real.Gamma ((n : ℝ) + μ) * Real.Gamma μ ≠ 0 := mul_ne_zero h2.ne' h1.ne'
  rw [mul_comm (Real.Gamma μ), div_self hne]

/-- Power-series Tremblay operator `I_z^{μ, ρ} f(z)` (`main.tex:210-213`), valid on
`Metric.ball (0 : ℂ) 1` for all `0 < μ ≤ 1`, `0 < ρ ≤ 1`. -/
@[expose] noncomputable def tremblayOp (μ ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * z ^ n

/-- Definitional formula for `tremblayOp`. -/
theorem tremblayOp_def (μ ρ : ℝ) (f : ℂ → ℂ) :
    tremblayOp μ ρ f = fun z : ℂ ↦
      ∑' n : ℕ, (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * z ^ n := rfl

/-- Pointwise evaluation formula for `tremblayOp`. -/
@[simp, grind =]
theorem tremblayOp_apply (μ ρ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    tremblayOp μ ρ f z =
      ∑' n : ℕ, (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * z ^ n := rfl

/-- Evaluation of `tremblayOp` at `0`. -/
theorem tremblayOp_zero (μ ρ : ℝ) (f : ℂ → ℂ) : tremblayOp μ ρ f 0 = 0 := by
  rw [tremblayOp_apply, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma summable_norm_taylorCoeffZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f n * z ^ n‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr_lt : (r : ℝ≥0∞) < 1 := by
    exact_mod_cast (by change (‖z‖ + 1) / 2 < 1; linarith : (r : ℝ) < 1)
  have hrad := (Complex.hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ (Complex.taylorCoeffZero f)).norm_mul_pow_le_of_lt_radius
      (hr_lt.trans_le hrad)
  have hr_pos : 0 < (r : ℝ) := by change 0 < (‖z‖ + 1) / 2; positivity
  have hratio_lt : ‖‖z‖ / (r : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hr_pos.le),
      div_lt_one hr_pos]
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr_pos.le)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hr_pos.le)]
        at hratio_lt)).mul_left C)
  have hCn := hC n
  rw [FormalMultilinearSeries.ofScalars_norm] at hCn
  rw [norm_mul, norm_pow]
  calc
    ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n
        = (‖Complex.taylorCoeffZero f n‖ * (r : ℝ) ^ n) * (‖z‖ / (r : ℝ)) ^ n := by
          rw [div_pow]; field_simp [pow_ne_zero n hr_pos.ne']
    _ ≤ C * (‖z‖ / (r : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_right hCn (pow_nonneg (div_nonneg (norm_nonneg _) hr_pos.le) n)

private lemma summable_norm_tremblayOp_term {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖(tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * z ^ n‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr_lt : (r : ℝ≥0∞) < 1 := by
    exact_mod_cast (by change (‖z‖ + 1) / 2 < 1; linarith : (r : ℝ) < 1)
  have hrad := (Complex.hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ (Complex.taylorCoeffZero f)).norm_mul_pow_le_of_lt_radius
      (hr_lt.trans_le hrad)
  have hr_pos : 0 < (r : ℝ) := by change 0 < (‖z‖ + 1) / 2; positivity
  have hratio_lt : ‖‖z‖ / (r : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hr_pos.le),
      div_lt_one hr_pos]
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  have hsum_nat := (summable_pow_mul_geometric_of_norm_lt_one 1 hratio_lt).mul_left ((μ / ρ) * C)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_nat
  have hCn := hC n
  rw [FormalMultilinearSeries.ofScalars_norm] at hCn
  have htc_nn : 0 ≤ tremblayCoeff μ ρ n := by
    rcases n with _ | k
    · simp
    · exact (tremblayCoeff_pos hμ0 hρ0 (n := k + 1) (by omega)).le
  have htc_le := tremblayCoeff_le_mul hμ0 hμ1 hρ0 n
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg htc_nn, norm_pow]
  calc
    tremblayCoeff μ ρ n * ‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n
        ≤ ((μ / ρ) * n) * (‖Complex.taylorCoeffZero f n‖ * ‖z‖ ^ n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right htc_le
            (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) n))
    _ = ((μ / ρ) * n) * ((‖Complex.taylorCoeffZero f n‖ * (r : ℝ) ^ n) * (‖z‖ / (r : ℝ)) ^ n) := by
          rw [div_pow]; field_simp [pow_ne_zero n hr_pos.ne']
    _ ≤ ((μ / ρ) * n) * (C * (‖z‖ / (r : ℝ)) ^ n) := by gcongr
    _ = (μ / ρ) * C * ((n : ℝ) ^ 1 * (‖z‖ / (r : ℝ)) ^ n) := by
          simp only [pow_one]; ring

/-- Series convergence of `tremblayOp μ ρ f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_tremblayOp {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * z ^ n)
      (tremblayOp μ ρ f z) :=
  (summable_norm_tremblayOp_term hμ0 hμ1 hρ0 hf hz).of_norm.hasSum

/-- Complex differentiability of `tremblayOp μ ρ f` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_tremblayOp {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (tremblayOp μ ρ f) (Metric.ball 0 1) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * z ^ n)
        (tremblayOp μ ρ f z) := fun _ hz ↦ hasSum_tremblayOp hμ0 hμ1 hρ0 hf hz
  have hfps : HasFPowerSeriesOnBall (tremblayOp μ ρ f)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n)) 0 1 := by
    refine ⟨?_, zero_lt_one, fun {y} hy ↦ ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
      have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
      have hmem : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
        exact hr1
      have hlim : Tendsto
          (fun n : ℕ ↦ ‖(tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n *
            ((r : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using
          (summable_norm_tremblayOp_term hμ0 hμ1 hρ0 hf hmem).tendsto_cofinite_zero.norm
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
      exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
        simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg r.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
          mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    · have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
        simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
      have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 := heball ▸ hy
      rw [zero_add]
      exact (hsum y hy_ball).congr_fun fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  exact heball ▸ hfps.differentiableOn

/-- Taylor coefficients of `tremblayOp μ ρ f` at the origin. -/
@[simp]
theorem taylorCoeffZero_tremblayOp {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (tremblayOp μ ρ f) n =
      (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_tremblayOp hμ0 hμ1 hρ0 hf hz) n

/-- General Taylor-coefficient shift for the derivative:
`Complex.taylorCoeffZero (deriv g) n = (n + 1 : ℂ) * Complex.taylorCoeffZero g (n + 1)`. -/
theorem taylorCoeffZero_deriv (g : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (deriv g) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero g (n + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac]

/-- When `μ = ρ = 1` and `f 0 = 0`, `tremblayOp 1 1 f` agrees with `f` on `Metric.ball (0 : ℂ) 1`.
-/
theorem tremblayOp_one_one_eqOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) : Set.EqOn (tremblayOp 1 1 f) f (Metric.ball 0 1) := by
  intro z hz
  have h1 := hasSum_tremblayOp zero_lt_one le_rfl zero_lt_one hf hz
  have h2 := Complex.hasSum_taylorCoeffZero_mul_pow hf hz
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rcases n with _ | k
  · simp [hf0, Complex.taylorCoeffZero_zero]
  · rw [tremblayCoeff_self zero_lt_one (by omega), Complex.ofReal_one, one_mul]

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hw), Complex.cpow_def_of_ne_zero hrC,
    Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add, ← add_mul]
  congr 2
  apply Complex.ext
  · simp only [Complex.add_re, Complex.log_re, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hw)]
  · simp only [Complex.add_im, Complex.log_im, Complex.arg_real_mul w hr,
      Complex.arg_ofReal_of_nonneg hr.le, zero_add]

private lemma integral_tremblay_eq {μ ρ : ℝ} (hμ0 : 0 < μ) (hdiff : μ - ρ < 1)
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {w : ℂ} (hw_ball : w ∈ Metric.ball (0 : ℂ) 1) (hw_slit : w ∈ Complex.slitPlane) :
    (∫ t in (0 : ℝ)..1,
        (((t : ℂ) * w) ^ ((μ : ℂ) - 1) * f ((t : ℂ) * w)) /
          (w - (t : ℂ) * w) ^ ((μ - ρ : ℝ) : ℂ) * w) =
      w ^ (ρ : ℂ) * ∑' n : ℕ, Complex.taylorCoeffZero f n *
        Complex.betaIntegral ((n : ℂ) + μ) (1 - ((μ - ρ : ℝ) : ℂ)) * w ^ n := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hae_Ioo : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hmem : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    have hne1 : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hmem, hne1] with t ht ht1
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  let β_v : ℂ := 1 - ((μ - ρ : ℝ) : ℂ)
  have hβ_re : 0 < β_v.re := by
    change 0 < (1 - ((μ - ρ : ℝ) : ℂ)).re
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  let term : ℕ → ℝ → ℂ := fun n t ↦
    (Complex.taylorCoeffZero f n * w ^ n) *
      ((t : ℂ) ^ (((n : ℂ) + μ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1))
  let g₀ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((μ : ℂ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)
  have hg₀_int : IntegrableOn g₀ (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (by simpa using hμ0) hβ_re)
  have hterm_int : ∀ n : ℕ, IntegrableOn (term n) (Set.Ioc (0 : ℝ) 1) volume := fun n ↦ by
    have hu : 0 < ((n : ℂ) + μ).re := by
      rw [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      positivity
    have hbi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hβ_re)
    exact hbi.const_mul _
  have hnorm_le : ∀ n : ℕ, ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖term n t‖ₑ ≤ ENNReal.ofReal ‖Complex.taylorCoeffZero f n * w ^ n‖ * ‖g₀ t‖ₑ := by
    intro n
    filter_upwards [hae_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hpow_le : ‖(t : ℂ) ^ (((n : ℂ) + μ) - 1)‖ ≤ ‖(t : ℂ) ^ ((μ : ℂ) - 1)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le ?_
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
        Complex.one_re]
      linarith
    have hle : ‖term n t‖ ≤ ‖Complex.taylorCoeffZero f n * w ^ n‖ * ‖g₀ t‖ := by
      dsimp only [term, g₀]
      simp only [norm_mul]
      gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hsum_enorm : (∑' n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖term n t‖ₑ) ≠ ⊤ := by
    have hg₀_lt : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g₀ t‖ₑ) ≠ ⊤ :=
      hg₀_int.integrable.2.ne
    have hsum_w := summable_norm_taylorCoeffZero_mul_pow hf.differentiableOn hw_ball
    have hsum_enn : (∑' n : ℕ, ENNReal.ofReal ‖Complex.taylorCoeffZero f n * w ^ n‖) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_w]
      exact ENNReal.ofReal_ne_top
    have hbound : ∑' n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖term n t‖ₑ ≤
        (∑' n : ℕ, ENNReal.ofReal ‖Complex.taylorCoeffZero f n * w ^ n‖) *
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g₀ t‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun n ↦ ?_
      calc
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖term n t‖ₑ
            ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal ‖Complex.taylorCoeffZero f n * w ^ n‖ * ‖g₀ t‖ₑ :=
              lintegral_mono_ae (hnorm_le n)
        _ = ENNReal.ofReal ‖Complex.taylorCoeffZero f n * w ^ n‖ *
              ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g₀ t‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum_enn hg₀_lt) hbound
  have h_ae_eq : (fun t : ℝ ↦
        (((t : ℂ) * w) ^ ((μ : ℂ) - 1) * f ((t : ℂ) * w)) /
          (w - (t : ℂ) * w) ^ ((μ - ρ : ℝ) : ℂ) * w) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      fun t : ℝ ↦ w ^ (ρ : ℂ) * ∑' n : ℕ, term n t := by
    filter_upwards [hae_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htw_ball : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      nlinarith [mem_ball_zero_iff.mp hw_ball, norm_nonneg w]
    have hsum_f : HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n)
        (f ((t : ℂ) * w)) := Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn htw_ball
    have hsub_w : w - (t : ℂ) * w = ((1 - t : ℝ) : ℂ) * w := by push_cast; ring
    have hpow1 : ((t : ℂ) * w) ^ ((μ : ℂ) - 1) = (t : ℂ) ^ ((μ : ℂ) - 1) * w ^ ((μ : ℂ) - 1) :=
      ofReal_mul_cpow ht0 hw0 _
    have hpow2 : (((1 - t : ℝ) : ℂ) * w) ^ ((μ - ρ : ℝ) : ℂ) =
        ((1 - t : ℝ) : ℂ) ^ ((μ - ρ : ℝ) : ℂ) * w ^ ((μ - ρ : ℝ) : ℂ) :=
      ofReal_mul_cpow h1t hw0 _
    have hpow_w : w ^ ((μ : ℂ) - 1) / w ^ ((μ - ρ : ℝ) : ℂ) * w = w ^ (ρ : ℂ) := by
      rw [← Complex.cpow_sub _ _ hw0]
      nth_rw 2 [← Complex.cpow_one w]
      rw [← Complex.cpow_add _ _ hw0]
      congr 1; push_cast; ring
    have hpow_1t : (((1 - t : ℝ) : ℂ) ^ ((μ - ρ : ℝ) : ℂ))⁻¹ = (1 - (t : ℂ)) ^ (β_v - 1) := by
      rw [← Complex.cpow_neg]
      congr 1
      · push_cast; ring
      · dsimp only [β_v]; push_cast; ring
    have hterm_eq : (fun n : ℕ ↦ w ^ (ρ : ℂ) * term n t) = fun n : ℕ ↦
        w ^ (ρ : ℂ) * ((t : ℂ) ^ ((μ : ℂ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)) *
          (Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n) := by
      ext n
      have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have htn : (t : ℂ) ^ ((μ : ℂ) - 1) * (t : ℂ) ^ n = (t : ℂ) ^ (((n : ℂ) + μ) - 1) := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ htC_ne]
        congr 1; ring
      dsimp only [term]
      rw [mul_pow, ← htn]
      ring
    have hf_eq : f ((t : ℂ) * w) =
        ∑' n : ℕ, Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n := hsum_f.tsum_eq.symm
    rw [hsub_w, hpow1, hpow2, hf_eq]
    calc
      ((t : ℂ) ^ ((μ : ℂ) - 1) * w ^ ((μ : ℂ) - 1) *
            ∑' n : ℕ, Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n) /
          (((1 - t : ℝ) : ℂ) ^ ((μ - ρ : ℝ) : ℂ) * w ^ ((μ - ρ : ℝ) : ℂ)) * w
          = (w ^ ((μ : ℂ) - 1) / w ^ ((μ - ρ : ℝ) : ℂ) * w) *
              ((t : ℂ) ^ ((μ : ℂ) - 1) * (((1 - t : ℝ) : ℂ) ^ ((μ - ρ : ℝ) : ℂ))⁻¹) *
              ∑' n : ℕ, Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n := by ring
      _ = w ^ (ρ : ℂ) * ((t : ℂ) ^ ((μ : ℂ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)) *
            ∑' n : ℕ, Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n := by
          rw [hpow_w, hpow_1t]
      _ = ∑' n : ℕ, w ^ (ρ : ℂ) * ((t : ℂ) ^ ((μ : ℂ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)) *
            (Complex.taylorCoeffZero f n * ((t : ℂ) * w) ^ n) := tsum_mul_left.symm
      _ = ∑' n : ℕ, w ^ (ρ : ℂ) * term n t := by simp_rw [hterm_eq]
      _ = w ^ (ρ : ℂ) * ∑' n : ℕ, term n t := tsum_mul_left
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_congr_ae h_ae_eq,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_tsum (fun n ↦ (hterm_int n).aestronglyMeasurable) hsum_enorm]
  congr 1
  refine tsum_congr fun n ↦ ?_
  dsimp only [term]
  rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  change (Complex.taylorCoeffZero f n * w ^ n) *
      Complex.betaIntegral ((n : ℂ) + μ) β_v = _
  ring

/-- Equivalence between the analytic Tremblay operator `tremblayFractionalDeriv` (,
`main.tex:201-205`) and the series operator `tremblayOp` (`main.tex:210-213`) on
`Metric.ball (0 : ℂ) 1 ∩ Complex.slitPlane`. -/
theorem tremblayFractionalDeriv_eq_tremblayOp {μ ρ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) (hdiff : μ - ρ < 1)
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    {z : ℂ} (hz_ball : z ∈ Metric.ball (0 : ℂ) 1) (hz_slit : z ∈ Complex.slitPlane) :
    tremblayFractionalDeriv μ ρ f z = tremblayOp μ ρ f z := by
  let β_v : ℂ := 1 - ((μ - ρ : ℝ) : ℂ)
  let c : ℕ → ℂ := fun n ↦
    Complex.taylorCoeffZero f n * Complex.betaIntegral ((n : ℂ) + μ) β_v
  let H : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * w ^ n
  let g₀ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((μ : ℂ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)
  have hβ_re : 0 < β_v.re := by
    change 0 < (1 - ((μ - ρ : ℝ) : ℂ)).re
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hg₀_int : IntegrableOn g₀ (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (by simpa using hμ0) hβ_re)
  let M : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, ‖g₀ t‖
  have hbeta_le : ∀ n : ℕ, ‖Complex.betaIntegral ((n : ℂ) + μ) β_v‖ ≤ M := fun n ↦ by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    have hnorm_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖(t : ℂ) ^ (((n : ℂ) + μ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)‖ ≤ ‖g₀ t‖ := by
      have hmem : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioc (0 : ℝ) 1 :=
        ae_restrict_mem measurableSet_Ioc
      have hne1 : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ≠ 1 := by
        rw [ae_iff]; simp
      filter_upwards [hmem, hne1] with t ht ht1
      have ht0 : 0 < t := ht.1
      have hpow_le : ‖(t : ℂ) ^ (((n : ℂ) + μ) - 1)‖ ≤ ‖(t : ℂ) ^ ((μ : ℂ) - 1)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        refine Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 ?_
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
          Complex.one_re]
        linarith
      dsimp only [g₀]
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    calc
      ‖∫ t in Set.Ioc (0 : ℝ) 1,
          (t : ℂ) ^ (((n : ℂ) + μ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)‖
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
              ‖(t : ℂ) ^ (((n : ℂ) + μ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖g₀ t‖ := by
          have hu : 0 < ((n : ℂ) + μ).re := by
            rw [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]; positivity
          have hn_int : IntegrableOn
              (fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) + μ) - 1) * (1 - (t : ℂ)) ^ (β_v - 1))
              (Set.Ioc (0 : ℝ) 1) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
              (Complex.betaIntegral_convergent hu hβ_re)
          exact integral_mono_ae hn_int.norm hg₀_int.norm hnorm_ae
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ M * ‖Complex.taylorCoeffZero f n‖ := fun n ↦ by
    dsimp only [c]
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbeta_le n) (norm_nonneg _)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  let R : ℝ := (‖z‖ + 1) / 2
  have hR_pos : 0 < R := by positivity
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; change ‖z‖ < (‖z‖ + 1) / 2; linarith
  have hR1 : R < 1 := by change (‖z‖ + 1) / 2 < 1; linarith
  let r' : ℝ≥0 := ⟨(R + 1) / 2, by positivity⟩
  have hr'_lt : (r' : ℝ≥0∞) < 1 := by
    exact_mod_cast (by change (R + 1) / 2 < 1; linarith : (r' : ℝ) < 1)
  have hrad := (Complex.hasFPowerSeriesOnBall_taylorCoeffZero hf.differentiableOn).r_le
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℂ (Complex.taylorCoeffZero f)).norm_mul_pow_le_of_lt_radius
      (hr'_lt.trans_le hrad)
  have hr'_pos : 0 < (r' : ℝ) := by change 0 < (R + 1) / 2; positivity
  have hRr'_lt : ‖R / (r' : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR_pos.le hr'_pos.le), div_lt_one hr'_pos]
    change R < (R + 1) / 2; linarith
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * (M * ‖Complex.taylorCoeffZero f n‖) * R ^ (n - 1)
  have hu_sum : Summable u := by
    have hmaj := (summable_pow_mul_geometric_of_norm_lt_one 1 hRr'_lt).mul_left (M * C / R)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
    rcases n with _ | k
    · simp [u]
    · have hCk := hC (k + 1)
      rw [FormalMultilinearSeries.ofScalars_norm] at hCk
      dsimp only [u]
      rw [Nat.add_one_sub_one]
      have hrp : (r' : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr'_pos.ne'
      have hpow_gen : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
          a ^ k = (b ^ (k + 1) / a) * (a / b) ^ (k + 1) := fun a b ha hb ↦ by
        rw [div_pow]; field_simp; ring
      have hpow_eq := hpow_gen R (r' : ℝ) hR_pos.ne' hr'_pos.ne'
      calc
        ((k + 1 : ℕ) : ℝ) * (M * ‖Complex.taylorCoeffZero f (k + 1)‖) * R ^ k
            = ((k + 1 : ℕ) : ℝ) * M * (‖Complex.taylorCoeffZero f (k + 1)‖ * (r' : ℝ) ^ (k + 1)) *
                ((R / (r' : ℝ)) ^ (k + 1) / R) := by
              rw [hpow_eq]; ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * M * C * ((R / (r' : ℝ)) ^ (k + 1) / R) := by
              gcongr
        _ = M * C / R * (((k + 1 : ℕ) : ℝ) ^ 1 * (R / (r' : ℝ)) ^ (k + 1)) := by
              rw [pow_one]; ring
  have hH_deriv : HasDerivAt H (∑' n : ℕ, (n : ℂ) * c n * z ^ (n - 1)) z := by
    have h0_sum : Summable (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      simp [zero_pow hn]
    have hg'_bound : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
        ‖(n : ℂ) * c n * y ^ (n - 1)‖ ≤ u n := by
      intro n y hy
      have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      dsimp only [u]
      gcongr
      exact hc_le n
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun n w ↦ c n * w ^ n)
      (g' := fun n w ↦ (n : ℂ) * c n * w ^ (n - 1))
      hu_sum isOpen_ball (convex_ball 0 R).isPreconnected
      (fun n y _ ↦ ((hasDerivAt_pow n y).const_mul (c n)).congr_deriv (by ring))
      hg'_bound (mem_ball_self hR_pos) h0_sum hzR
  have hw_deriv : HasDerivAt (fun w : ℂ ↦ w ^ (ρ : ℂ)) ((ρ : ℂ) * z ^ ((ρ : ℂ) - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const hz_slit
  have hprod_deriv := hw_deriv.mul hH_deriv
  have hG_ev : (fun w : ℂ ↦
        ∫ t in (0 : ℝ)..1,
          (((t : ℂ) * w) ^ ((μ : ℂ) - 1) * f ((t : ℂ) * w)) /
            (w - (t : ℂ) * w) ^ ((μ - ρ : ℝ) : ℂ) * w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ w ^ (ρ : ℂ) * H w := by
    filter_upwards [(isOpen_ball.inter Complex.isOpen_slitPlane).mem_nhds ⟨hz_ball, hz_slit⟩]
      with w hw
    exact integral_tremblay_eq hμ0 hdiff hf hw.1 hw.2
  have hG_deriv_eq : deriv (fun w : ℂ ↦
        ∫ t in (0 : ℝ)..1,
          (((t : ℂ) * w) ^ ((μ : ℂ) - 1) * f ((t : ℂ) * w)) /
            (w - (t : ℂ) * w) ^ ((μ - ρ : ℝ) : ℂ) * w) z =
      (ρ : ℂ) * z ^ ((ρ : ℂ) - 1) * H z +
        z ^ (ρ : ℂ) * ∑' n : ℕ, (n : ℂ) * c n * z ^ (n - 1) :=
    hG_ev.deriv_eq.trans hprod_deriv.deriv
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hz_pow_split : z ^ (ρ : ℂ) = z ^ ((ρ : ℂ) - 1) * z := by
    nth_rw 3 [← Complex.cpow_one z]
    rw [← Complex.cpow_add _ _ hz0]
    congr 1; ring
  have hz_pow_cancel : z ^ ((1 : ℂ) - (ρ : ℂ)) * z ^ ((ρ : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hz0]
    have : ((1 : ℂ) - (ρ : ℂ)) + ((ρ : ℂ) - 1) = 0 := by ring
    rw [this, Complex.cpow_zero]
  have hz_mul_tsum : z * ∑' n : ℕ, (n : ℂ) * c n * z ^ (n - 1) =
      ∑' n : ℕ, (n : ℂ) * c n * z ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rcases n with _ | k
    · simp
    · simp only [Nat.add_one_sub_one]; ring
  have hH_sum : Summable (fun n : ℕ ↦ c n * z ^ n) := by
    have h0 := summable_norm_taylorCoeffZero_mul_pow hf.differentiableOn hz_ball
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h0.mul_left M)).of_norm
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hc_le n) (norm_nonneg _)).trans_eq
      (by rw [mul_assoc, ← norm_mul])
  have hH'_sum : Summable (fun n : ℕ ↦ (n : ℂ) * c n * z ^ n) := by
    have hzr_lt : ‖‖z‖ / (r' : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg z) hr'_pos.le),
        div_lt_one hr'_pos]
      exact (mem_ball_zero_iff.mp hzR).trans (by change R < (R + 1) / 2; linarith)
    have hmaj := (summable_pow_mul_geometric_of_norm_lt_one 1 hzr_lt).mul_left (M * C)
    have hterm_le : ∀ n : ℕ,
        ‖(n : ℂ) * c n * z ^ n‖ ≤ M * C * ((n : ℝ) ^ 1 * (‖z‖ / (r' : ℝ)) ^ n) := by
      intro n
      have hCn := hC n
      rw [FormalMultilinearSeries.ofScalars_norm] at hCn
      have hrp : (r' : ℝ) ^ n ≠ 0 := pow_ne_zero n hr'_pos.ne'
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        (n : ℝ) * ‖c n‖ * ‖z‖ ^ n
            ≤ (n : ℝ) * (M * ‖Complex.taylorCoeffZero f n‖) * ‖z‖ ^ n := by
              gcongr; exact hc_le n
        _ = (n : ℝ) * M * ((‖Complex.taylorCoeffZero f n‖ * (r' : ℝ) ^ n) *
              (‖z‖ / (r' : ℝ)) ^ n) := by
            rw [div_pow]; field_simp [hrp]
        _ ≤ (n : ℝ) * M * (C * (‖z‖ / (r' : ℝ)) ^ n) := by gcongr
        _ = M * C * ((n : ℝ) ^ 1 * (‖z‖ / (r' : ℝ)) ^ n) := by
            rw [pow_one]; ring
    exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj).of_norm
  have hfac_split : (ρ : ℂ) * z ^ ((ρ : ℂ) - 1) * H z +
      z ^ ((ρ : ℂ) - 1) * z * ∑' n : ℕ, (n : ℂ) * c n * z ^ (n - 1) =
    z ^ ((ρ : ℂ) - 1) * ((ρ : ℂ) * H z + z * ∑' n : ℕ, (n : ℂ) * c n * z ^ (n - 1)) := by
    ring
  rw [tremblayFractionalDeriv_apply, fractionalDeriv_apply, hG_deriv_eq, hz_pow_split,
    hfac_split, hz_mul_tsum]
  have hcomb : (ρ : ℂ) * H z + ∑' n : ℕ, (n : ℂ) * c n * z ^ n =
      ∑' n : ℕ, ((n : ℂ) + (ρ : ℂ)) * c n * z ^ n := by
    dsimp only [H]
    rw [← tsum_mul_left, ← (hH_sum.mul_left (ρ : ℂ)).tsum_add hH'_sum]
    refine tsum_congr fun n ↦ by ring
  have hgrp_split : (Complex.Gamma (ρ : ℂ) / Complex.Gamma (μ : ℂ)) * z ^ ((1 : ℂ) - (ρ : ℂ)) *
      (Complex.Gamma (1 - ((μ - ρ : ℝ) : ℂ)))⁻¹ * z ^ ((ρ : ℂ) - 1) =
    ((Complex.Gamma (ρ : ℂ) / Complex.Gamma (μ : ℂ)) *
      (Complex.Gamma (1 - ((μ - ρ : ℝ) : ℂ)))⁻¹) *
      (z ^ ((1 : ℂ) - (ρ : ℂ)) * z ^ ((ρ : ℂ) - 1)) := by ring
  rw [hcomb, ← mul_assoc, ← mul_assoc, hgrp_split, hz_pow_cancel, mul_one,
    ← tsum_mul_left, tremblayOp_apply]
  refine tsum_congr fun n ↦ ?_
  rcases n with _ | k
  · simp [c, hf.taylorCoeffZero_eq_zero]
  · set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < m + μ := by positivity
    have hm_re : 0 < ((m : ℂ) + μ).re := by
      rw [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]; exact hm_pos
    have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hm_re hβ_re
    have hmρ_ne : (m : ℂ) + (ρ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [hρ0]
    have hadd_eq : ((m : ℂ) + μ) + β_v = ((m : ℂ) + ρ) + 1 := by
      dsimp only [β_v]; push_cast; ring
    have hG_add : Complex.Gamma (((m : ℂ) + μ) + β_v) =
        ((m : ℂ) + ρ) * Complex.Gamma ((m : ℂ) + ρ) := by
      rw [hadd_eq]
      exact Complex.Gamma_add_one _ hmρ_ne
    have hG_mρ : Complex.Gamma ((m : ℂ) + ρ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        rw [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]; positivity)
    have hG_β : Complex.Gamma β_v ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβ_re
    have hG_μ : Complex.Gamma (μ : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simpa using hμ0)
    have hbeta_eq : ((m : ℂ) + ρ) * Complex.betaIntegral ((m : ℂ) + μ) β_v =
        Complex.Gamma ((m : ℂ) + μ) * Complex.Gamma β_v / Complex.Gamma ((m : ℂ) + ρ) := by
      rw [hG_add] at hbg
      apply eq_div_of_mul_eq hG_mρ
      linear_combination hbg.symm
    have hcoeff_eq : ((tremblayCoeff μ ρ m : ℝ) : ℂ) =
        (Complex.Gamma (ρ : ℂ) / Complex.Gamma (μ : ℂ)) * (Complex.Gamma β_v)⁻¹ *
          (((m : ℂ) + ρ) * Complex.betaIntegral ((m : ℂ) + μ) β_v) := by
      rw [hbeta_eq]
      have hm_ne : m ≠ 0 := Nat.succ_ne_zero k
      simp only [tremblayCoeff_def, hm_ne, ↓reduceIte]
      push_cast
      rw [← Complex.Gamma_ofReal ρ, ← Complex.Gamma_ofReal μ,
        ← Complex.Gamma_ofReal (m + μ), ← Complex.Gamma_ofReal (m + ρ)]
      push_cast
      field_simp [hG_μ, hG_β, hG_mρ]
    dsimp only [c]
    rw [hcoeff_eq]
    dsimp only [β_v]
    push_cast
    ring

/-! ### 2. Subordination Classes $\mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}$,
$\mathfrak{R}_{\Sigma,\gamma}$, $\mathfrak{R}_{\Sigma}$ (Defs 3–5) -/

/-- The subordination expression
$1 + \frac{1}{\gamma} \left( \frac{\rho (I_z^{\mu,\rho} f(z))'}{\mu} - 1 \right)$
from Definition 3 (`main.tex:320-322`). -/
@[expose] noncomputable def tremblaySubordFun (μ ρ : ℝ) (γ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 + γ⁻¹ * ((ρ : ℂ) / (μ : ℂ) * deriv (tremblayOp μ ρ f) z - 1)

/-- Definitional formula for `tremblaySubordFun`. -/
theorem tremblaySubordFun_def (μ ρ : ℝ) (γ : ℂ) (f : ℂ → ℂ) :
    tremblaySubordFun μ ρ γ f = fun z : ℂ ↦
      1 + γ⁻¹ * ((ρ : ℂ) / (μ : ℂ) * deriv (tremblayOp μ ρ f) z - 1) := rfl

/-- Pointwise evaluation formula for `tremblaySubordFun`. -/
@[simp, grind =]
theorem tremblaySubordFun_apply (μ ρ : ℝ) (γ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    tremblaySubordFun μ ρ γ f z =
      1 + γ⁻¹ * ((ρ : ℂ) / (μ : ℂ) * deriv (tremblayOp μ ρ f) z - 1) := rfl

/-- Complex differentiability of `tremblaySubordFun μ ρ γ f` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_tremblaySubordFun {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    (γ : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (tremblaySubordFun μ ρ γ f) (Metric.ball 0 1) := by
  have hder : DifferentiableOn ℂ (deriv (tremblayOp μ ρ f)) (Metric.ball 0 1) :=
    ((differentiableOn_tremblayOp hμ0 hμ1 hρ0 hf).analyticOnNhd
      isOpen_ball).deriv.differentiableOn
  exact (differentiableOn_const 1).add
    ((differentiableOn_const γ⁻¹).mul
      (((differentiableOn_const _).mul hder).sub (differentiableOn_const 1)))

/-- Value at `0`: `tremblaySubordFun μ ρ γ f 0 = 1` when `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem tremblaySubordFun_zero {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    (γ : ℂ) {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    tremblaySubordFun μ ρ γ f 0 = 1 := by
  have hder : deriv (tremblayOp μ ρ f) 0 = (μ : ℂ) / (ρ : ℂ) := by
    have h0 := taylorCoeffZero_deriv (tremblayOp μ ρ f) 0
    rw [Complex.taylorCoeffZero_zero, Nat.zero_add, Nat.cast_one, one_mul,
      taylorCoeffZero_tremblayOp hμ0 hμ1 hρ0 hf.differentiableOn 1,
      tremblayCoeff_one hμ0 hρ0, hf.taylorCoeffZero_eq_one, mul_one] at h0
    push_cast at h0 ⊢
    exact h0
  rw [tremblaySubordFun_apply, hder]
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  field_simp [hμC, hρC]
  ring

/-- Taylor coefficients of `tremblaySubordFun μ ρ γ f` for `k ≥ 1`:
`((k + 1) * (ρ / μ) * tremblayCoeff μ ρ (k + 1)) / γ * Complex.taylorCoeffZero f (k + 1)`. -/
theorem taylorCoeffZero_tremblaySubordFun_succ {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hρ0 : 0 < ρ) (γ : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (tremblaySubordFun μ ρ γ f) (k + 1) =
      γ⁻¹ * (((k + 2 : ℕ) : ℂ) * ((ρ : ℂ) / (μ : ℂ)) *
        (tremblayCoeff μ ρ (k + 2) : ℂ)) * Complex.taylorCoeffZero f (k + 2) := by
  have hfun : tremblaySubordFun μ ρ γ f = fun z : ℂ ↦
      (1 - γ⁻¹) + (γ⁻¹ * ((ρ : ℂ) / (μ : ℂ))) * deriv (tremblayOp μ ρ f) z := by
    ext z; rw [tremblaySubordFun_apply]; ring
  rw [hfun, Complex.taylorCoeffZero_def,
    iteratedDeriv_const_add (Nat.succ_pos k) (1 - γ⁻¹),
    iteratedDeriv_const_mul_field, mul_div_assoc]
  change (γ⁻¹ * ((ρ : ℂ) / (μ : ℂ))) *
      Complex.taylorCoeffZero (deriv (tremblayOp μ ρ f)) (k + 1) = _
  rw [taylorCoeffZero_deriv, taylorCoeffZero_tremblayOp hμ0 hμ1 hρ0 hf (k + 2)]
  push_cast
  ring

/-- Definition 3 (`main.tex:307-332`): the class
$\mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}(\widetilde{\mathfrak{p}})$ of bi-univalent functions
$f \in \Sigma$ (`Complex.IsBiUnivalent f`) with $\gamma \in \mathbb{C}\setminus\{0\}$,
$0 < \mu \le 1$, $0 < \rho \le 1$, and subordinations for $f$ and $g = f^{-1}$
(`Complex.biUnivalentInv f`). -/
def InTremblayFibClass (μ ρ : ℝ) (γ : ℂ) (f : ℂ → ℂ) : Prop :=
  0 < μ ∧ μ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ γ ≠ 0 ∧ Complex.IsBiUnivalent f ∧
    Complex.IsSubordinate (tremblaySubordFun μ ρ γ f) fibGen ∧
    Complex.IsSubordinate (tremblaySubordFun μ ρ γ (Complex.biUnivalentInv f)) fibGen

/-- Unfolded characterization of `InTremblayFibClass`. -/
theorem inTremblayFibClass_def (μ ρ : ℝ) (γ : ℂ) (f : ℂ → ℂ) :
    InTremblayFibClass μ ρ γ f ↔
      0 < μ ∧ μ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ γ ≠ 0 ∧ Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (tremblaySubordFun μ ρ γ f) fibGen ∧
        Complex.IsSubordinate (tremblaySubordFun μ ρ γ (Complex.biUnivalentInv f)) fibGen :=
  Iff.rfl

/-- Definitional `simp` characterization of `InTremblayFibClass`. -/
@[simp, grind =]
theorem inTremblayFibClass_iff {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ} :
    InTremblayFibClass μ ρ γ f ↔
      0 < μ ∧ μ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ γ ≠ 0 ∧ Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (tremblaySubordFun μ ρ γ f) fibGen ∧
        Complex.IsSubordinate (tremblaySubordFun μ ρ γ (Complex.biUnivalentInv f)) fibGen :=
  Iff.rfl

theorem InTremblayFibClass.mu_pos {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) : 0 < μ := hf.1

theorem InTremblayFibClass.mu_le_one {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) : μ ≤ 1 := hf.2.1

theorem InTremblayFibClass.rho_pos {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) : 0 < ρ := hf.2.2.1

theorem InTremblayFibClass.rho_le_one {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) : ρ ≤ 1 := hf.2.2.2.1

theorem InTremblayFibClass.gamma_ne_zero {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) : γ ≠ 0 := hf.2.2.2.2.1

theorem InTremblayFibClass.isBiUnivalent {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) : Complex.IsBiUnivalent f := hf.2.2.2.2.2.1

theorem InTremblayFibClass.subord_left {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) :
    Complex.IsSubordinate (tremblaySubordFun μ ρ γ f) fibGen := hf.2.2.2.2.2.2.1

theorem InTremblayFibClass.subord_right {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) :
    Complex.IsSubordinate (tremblaySubordFun μ ρ γ (Complex.biUnivalentInv f)) fibGen :=
  hf.2.2.2.2.2.2.2

/-- Definition 5 (`main.tex:394-414`): the class
$\mathfrak{R}_{\Sigma,\gamma}(\widetilde{\mathfrak{p}})$
($\mu = \rho = 1$, $\gamma \in \mathbb{C} \setminus \{0\}$). -/
def InComplexOrderFibClass (γ : ℂ) (f : ℂ → ℂ) : Prop :=
  γ ≠ 0 ∧ Complex.IsBiUnivalent f ∧
    Complex.IsSubordinate (fun z ↦ 1 + γ⁻¹ * (deriv f z - 1)) fibGen ∧
    Complex.IsSubordinate
      (fun w ↦ 1 + γ⁻¹ * (deriv (Complex.biUnivalentInv f) w - 1)) fibGen

/-- Unfolded characterization of `InComplexOrderFibClass`. -/
theorem inComplexOrderFibClass_def (γ : ℂ) (f : ℂ → ℂ) :
    InComplexOrderFibClass γ f ↔
      γ ≠ 0 ∧ Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (fun z ↦ 1 + γ⁻¹ * (deriv f z - 1)) fibGen ∧
        Complex.IsSubordinate
          (fun w ↦ 1 + γ⁻¹ * (deriv (Complex.biUnivalentInv f) w - 1)) fibGen :=
  Iff.rfl

/-- Definitional `simp` characterization of `InComplexOrderFibClass`. -/
@[simp, grind =]
theorem inComplexOrderFibClass_iff {γ : ℂ} {f : ℂ → ℂ} :
    InComplexOrderFibClass γ f ↔
      γ ≠ 0 ∧ Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (fun z ↦ 1 + γ⁻¹ * (deriv f z - 1)) fibGen ∧
        Complex.IsSubordinate
          (fun w ↦ 1 + γ⁻¹ * (deriv (Complex.biUnivalentInv f) w - 1)) fibGen :=
  Iff.rfl

private lemma eqOn_tremblaySubordFun_one_one {γ : ℂ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0) :
    Set.EqOn (tremblaySubordFun 1 1 γ h) (fun z ↦ 1 + γ⁻¹ * (deriv h z - 1)) (Metric.ball 0 1) := by
  intro z hz
  have hev : tremblayOp 1 1 h =ᶠ[𝓝 z] h :=
    (tremblayOp_one_one_eqOn hh hh0).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  simp only [tremblaySubordFun_apply, Complex.ofReal_one, div_one, one_mul, hev.deriv_eq]

/-- Exact equivalence between Definition 5 (`InComplexOrderFibClass`) and the `μ = ρ = 1` case of
Definition 3 (`InTremblayFibClass 1 1 γ f`). -/
theorem inComplexOrderFibClass_iff_inTremblayFibClass {γ : ℂ} {f : ℂ → ℂ} :
    InComplexOrderFibClass γ f ↔ InTremblayFibClass 1 1 γ f := by
  constructor
  · intro ⟨hγ, hf_bi, hL, hR⟩
    refine ⟨zero_lt_one, le_rfl, zero_lt_one, le_rfl, hγ, hf_bi, ?_, ?_⟩
    · exact hL.congr_left
        (eqOn_tremblaySubordFun_one_one hf_bi.isNormalizedAnalytic.differentiableOn
          hf_bi.isNormalizedAnalytic.map_zero).symm
    · exact hR.congr_left
        (eqOn_tremblaySubordFun_one_one
          hf_bi.isSchlicht_biUnivalentInv.isNormalizedAnalytic.differentiableOn
          hf_bi.isSchlicht_biUnivalentInv.isNormalizedAnalytic.map_zero).symm
  · intro hf
    refine ⟨hf.gamma_ne_zero, hf.isBiUnivalent, ?_, ?_⟩
    · exact hf.subord_left.congr_left
        (eqOn_tremblaySubordFun_one_one hf.isBiUnivalent.isNormalizedAnalytic.differentiableOn
          hf.isBiUnivalent.isNormalizedAnalytic.map_zero)
    · exact hf.subord_right.congr_left
        (eqOn_tremblaySubordFun_one_one
          hf.isBiUnivalent.isSchlicht_biUnivalentInv.isNormalizedAnalytic.differentiableOn
          hf.isBiUnivalent.isSchlicht_biUnivalentInv.isNormalizedAnalytic.map_zero)

/-- Definition 6 (`main.tex:416-428`): the class $\mathfrak{R}_{\Sigma}(\widetilde{\mathfrak{p}})$
($\gamma = \mu = \rho = 1$). -/
def InBiUnivalentFibClass (f : ℂ → ℂ) : Prop :=
  Complex.IsBiUnivalent f ∧
    Complex.IsSubordinate (deriv f) fibGen ∧
    Complex.IsSubordinate (deriv (Complex.biUnivalentInv f)) fibGen

/-- Unfolded characterization of `InBiUnivalentFibClass`. -/
theorem inBiUnivalentFibClass_def (f : ℂ → ℂ) :
    InBiUnivalentFibClass f ↔
      Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (deriv f) fibGen ∧
        Complex.IsSubordinate (deriv (Complex.biUnivalentInv f)) fibGen :=
  Iff.rfl

/-- Definitional `simp` characterization of `InBiUnivalentFibClass`. -/
@[simp, grind =]
theorem inBiUnivalentFibClass_iff {f : ℂ → ℂ} :
    InBiUnivalentFibClass f ↔
      Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (deriv f) fibGen ∧
        Complex.IsSubordinate (deriv (Complex.biUnivalentInv f)) fibGen :=
  Iff.rfl

/-- Exact equivalence between Definition 6 (`InBiUnivalentFibClass`) and `γ = 1` in Definition 5
(`InComplexOrderFibClass 1 f`). -/
theorem inBiUnivalentFibClass_iff_inComplexOrderFibClass {f : ℂ → ℂ} :
    InBiUnivalentFibClass f ↔ InComplexOrderFibClass 1 f := by
  have heq : ∀ h : ℂ → ℂ, (fun z ↦ 1 + (1 : ℂ)⁻¹ * (deriv h z - 1)) = deriv h := fun h ↦ by
    ext z; ring
  rw [inBiUnivalentFibClass_iff, inComplexOrderFibClass_iff, heq f,
    heq (Complex.biUnivalentInv f)]
  exact ⟨fun ⟨hf, h1, h2⟩ ↦ ⟨one_ne_zero, hf, h1, h2⟩, fun ⟨_, hf, h1, h2⟩ ↦ ⟨hf, h1, h2⟩⟩

/-- Exact equivalence between Definition 6 (`InBiUnivalentFibClass`) and `γ = μ = ρ = 1` in
Definition 3 (`InTremblayFibClass 1 1 1 f`). -/
theorem inBiUnivalentFibClass_iff_inTremblayFibClass {f : ℂ → ℂ} :
    InBiUnivalentFibClass f ↔ InTremblayFibClass 1 1 1 f :=
  inBiUnivalentFibClass_iff_inComplexOrderFibClass.trans
    inComplexOrderFibClass_iff_inTremblayFibClass

/-! ### 3. Positive Non-Vacuity and Negative Witnesses -/

/-- Non-vacuity witness: `id ∈ InTremblayFibClass μ ρ γ` for all `0 < μ ≤ 1`, `0 < ρ ≤ 1`, `γ ≠ 0`.
-/
theorem id_inTremblayFibClass {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {γ : ℂ} (hγ : γ ≠ 0) :
    InTremblayFibClass μ ρ γ id := by
  refine ⟨hμ0, hμ1, hρ0, hρ1, hγ, Complex.isBiUnivalent_id, ?_, ?_⟩
  · refine Complex.isSubordinate_iff.mpr ⟨fun _ ↦ 0, Complex.isSchwarzMap_zero, fun z hz ↦ ?_⟩
    rw [Function.comp_apply, fibGen_zero]
    have hconst : tremblayOp μ ρ id = fun w : ℂ ↦ ((μ / ρ : ℝ) : ℂ) * w := by
      ext w
      rw [tremblayOp_apply, tsum_eq_single 1]
      · simp [tremblayCoeff_one hμ0 hρ0]
      · intro n hn
        rcases n with _ | _ | k
        · simp
        · exact absurd rfl hn
        · simp [Complex.taylorCoeffZero_def, iteratedDeriv_succ', funext deriv_id]
    have hder : deriv (tremblayOp μ ρ id) z = ((μ / ρ : ℝ) : ℂ) := by
      rw [hconst]; simp
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    rw [tremblaySubordFun_apply, hder]
    push_cast
    field_simp [hμC, hρC]
    ring
  · have hid_inv : Set.EqOn (Complex.biUnivalentInv id) id (Metric.ball 0 1) :=
      (Complex.isBiUnivalent_id.eqOn_biUnivalentInv differentiableOn_id
        (Complex.isLocalInverseAtZero_iff.mpr ⟨differentiableAt_id, rfl, .rfl⟩)).symm
    have h_op_eq : tremblayOp μ ρ (Complex.biUnivalentInv id) = tremblayOp μ ρ id := by
      ext w
      simp only [tremblayOp_apply]
      congr 1 with n
      have htc : Complex.taylorCoeffZero (Complex.biUnivalentInv id) n =
          Complex.taylorCoeffZero id n := Complex.taylorCoeffZero_congr_ball hid_inv n
      rw [htc]
    refine Complex.isSubordinate_iff.mpr ⟨fun _ ↦ 0, Complex.isSchwarzMap_zero, fun z hz ↦ ?_⟩
    rw [Function.comp_apply, fibGen_zero, tremblaySubordFun_apply, h_op_eq]
    have hconst : tremblayOp μ ρ id = fun w : ℂ ↦ ((μ / ρ : ℝ) : ℂ) * w := by
      ext w
      rw [tremblayOp_apply, tsum_eq_single 1]
      · simp [tremblayCoeff_one hμ0 hρ0]
      · intro n hn
        rcases n with _ | _ | k
        · simp
        · exact absurd rfl hn
        · simp [Complex.taylorCoeffZero_def, iteratedDeriv_succ', funext deriv_id]
    rw [hconst]
    have hder : deriv (fun w : ℂ ↦ ((μ / ρ : ℝ) : ℂ) * w) z = ((μ / ρ : ℝ) : ℂ) := by simp
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    rw [hder]
    push_cast
    field_simp [hμC, hρC]
    ring

/-- Non-vacuity witness for `InComplexOrderFibClass` and `InBiUnivalentFibClass`. -/
theorem id_inComplexOrderFibClass {γ : ℂ} (hγ : γ ≠ 0) : InComplexOrderFibClass γ id :=
  inComplexOrderFibClass_iff_inTremblayFibClass.mpr
    (id_inTremblayFibClass zero_lt_one le_rfl zero_lt_one le_rfl hγ)

theorem id_inBiUnivalentFibClass : InBiUnivalentFibClass id :=
  inBiUnivalentFibClass_iff_inTremblayFibClass.mpr
    (id_inTremblayFibClass zero_lt_one le_rfl zero_lt_one le_rfl one_ne_zero)

private lemma exists_ball_sub_fibGen_image :
    ∃ δ > 0, ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) → F 0 = 1 →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z - 1‖ < δ) → Complex.IsSubordinate F fibGen := by
  let r₀ : ℝ := (3 - Real.sqrt 5) / 2
  have hr₀_pos : 0 < r₀ := by
    have hsq5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    change 0 < (3 - Real.sqrt 5) / 2; linarith
  have hr₀_lt_one : r₀ < 1 := by
    have hsq5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    change (3 - Real.sqrt 5) / 2 < 1; linarith
  let H : ℂ → ℂ := fun u ↦ fibGen ((r₀ : ℂ) * u)
  have hH_maps : Set.MapsTo (fun u : ℂ ↦ (r₀ : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 r₀) := by
    intro u hu
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    nlinarith [mem_ball_zero_iff.mp hu]
  have hH_maps1 : Set.MapsTo (fun u : ℂ ↦ (r₀ : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 1) :=
    hH_maps.mono_right (Metric.ball_subset_ball hr₀_lt_one.le)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    differentiableOn_fibGen.comp ((differentiableOn_const _).mul differentiableOn_id) hH_maps1
  have hH_inj : Set.InjOn H (Metric.ball 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hru := injOn_fibGen_ball_goldenConj_sq (hH_maps hu₁) (hH_maps hu₂) heq
    have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    exact mul_left_cancel₀ hr₀C hru
  have hH0 : H 0 = 1 := by simp [H]
  have hH_an : AnalyticAt ℂ H 0 := hH_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd_fib : deriv fibGen 0 = (Real.goldenConj : ℂ) := by
    have h := taylorCoeffZero_fibGen 1
    rwa [Complex.taylorCoeffZero_one, fibGenCoeff_one] at h
  have hd_H : deriv H 0 = (r₀ : ℂ) * (Real.goldenConj : ℂ) := by
    have hfib_at : DifferentiableAt ℂ fibGen ((r₀ : ℂ) * 0) := by
      simpa using
        differentiableOn_fibGen.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hcomp := (hfib_at.hasDerivAt.comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_mul (r₀ : ℂ))).deriv
    simp only [mul_zero, hd_fib, mul_one] at hcomp
    change deriv H 0 = _ at hcomp
    rw [hcomp, mul_comm]
  have hd_ne : deriv H 0 ≠ 0 := by
    rw [hd_H]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
      (Complex.ofReal_ne_zero.mpr Real.goldenConj_ne_zero)
  let g₀ := hH_an.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd_ne
  have hg₀_an : AnalyticAt ℂ g₀ 1 := by
    have h := hH_an.analyticAt_localInverse hd_ne
    rwa [hH0] at h
  have hg₀_0 : g₀ 1 = 0 := by
    simpa [g₀, HasStrictDerivAt.localInverse, hH0] using
      HasStrictFDerivAt.localInverse_apply_image
        (hH_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd_ne)
  have h_right_inv : (fun y : ℂ ↦ H (g₀ y)) =ᶠ[𝓝 (1 : ℂ)] id := by
    have h := hH_an.hasStrictDerivAt.eventually_right_inverse hd_ne
    rwa [hH0] at h
  have hg₀_ball : ∀ᶠ y in 𝓝 (1 : ℂ), g₀ y ∈ Metric.ball (0 : ℂ) 1 :=
    hg₀_an.continuousAt.eventually
      (isOpen_ball.mem_nhds (by rw [hg₀_0]; exact mem_ball_self one_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (h_right_inv.and hg₀_ball)
  refine ⟨δ, hδ_pos, fun F hF hF0 hF_bound ↦ ?_⟩
  have hFH : Complex.IsSubordinate F H := by
    refine Complex.isSubordinate_of_injOn hF hH_diff hH_inj (hF0.trans hH0.symm) ?_
    rintro y ⟨z, hz, rfl⟩
    have hy_mem : F z ∈ Metric.ball (1 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hF_bound z hz
    obtain ⟨hinv_y, hg_mem⟩ := hδ (F z) hy_mem
    exact ⟨g₀ (F z), hg_mem, hinv_y⟩
  have hH_sub : Complex.IsSubordinate H fibGen := by
    refine Complex.isSubordinate_iff.mpr
      ⟨fun u ↦ (r₀ : ℂ) * u, Complex.isSchwarzMap_iff.mpr
        ⟨(differentiableOn_const _).mul differentiableOn_id, hH_maps1, by simp⟩,
        fun _ _ ↦ rfl⟩
  exact hFH.trans hH_sub

private lemma biUnivalentGeom_taylorCoeff {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (n : ℕ) :
    Complex.taylorCoeffZero (PaperLib.Complex.biUnivalentGeom c) n =
      if n = 0 then 0 else c ^ (n - 1) := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun m ↦ if m = 0 then 0 else c ^ (m - 1)) (fun z hz ↦ ?_) n
  have hcz : ‖c * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hgeo := (hasSum_geometric_of_norm_lt_one hcz).mul_left z
  have hsum : HasSum (fun k : ℕ ↦ c ^ k * z ^ (k + 1))
      (PaperLib.Complex.biUnivalentGeom c z) := by
    rw [PaperLib.Complex.biUnivalentGeom_apply, div_eq_mul_inv]
    refine hgeo.congr_fun fun k ↦ ?_
    rw [mul_pow, pow_succ]; ring
  have hshift : HasSum (fun m : ℕ ↦ (if m = 0 then 0 else c ^ (m - 1)) * z ^ m)
      (PaperLib.Complex.biUnivalentGeom c z) := by
    rw [← hasSum_nat_add_iff' 1]
    · simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
      refine hsum.congr_fun fun k ↦ ?_
      simp
  exact hshift

/-- Non-trivial non-`id` witness in `InTremblayFibClass`: for every `0 < μ ≤ 1`, `0 < ρ ≤ 1`,
and `γ ≠ 0`, there exists `c ≠ 0` (`‖c‖ ≤ 1`) with
`Complex.biUnivalentGeom c ∈ InTremblayFibClass μ ρ γ`. -/
theorem exists_ne_zero_biUnivalentGeom_inTremblayFibClass {μ ρ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {γ : ℂ} (hγ : γ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧
      InTremblayFibClass μ ρ γ (PaperLib.Complex.biUnivalentGeom c) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_sub_fibGen_image
  have hsum_S : Summable (fun k : ℕ ↦ ((k + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 2
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have h2 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    exact (((h0.add (h1.mul_left 4)).add (h2.mul_left 4))).congr fun k ↦ by ring
  let S : ℝ := ∑' k : ℕ, ((k + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let ε : ℝ := min (1 / 2) (δ * ‖γ‖ / (2 * (S + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_one : ε ≤ 1 := hε_half.trans (by norm_num)
  let c : ℂ := (ε : ℂ)
  have hc_norm : ‖c‖ = ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  have hc_half : ‖c‖ ≤ 1 / 2 := by rw [hc_norm]; exact hε_half
  have hc_one : ‖c‖ ≤ 1 := hc_half.trans (by norm_num)
  have hbound_geom : ∀ c' : ℂ, ‖c'‖ ≤ 1 / 2 → ‖c'‖ = ε →
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖tremblaySubordFun μ ρ γ (PaperLib.Complex.biUnivalentGeom c') z - 1‖ < δ := by
    intro c' hc'_half hc'_eq z hz
    let f := PaperLib.Complex.biUnivalentGeom c'
    have hf_sch := PaperLib.Complex.isSchlicht_biUnivalentGeom (hc'_half.trans (by norm_num))
    have hf_diff := hf_sch.differentiableOn
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let R : ℝ := (‖z‖ + 1) / 2
    have hR_pos : 0 < R := by positivity
    have hzR : z ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; change ‖z‖ < (‖z‖ + 1) / 2; linarith
    have hR1 : R < 1 := by change (‖z‖ + 1) / 2 < 1; linarith
    have hR_norm : ‖R‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hR_pos.le]; exact hR1
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * ((μ / ρ) * R ^ (n - 1))
    have hu_sum : Summable u := by
      have hm := (summable_pow_mul_geometric_of_norm_lt_one 2 hR_norm).mul_left ((μ / ρ) / R)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hm
      rcases n with _ | k
      · simp [u]
      · dsimp only [u]
        rw [Nat.add_one_sub_one]
        have hRk : R ^ k = R ^ (k + 1) / R := by rw [pow_succ]; field_simp [hR_pos.ne']
        exact le_of_eq (by rw [hRk]; ring)
    have h0_sum : Summable
        (fun n : ℕ ↦ (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * (0 : ℂ) ^ n) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      simp [zero_pow hn]
    have h_y_bound : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
        ‖(n : ℂ) * ((tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n) * y ^ (n - 1)‖ ≤
          u n := by
      intro n y hy
      have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
      have htc_nn : 0 ≤ tremblayCoeff μ ρ n := by
        rcases n with _ | k
        · simp
        · exact (tremblayCoeff_pos hμ0 hρ0 (n := k + 1) (by omega)).le
      have htc_le := tremblayCoeff_le_mul hμ0 hμ1 hρ0 n
      have hfa : ‖Complex.taylorCoeffZero f n‖ ≤ 1 := by
        rw [biUnivalentGeom_taylorCoeff hc'_half]
        rcases n with _ | k
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_one_sub_one, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hc'_half.trans (by norm_num))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg htc_nn, norm_pow]
      dsimp only [u]
      calc
        (n : ℝ) * (tremblayCoeff μ ρ n * ‖Complex.taylorCoeffZero f n‖) * ‖y‖ ^ (n - 1)
            ≤ (n : ℝ) * (((μ / ρ) * n) * 1) * R ^ (n - 1) := by gcongr
        _ = (n : ℝ) ^ 2 * ((μ / ρ) * R ^ (n - 1)) := by ring
    have hd_raw : HasDerivAt (tremblayOp μ ρ f)
        (∑' n : ℕ, (n : ℂ) * ((tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n) *
          z ^ (n - 1)) z := by
      rw [tremblayOp_def]
      exact hasDerivAt_tsum_of_isPreconnected
        (g := fun n w ↦ (tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n * w ^ n)
        (g' := fun n w ↦
          (n : ℂ) * ((tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n) * w ^ (n - 1))
        hu_sum isOpen_ball (convex_ball 0 R).isPreconnected
        (fun n y _ ↦ ((hasDerivAt_pow n y).const_mul _).congr_deriv (by ring))
        h_y_bound (mem_ball_self hR_pos) h0_sum hzR
    have hsum_raw : Summable (fun n : ℕ ↦ (n : ℂ) *
        ((tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n) * z ^ (n - 1)) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ h_y_bound n z hzR) hu_sum).of_norm
    have hsum_deriv : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) *
        (tremblayCoeff μ ρ (n + 1) : ℂ) * Complex.taylorCoeffZero f (n + 1) * z ^ n) :=
      ((summable_nat_add_iff 1).mpr hsum_raw).congr fun n ↦ by simp [mul_assoc]
    have hder_eq : deriv (tremblayOp μ ρ f) z = (μ : ℂ) / (ρ : ℂ) +
        ∑' k : ℕ, ((k + 2 : ℕ) : ℂ) * (tremblayCoeff μ ρ (k + 2) : ℂ) *
          Complex.taylorCoeffZero f (k + 2) * z ^ (k + 1) := by
      have h_shift : (∑' n : ℕ, (n : ℂ) *
            ((tremblayCoeff μ ρ n : ℂ) * Complex.taylorCoeffZero f n) * z ^ (n - 1)) =
          ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (tremblayCoeff μ ρ (n + 1) : ℂ) *
            Complex.taylorCoeffZero f (n + 1) * z ^ n := by
        rw [hsum_raw.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_one_sub_one, mul_assoc]
      rw [hd_raw.deriv, h_shift, hsum_deriv.tsum_eq_zero_add]
      congr 1
      rw [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one,
        tremblayCoeff_one hμ0 hρ0, biUnivalentGeom_taylorCoeff hc'_half 1]
      simp
    let tail : ℕ → ℂ := fun k ↦ (ρ : ℂ) / (μ : ℂ) * (((k + 2 : ℕ) : ℂ) *
      (tremblayCoeff μ ρ (k + 2) : ℂ) * Complex.taylorCoeffZero f (k + 2) * z ^ (k + 1))
    have hsub_eq : (ρ : ℂ) / (μ : ℂ) * deriv (tremblayOp μ ρ f) z - 1 = ∑' k : ℕ, tail k := by
      have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
      have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
      rw [hder_eq, mul_add, tsum_mul_left]
      have h1 : (ρ : ℂ) / (μ : ℂ) * ((μ : ℂ) / (ρ : ℂ)) = 1 := by field_simp [hμC, hρC]
      rw [h1, add_sub_cancel_left]
    have htail_le : ∀ k : ℕ, ‖tail k‖ ≤ (((k + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) * ε := by
      intro k
      have htc_nn : 0 ≤ tremblayCoeff μ ρ (k + 2) :=
        (tremblayCoeff_pos hμ0 hρ0 (n := k + 2) (by omega)).le
      have htc_le := tremblayCoeff_le_mul hμ0 hμ1 hρ0 (k + 2)
      have htc_prod : (ρ / μ) * ((k + 2 : ℝ) * tremblayCoeff μ ρ (k + 2)) ≤ (k + 2 : ℝ) ^ 2 := by
        calc
          (ρ / μ) * ((k + 2 : ℝ) * tremblayCoeff μ ρ (k + 2))
              ≤ (ρ / μ) * ((k + 2 : ℝ) * ((μ / ρ) * ((k + 2 : ℕ) : ℝ))) := by gcongr
          _ = (k + 2 : ℝ) ^ 2 := by
              push_cast; field_simp [hμ0.ne', hρ0.ne']
      have hfa_norm : ‖Complex.taylorCoeffZero f (k + 2)‖ ≤ (1 / 2 : ℝ) ^ k * ε := by
        rw [biUnivalentGeom_taylorCoeff hc'_half (k + 2)]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          Nat.add_one_sub_one]
        rw [pow_succ, norm_mul, norm_pow, hc'_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε_pos.le hε_half k) hε_pos.le
      have hz_pow : ‖z ^ (k + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz1.le
      dsimp only [tail]
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hμ0.le, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg htc_nn]
      push_cast
      calc
        (ρ / μ) * ((k + 2 : ℝ) * tremblayCoeff μ ρ (k + 2) *
            ‖Complex.taylorCoeffZero f (k + 2)‖ * ‖z ^ (k + 1)‖)
            = ((ρ / μ) * ((k + 2 : ℝ) * tremblayCoeff μ ρ (k + 2))) *
                ‖Complex.taylorCoeffZero f (k + 2)‖ * ‖z ^ (k + 1)‖ := by ring
        _ ≤ (k + 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ k * ε) * 1 := by gcongr
        _ = (((k + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) * ε := by ring
    have hsum_norm_tail : Summable (fun k : ℕ ↦ ‖tail k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le (hsum_S.mul_right ε)
    have hnorm_tail : ‖∑' k : ℕ, tail k‖ ≤ S * ε := by
      calc
        ‖∑' k : ℕ, tail k‖ ≤ ∑' k : ℕ, ‖tail k‖ := norm_tsum_le_tsum_norm hsum_norm_tail
        _ ≤ ∑' k : ℕ, (((k + 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) * ε :=
            Summable.tsum_le_tsum htail_le hsum_norm_tail (hsum_S.mul_right ε)
        _ = S * ε := tsum_mul_right
    have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
    have hS_lt : S < S + 1 := by linarith
    have hε_le : ε ≤ δ * ‖γ‖ / (2 * (S + 1)) := min_le_right _ _
    rw [tremblaySubordFun_apply, add_sub_cancel_left, hsub_eq, norm_mul, norm_inv]
    calc
      ‖γ‖⁻¹ * ‖∑' k : ℕ, tail k‖ ≤ ‖γ‖⁻¹ * (S * ε) := by gcongr
      _ ≤ ‖γ‖⁻¹ * (S * (δ * ‖γ‖ / (2 * (S + 1)))) := by gcongr
      _ = (δ / 2) * (S / (S + 1)) := by field_simp [hγ_pos.ne', (by linarith : 0 < S + 1).ne']
      _ < (δ / 2) * 1 := by
          gcongr
          exact (div_lt_one (by linarith)).mpr hS_lt
      _ < δ := by linarith
  have hf_bi := PaperLib.Complex.isBiUnivalent_biUnivalentGeom hc_one
  refine ⟨c, hc_ne, hc_one, hμ0, hμ1, hρ0, hρ1, hγ, hf_bi, ?_, ?_⟩
  · refine hδ _ (differentiableOn_tremblaySubordFun hμ0 hμ1 hρ0 γ
      hf_bi.isNormalizedAnalytic.differentiableOn)
      (tremblaySubordFun_zero hμ0 hμ1 hρ0 γ hf_bi.isNormalizedAnalytic)
      (hbound_geom c hc_half hc_norm)
  · have heq_inv : Set.EqOn (PaperLib.Complex.biUnivalentGeom (-c))
        (Complex.biUnivalentInv (PaperLib.Complex.biUnivalentGeom c)) (Metric.ball 0 1) :=
      (PaperLib.Complex.isBiUnivalentInverse_biUnivalentGeom hc_one).eqOn_biUnivalentInv
    have heq_subord : Set.EqOn
        (tremblaySubordFun μ ρ γ
          (Complex.biUnivalentInv (PaperLib.Complex.biUnivalentGeom c)))
        (tremblaySubordFun μ ρ γ (PaperLib.Complex.biUnivalentGeom (-c)))
        (Metric.ball 0 1) := by
      have hop_eq : tremblayOp μ ρ
          (Complex.biUnivalentInv (PaperLib.Complex.biUnivalentGeom c)) =
          tremblayOp μ ρ (PaperLib.Complex.biUnivalentGeom (-c)) := by
        ext w
        simp only [tremblayOp_apply]
        congr 1 with n
        rw [Complex.taylorCoeffZero_congr_ball heq_inv.symm n]
      intro w _
      rw [tremblaySubordFun_apply, tremblaySubordFun_apply, hop_eq]
    have hsub_neg : Complex.IsSubordinate
        (tremblaySubordFun μ ρ γ (PaperLib.Complex.biUnivalentGeom (-c)))
        fibGen := by
      have hf_neg_sch :=
        PaperLib.Complex.isSchlicht_biUnivalentGeom (c := -c) (by simpa using hc_one)
      exact hδ _ (differentiableOn_tremblaySubordFun hμ0 hμ1 hρ0 γ
        hf_neg_sch.isNormalizedAnalytic.differentiableOn)
        (tremblaySubordFun_zero hμ0 hμ1 hρ0 γ hf_neg_sch.isNormalizedAnalytic)
        (hbound_geom (-c) (by simpa using hc_half) (by simpa using hc_norm))
    exact hsub_neg.congr_left heq_subord.symm

/-- Negative witness: constant functions never lie in `InTremblayFibClass`
(`InBiUnivalentFibClass`). -/
theorem not_inTremblayFibClass_const (μ ρ : ℝ) (γ c : ℂ) :
    ¬ InTremblayFibClass μ ρ γ (fun _ ↦ c) :=
  fun hf ↦ PaperLib.Complex.not_isBiUnivalent_const c hf.isBiUnivalent

/-- Negative witness: the Koebe function is univalent (`Complex.IsSchlicht`) yet fails to lie in
`InTremblayFibClass` or `InBiUnivalentFibClass` (`not_isBiUnivalent_koebeFun`). -/
theorem not_inTremblayFibClass_koebeFun (μ ρ : ℝ) (γ : ℂ) :
    ¬ InTremblayFibClass μ ρ γ Complex.koebeFun :=
  fun hf ↦ Complex.not_isBiUnivalent_koebeFun hf.isBiUnivalent

theorem not_inBiUnivalentFibClass_koebeFun :
    ¬ InBiUnivalentFibClass Complex.koebeFun :=
  fun hf ↦ Complex.not_isBiUnivalent_koebeFun hf.1

end Papers.arxiv_1901_07367
