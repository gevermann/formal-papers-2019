module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.Consistency
public import Papers.arxiv_1911_12795.SemidiscreteStability
public import Papers.arxiv_1911_12795.WheelerTimeDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Numerical Benchmarks and Joint Non-Vacuity Witness for the 1D Rosenau DGFEM

This module formalizes the exact analytical PDE benchmark and decay-experiment data of Section 5
(`arXiv:1911.12795v1`, lines 922–1053), together with a concrete, non-degenerate joint non-vacuity
witness on `(0, 1)` (`N = 2`, `h = 1 / 2`, `k = 3`, `β = 3` and `β = 5`) exercising all main
hypotheses and conclusions of the DG consistency, Wheeler projection, and semidiscrete stability
theorems simultaneously:

1. **Section 5 exact benchmark (Eq. (5.1))**: `benchmarkFlux`, `benchmarkFluxDeriv`,
   `sechBenchmark (x t) := (Real.cosh (x - t))⁻¹`, exact verification
   `u_t + (1 / 2) u_{xxxxt} = f(u)_x` on `ℝ × ℝ` (`sechBenchmark_satisfies_rosenau_pde`), and
   non-vanishing endpoint values at `x = ±10` (`sechBenchmark_nonzero_boundary_on_neg10_10`).
2. **Section 5.1 decay flux and initial data**: `decayCoeff`, `decayExp`, `decayFlux`,
   `decayFlux_formula`, `decayExp_gt_six`, `decayInitData`, and `decayInitData_pos_endpoints`.
3. **Concrete joint non-vacuity witness**: uniform subdivision `witnessSubdiv := ![0, 1 / 2, 1]`
   of `(0, 1)`, global clamped profile `clampedWitness(x) = x^2 (1 - x)^2` in `IntervalHs 0 1 4`,
   piecewise cubic Hermite bump `witnessHermiteBump` in `BrokenHsPolySpace witnessSubdiv_strict 4 3`
   witnessing `wheelerProj ... clampedWitness ≠ 0`, nonzero `IsRosenauWeakSolAt` /
   `IsRosenauWeakSol`, nonzero `IsSemidiscreteSol`, and simultaneous instantiation of
   `semidiscrete_apriori_bound`, `exists_wheeler_energy_error_le`, and
   `exists_wheeler_L2_error_le` for any `β ≥ 3` (`β = 3` and `β = 5`).

## Main declarations

* `benchmarkFlux`, `benchmarkFluxDeriv`, `sechBenchmark`, `sechBenchmark_satisfies_rosenau_pde`,
  `sechBenchmark_nonzero_boundary_on_neg10_10`
* `decayCoeff`, `decayExp`, `decayFlux`, `decayFlux_formula`, `decayInitData`,
  `decayInitData_pos_endpoints`
* `witnessSubdiv`, `witnessSubdiv_strict`, `witnessSubdiv_quasiUniform`, `clampedWitness`,
  `clampedWitness_isClamped`, `witnessHermiteBump`, `wheelerProj_clampedWitness_ne_zero`,
  `joint_nonvacuity_witness_of_three_le`, `joint_nonvacuity_witness_beta_three`,
  `joint_nonvacuity_witness_beta_five`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Eq. (5.1) (lines 929–940): `benchmarkFlux`, `sechBenchmark`,
    `sechBenchmark_satisfies_rosenau_pde`, `sechBenchmark_nonzero_boundary_on_neg10_10`.
  - Section 5.1, Eq. (5.2)–Eq. (5.3) (lines 1017–1039): `decayCoeff`,
    `decayExp`, `decayFlux`, `decayFlux_formula`, `decayInitData`, `decayInitData_pos_endpoints`.

## Formalization notes

* Section 5 (Eq. (5.1), lines 929–940): the text refers to Eq. (1.3) while using the exact
  traveling wave `u(x, t) = sech(x - t)` on `Ω = (-10, 10)`, whose boundary traces and derivatives
  at `x = ±10` are strictly nonzero (`sechBenchmark_nonzero_boundary_on_neg10_10`), matching the
  nonhomogeneous Dirichlet/Neumann data noted in line 940. Likewise `benchmarkFlux` contains the
  linear term `-(3 / 2) u` (`p = 0`), whereas Section 1 writes `p_i > 0`.
* Section 5.1 (Eq. (5.3), line 1034): `ϕ₀(x) = 0.001 e^{-x²}` has positive endpoint values on
  `(0, 1)` (`decayInitData_pos_endpoints`), satisfying Eq. (1.3) only approximately (`~10⁻³`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set
open scoped ContDiff ENNReal NNReal Polynomial Topology

/-! ### 1. Section 5 Exact Benchmark Flux and `sech(x - t)` Solution (Eq. (5.1)) -/

private lemma contDiff_eval_poly_local (n : ℕ) (P : ℝ[X]) : ContDiff ℝ n (fun t ↦ P.eval t) := by
  induction n generalizing P with
  | zero => exact contDiff_zero.mpr P.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨P.differentiable, by simp, ?_⟩
    rw [show deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t from
      funext fun t ↦ (P.hasDerivAt t).deriv]
    exact ih P.derivative

private lemma iteratedDeriv_eval_poly_local (j : ℕ) (P : ℝ[X]) (t : ℝ) :
    iteratedDeriv j (fun x ↦ P.eval x) t = (Polynomial.derivative^[j] P).eval t := by
  induction j generalizing P t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ',
      show iteratedDeriv j (fun x ↦ P.eval x) = fun x ↦ (Polynomial.derivative^[j] P).eval x from
        funext fun x ↦ ih P x, Function.comp_apply]
    exact (Polynomial.hasDerivAt _ t).deriv

/-- Nonlinear flux `f(u) = 10 u^3 - 12 u^5 - (3 / 2) u` of the Section 5 benchmark (Eq. (5.1)). -/
def benchmarkFlux (u : ℝ) : ℝ :=
  10 * u ^ 3 - 12 * u ^ 5 - (3 / 2 : ℝ) * u

/-- Definitional formula for `benchmarkFlux`. -/
theorem benchmarkFlux_def :
    benchmarkFlux = fun u : ℝ ↦ 10 * u ^ 3 - 12 * u ^ 5 - (3 / 2 : ℝ) * u := by
  funext u; rw [benchmarkFlux]

/-- Pointwise evaluation of `benchmarkFlux`. -/
@[simp] theorem benchmarkFlux_apply (u : ℝ) :
    benchmarkFlux u = 10 * u ^ 3 - 12 * u ^ 5 - (3 / 2 : ℝ) * u := by
  rw [benchmarkFlux]

/-- Derivative `f'(u) = 30 u^2 - 60 u^4 - 3 / 2` of `benchmarkFlux`. -/
def benchmarkFluxDeriv (u : ℝ) : ℝ :=
  30 * u ^ 2 - 60 * u ^ 4 - (3 / 2 : ℝ)

/-- Definitional formula for `benchmarkFluxDeriv`. -/
theorem benchmarkFluxDeriv_def :
    benchmarkFluxDeriv = fun u : ℝ ↦ 30 * u ^ 2 - 60 * u ^ 4 - (3 / 2 : ℝ) := by
  funext u; rw [benchmarkFluxDeriv]

/-- Pointwise evaluation of `benchmarkFluxDeriv`. -/
@[simp] theorem benchmarkFluxDeriv_apply (u : ℝ) :
    benchmarkFluxDeriv u = 30 * u ^ 2 - 60 * u ^ 4 - (3 / 2 : ℝ) := by
  rw [benchmarkFluxDeriv]

/-- `benchmarkFlux` has derivative `benchmarkFluxDeriv u` everywhere on `ℝ`. -/
theorem hasDerivAt_benchmarkFlux (u : ℝ) :
    HasDerivAt benchmarkFlux (benchmarkFluxDeriv u) u := by
  have h : HasDerivAt (fun y : ℝ ↦ 10 * y ^ 3 - 12 * y ^ 5 - (3 / 2 : ℝ) * y)
      (10 * ((3 : ℕ) * u ^ 2) - 12 * ((5 : ℕ) * u ^ 4) - (3 / 2 : ℝ) * 1) u := by
    exact (((hasDerivAt_pow 3 u).const_mul 10).fun_sub
      ((hasDerivAt_pow 5 u).const_mul 12)).fun_sub ((hasDerivAt_id u).const_mul (3 / 2 : ℝ))
  rw [benchmarkFlux_def]
  refine h.congr_deriv ?_
  rw [benchmarkFluxDeriv_apply]
  push_cast
  ring

/-- `benchmarkFlux` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_benchmarkFlux {n : WithTop ℕ∞} : ContDiff ℝ n benchmarkFlux := by
  rw [benchmarkFlux_def]
  exact (((contDiff_id.pow 3).const_smul (10 : ℝ)).sub
    ((contDiff_id.pow 5).const_smul (12 : ℝ))).sub (contDiff_id.const_smul (3 / 2 : ℝ))

/-- `benchmarkFlux` expressed as `rosenauNonlin` with exponents `![0, 2, 4]` (note `p₀ = 0` for the
linear term `-(3 / 2) u`). -/
theorem benchmarkFlux_eq_rosenauNonlin (u : ℝ) :
    benchmarkFlux u = rosenauNonlin ![(-3 / 2 : ℝ), 30, -60] ![0, 2, 4] u := by
  rw [benchmarkFlux_apply, rosenauNonlin_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

/-- Exact solitary-wave benchmark `u(x, t) = sech(x - t) = (cosh(x - t))⁻¹` of `Eq5.1`. -/
def sechBenchmark (x t : ℝ) : ℝ :=
  (Real.cosh (x - t))⁻¹

/-- Definitional formula for `sechBenchmark`. -/
theorem sechBenchmark_def : sechBenchmark = fun x t : ℝ ↦ (Real.cosh (x - t))⁻¹ := by
  funext x t; rw [sechBenchmark]

/-- Pointwise evaluation of `sechBenchmark`. -/
@[simp] theorem sechBenchmark_apply (x t : ℝ) :
    sechBenchmark x t = (Real.cosh (x - t))⁻¹ := by
  rw [sechBenchmark]

/-- Positivity of `sechBenchmark x t` for all `(x, t) ∈ ℝ × ℝ`. -/
theorem sechBenchmark_pos (x t : ℝ) : 0 < sechBenchmark x t := by
  rw [sechBenchmark_apply, inv_pos]
  exact Real.cosh_pos (x - t)

/-- Time derivative `∂_t sech(x - t) = sech(x - t) * tanh(x - t)`. -/
theorem sechBenchmark_hasDerivAt_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ sechBenchmark x τ) (sechBenchmark x t * Real.tanh (x - t)) t := by
  have harg : HasDerivAt (fun τ ↦ x - τ) (-1) t := by
    simpa using (hasDerivAt_const t x).fun_sub (hasDerivAt_id t)
  have hcomp := (Real.hasDerivAt_inv_cosh (x - t)).comp t harg
  simp_rw [sechBenchmark_apply]
  refine hcomp.congr_deriv ?_
  ring

/-- First spatial derivative `∂_x sech(x - t) = -sech(x - t) * tanh(x - t)`. -/
theorem sechBenchmark_hasDerivAt_x (x t : ℝ) :
    HasDerivAt (fun y ↦ sechBenchmark y t) (-(sechBenchmark x t * Real.tanh (x - t))) x := by
  have harg : HasDerivAt (fun y ↦ y - t) 1 x := by
    simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x t)
  have hcomp := (Real.hasDerivAt_inv_cosh (x - t)).comp x harg
  simp_rw [sechBenchmark_apply]
  refine hcomp.congr_deriv ?_
  ring

private lemma tanh_sq_eq_one_sub_sech_sq (θ : ℝ) :
    Real.tanh θ ^ 2 = 1 - ((Real.cosh θ)⁻¹) ^ 2 := by
  have h := Real.one_sub_tanh_sq θ
  rw [one_div, ← inv_pow] at h
  linarith

private lemma cosh_inv_sq_eq_one_sub_tanh_sq (θ : ℝ) :
    ((Real.cosh θ)⁻¹) ^ 2 = 1 - Real.tanh θ ^ 2 := by
  have h := Real.one_sub_tanh_sq θ
  rw [one_div, ← inv_pow] at h
  exact h.symm

private lemma hasDerivAt_tanh_sub_const (t x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (y - t)) (((Real.cosh (x - t))⁻¹) ^ 2) x := by
  have harg : HasDerivAt (fun y ↦ y - t) 1 x := by
    simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x t)
  have hcomp := (Real.hasDerivAt_tanh (x - t)).comp x harg
  refine hcomp.congr_deriv ?_
  rw [one_div, inv_pow, mul_one]

private lemma sechBenchmark_hasDerivAt_x1 (x t : ℝ) :
    HasDerivAt (fun y ↦ -(sechBenchmark y t * Real.tanh (y - t)))
      (sechBenchmark x t - 2 * sechBenchmark x t ^ 3) x := by
  have h1 := sechBenchmark_hasDerivAt_x x t
  have h2 := hasDerivAt_tanh_sub_const t x
  have hmul := (h1.fun_mul h2).fun_neg
  refine hmul.congr_deriv ?_
  rw [sechBenchmark_apply]
  have hth : Real.tanh (x - t) ^ 2 = 1 - ((Real.cosh (x - t))⁻¹) ^ 2 :=
    tanh_sq_eq_one_sub_sech_sq (x - t)
  linear_combination (Real.cosh (x - t))⁻¹ * hth

private lemma sechBenchmark_hasDerivAt_x2 (x t : ℝ) :
    HasDerivAt (fun y ↦ sechBenchmark y t - 2 * sechBenchmark y t ^ 3)
      ((6 * sechBenchmark x t ^ 3 - sechBenchmark x t) * Real.tanh (x - t)) x := by
  have hs := sechBenchmark_hasDerivAt_x x t
  have h3 := (hs.pow 3).const_mul 2
  refine (hs.fun_sub h3).congr_deriv ?_
  ring

private lemma sechBenchmark_hasDerivAt_x3 (x t : ℝ) :
    HasDerivAt (fun y ↦ (6 * sechBenchmark y t ^ 3 - sechBenchmark y t) * Real.tanh (y - t))
      (sechBenchmark x t - 20 * sechBenchmark x t ^ 3 + 24 * sechBenchmark x t ^ 5) x := by
  have hs := sechBenchmark_hasDerivAt_x x t
  have hf : HasDerivAt (fun y ↦ 6 * sechBenchmark y t ^ 3 - sechBenchmark y t)
      ((18 * sechBenchmark x t ^ 2 - 1) * (-(sechBenchmark x t * Real.tanh (x - t)))) x := by
    have hpow := (hs.pow 3).const_mul 6
    refine (hpow.fun_sub hs).congr_deriv ?_
    ring
  have hT := hasDerivAt_tanh_sub_const t x
  have hmul := hf.fun_mul hT
  refine hmul.congr_deriv ?_
  rw [sechBenchmark_apply]
  have hth : Real.tanh (x - t) ^ 2 = 1 - ((Real.cosh (x - t))⁻¹) ^ 2 :=
    tanh_sq_eq_one_sub_sech_sq (x - t)
  linear_combination (-(18 * ((Real.cosh (x - t))⁻¹) ^ 2 - 1) * (Real.cosh (x - t))⁻¹) * hth

/-- Exact fourth spatial derivative of `sech(x - t)`:
`∂_x^4 sech(x - t) = sech(x - t) - 20 sech(x - t)^3 + 24 sech(x - t)^5`. -/
theorem sechBenchmark_iteratedDeriv_x_four (x t : ℝ) :
    iteratedDeriv 4 (fun y ↦ sechBenchmark y t) x =
      sechBenchmark x t - 20 * sechBenchmark x t ^ 3 + 24 * sechBenchmark x t ^ 5 := by
  have hd1 : iteratedDeriv 1 (fun y ↦ sechBenchmark y t) =
      fun y ↦ -(sechBenchmark y t * Real.tanh (y - t)) := by
    ext y
    rw [iteratedDeriv_one]
    exact (sechBenchmark_hasDerivAt_x y t).deriv
  have hd2 : iteratedDeriv 2 (fun y ↦ sechBenchmark y t) =
      fun y ↦ sechBenchmark y t - 2 * sechBenchmark y t ^ 3 := by
    ext y
    rw [iteratedDeriv_succ, hd1]
    exact (sechBenchmark_hasDerivAt_x1 y t).deriv
  have hd3 : iteratedDeriv 3 (fun y ↦ sechBenchmark y t) =
      fun y ↦ (6 * sechBenchmark y t ^ 3 - sechBenchmark y t) * Real.tanh (y - t) := by
    ext y
    rw [iteratedDeriv_succ, hd2]
    exact (sechBenchmark_hasDerivAt_x2 y t).deriv
  rw [iteratedDeriv_succ, hd3]
  exact (sechBenchmark_hasDerivAt_x3 x t).deriv

/-- Exact verification of the Section 5 Rosenau benchmark PDE (Eq. (5.1)):
`u_t + (1 / 2) u_{xxxxt} = f(u)_x` everywhere on `ℝ × ℝ` for `u(x, t) = sech(x - t)` and
`f = benchmarkFlux`. -/
theorem sechBenchmark_satisfies_rosenau_pde (x t : ℝ) :
    deriv (fun τ ↦ sechBenchmark x τ) t +
      (1 / 2 : ℝ) * deriv (fun τ ↦ iteratedDeriv 4 (fun y ↦ sechBenchmark y τ) x) t =
      deriv (fun y ↦ benchmarkFlux (sechBenchmark y t)) x := by
  have hut : deriv (fun τ ↦ sechBenchmark x τ) t =
      sechBenchmark x t * Real.tanh (x - t) :=
    (sechBenchmark_hasDerivAt_t x t).deriv
  have hfun4 : (fun τ ↦ iteratedDeriv 4 (fun y ↦ sechBenchmark y τ) x) =
      fun τ ↦ sechBenchmark x τ - 20 * sechBenchmark x τ ^ 3 + 24 * sechBenchmark x τ ^ 5 :=
    funext fun τ ↦ sechBenchmark_iteratedDeriv_x_four x τ
  have hu4t : HasDerivAt (fun τ ↦ iteratedDeriv 4 (fun y ↦ sechBenchmark y τ) x)
      ((1 - 60 * sechBenchmark x t ^ 2 + 120 * sechBenchmark x t ^ 4) *
        (sechBenchmark x t * Real.tanh (x - t))) t := by
    rw [hfun4]
    have hs := sechBenchmark_hasDerivAt_t x t
    have hpow3 := (hs.pow 3).const_mul 20
    have hpow5 := (hs.pow 5).const_mul 24
    refine ((hs.fun_sub hpow3).fun_add hpow5).congr_deriv ?_
    ring
  have hfx : HasDerivAt (fun y ↦ benchmarkFlux (sechBenchmark y t))
      (benchmarkFluxDeriv (sechBenchmark x t) *
        (-(sechBenchmark x t * Real.tanh (x - t)))) x := by
    have hcomp := (hasDerivAt_benchmarkFlux (sechBenchmark x t)).comp x
      (sechBenchmark_hasDerivAt_x x t)
    simpa [Function.comp_def] using hcomp
  rw [hut, hu4t.deriv, hfx.deriv, benchmarkFluxDeriv_apply]
  ring

/-- Nonzero boundary values of `sechBenchmark` at `x = ±10` (`Ω = (-10, 10)`): `u(±10, t) > 0 ≠ 0`
for every `t : ℝ`, recording that `Eq5.1` uses nonhomogeneous boundary traces matching
`sech(±10 - t)` rather than homogeneous `Eq1.3`. -/
theorem sechBenchmark_nonzero_boundary_on_neg10_10 (t : ℝ) :
    0 < sechBenchmark (-10) t ∧ 0 < sechBenchmark 10 t ∧
      sechBenchmark (-10) t ≠ 0 ∧ sechBenchmark 10 t ≠ 0 :=
  ⟨sechBenchmark_pos (-10) t, sechBenchmark_pos 10 t,
    (sechBenchmark_pos (-10) t).ne', (sechBenchmark_pos 10 t).ne'⟩

/-! ### 2. Section 5.1 Decay Flux and Initial Data (`eq:rosenau`–`eq:init`) -/

/-- Nonlinear coefficients `c₁ = -1`, `c₂ = 4 / 7`, `c₃ = -4 / 3` of Section 5.1. -/
def decayCoeff : Fin 3 → ℝ :=
  ![-1, 4 / 7, -4 / 3]

/-- Definitional formula for `decayCoeff`. -/
theorem decayCoeff_def : decayCoeff = ![-1, 4 / 7, -4 / 3] := by
  rw [decayCoeff]

/-- Pointwise evaluation of `decayCoeff`. -/
@[simp] theorem decayCoeff_apply (i : Fin 3) :
    decayCoeff i = (![-1, 4 / 7, -4 / 3] : Fin 3 → ℝ) i := by
  rw [decayCoeff]

/-- Nonlinear exponents `p₁ = 7`, `p₂ = 8`, `p₃ = 9` of Section 5.1. -/
def decayExp : Fin 3 → ℕ :=
  ![7, 8, 9]

/-- Definitional formula for `decayExp`. -/
theorem decayExp_def : decayExp = ![7, 8, 9] := by
  rw [decayExp]

/-- Pointwise evaluation of `decayExp`. -/
@[simp] theorem decayExp_apply (i : Fin 3) :
    decayExp i = (![7, 8, 9] : Fin 3 → ℕ) i := by
  rw [decayExp]

/-- Every exponent in `decayExp` satisfies `p_i > 6`, matching Park's decay threshold. -/
theorem decayExp_gt_six (i : Fin 3) : 6 < decayExp i := by
  fin_cases i <;> simp [decayExp_apply]

/-- Section 5.1 polynomial decay flux `f(u) = rosenauNonlin decayCoeff decayExp u`. -/
def decayFlux (u : ℝ) : ℝ :=
  rosenauNonlin decayCoeff decayExp u

/-- Definitional formula for `decayFlux`. -/
theorem decayFlux_def : decayFlux = rosenauNonlin decayCoeff decayExp := by
  funext u; rw [decayFlux]

/-- Pointwise evaluation of `decayFlux`. -/
theorem decayFlux_apply (u : ℝ) : decayFlux u = rosenauNonlin decayCoeff decayExp u := by
  rw [decayFlux]

/-- Explicit polynomial formula `f(u) = -(1 / 8) u^8 + (4 / 63) u^9 - (2 / 15) u^10`. -/
theorem decayFlux_formula (u : ℝ) :
    decayFlux u = -(1 / 8 : ℝ) * u ^ 8 + (4 / 63 : ℝ) * u ^ 9 - (2 / 15 : ℝ) * u ^ 10 := by
  rw [decayFlux_apply, rosenauNonlin_apply, Fin.sum_univ_three]
  simp only [decayCoeff_apply, decayExp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num
  ring

/-- `decayFlux` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_decayFlux {n : WithTop ℕ∞} : ContDiff ℝ n decayFlux := by
  rw [decayFlux_def]
  exact contDiff_rosenauNonlin decayCoeff decayExp

/-- Section 5.1 Gaussian initial profile `ϕ₀(x) = 0.001 e^{-x²}`. -/
def decayInitData (x : ℝ) : ℝ :=
  (1 / 1000 : ℝ) * Real.exp (-(x ^ 2))

/-- Definitional formula for `decayInitData`. -/
theorem decayInitData_def :
    decayInitData = fun x : ℝ ↦ (1 / 1000 : ℝ) * Real.exp (-(x ^ 2)) := by
  funext x; rw [decayInitData]

/-- Pointwise evaluation of `decayInitData`. -/
@[simp] theorem decayInitData_apply (x : ℝ) :
    decayInitData x = (1 / 1000 : ℝ) * Real.exp (-(x ^ 2)) := by
  rw [decayInitData]

/-- Strict positivity of `decayInitData x` for all `x : ℝ`. -/
theorem decayInitData_pos (x : ℝ) : 0 < decayInitData x := by
  rw [decayInitData_apply]
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Endpoint positivity of `decayInitData` at `x = 0` and `x = 1` on `(0, 1)`. -/
theorem decayInitData_pos_endpoints :
    0 < decayInitData 0 ∧ 0 < decayInitData 1 ∧
      decayInitData 0 = 1 / 1000 ∧ decayInitData 1 ≠ 0 :=
  ⟨decayInitData_pos 0, decayInitData_pos 1, by simp, (decayInitData_pos 1).ne'⟩

/-! ### 3. Concrete Joint Non-Vacuity Witness on `(0, 1)` (`N = 2`, `k = 3`, `β = 3` and `5`) -/

/-- Uniform two-cell subdivision `![0, 1 / 2, 1]` of `(0, 1)` (`N = 2`, `h = 1 / 2`). -/
def witnessSubdiv : Fin 3 → ℝ :=
  ![0, 1 / 2, 1]

/-- Definitional formula for `witnessSubdiv`. -/
theorem witnessSubdiv_def : witnessSubdiv = ![0, 1 / 2, 1] := by
  rw [witnessSubdiv]

/-- Pointwise evaluation of `witnessSubdiv`. -/
@[simp] theorem witnessSubdiv_apply (i : Fin 3) :
    witnessSubdiv i = (![0, 1 / 2, 1] : Fin 3 → ℝ) i := by
  rw [witnessSubdiv]

/-- `witnessSubdiv` is a strict interval subdivision of `(0, 1)`. -/
theorem witnessSubdiv_strict :
    Order.IsStrictIntervalSubdivision witnessSubdiv 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, by simp, by simp [Fin.last]⟩
  fin_cases i <;> fin_cases j <;> simp_all
  norm_num

/-- Every cell of `witnessSubdiv` has width `1 / 2`. -/
theorem witnessSubdiv_cellWidth (i : Fin 2) :
    cellWidth witnessSubdiv_strict i = 1 / 2 := by
  fin_cases i <;> simp [cellWidth_def, witnessSubdiv_apply]; norm_num

/-- Global mesh size of `witnessSubdiv` equals `1 / 2`. -/
theorem witnessSubdiv_meshSize : meshSize witnessSubdiv_strict = 1 / 2 := by
  rw [meshSize_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [witnessSubdiv_cellWidth i]
  · simpa [witnessSubdiv_cellWidth 0] using
      Finset.le_sup' (cellWidth witnessSubdiv_strict) (Finset.mem_univ (0 : Fin 2))

/-- `witnessSubdiv` is `1`-quasi-uniform (`γ = 1`). -/
theorem witnessSubdiv_quasiUniform : IsQuasiUniform witnessSubdiv_strict 1 := by
  rw [isQuasiUniform_iff]
  refine ⟨zero_lt_one, fun i ↦ ?_⟩
  rw [witnessSubdiv_meshSize, witnessSubdiv_cellWidth i, one_mul]

/-- Clamped quartic polynomial `x^2 (1 - x)^2` on `(0, 1)`. -/
def witnessPoly : ℝ[X] :=
  Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2

/-- Definitional formula for `witnessPoly`. -/
theorem witnessPoly_def : witnessPoly = Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 := by
  rw [witnessPoly]

/-- Global Sobolev witness `clampedWitness(x) = x^2 (1 - x)^2` in `IntervalHs 0 1 4`. -/
def clampedWitness : IntervalHs 0 1 4 :=
  intervalHsOfPolynomial 0 1 4 witnessPoly

/-- Definitional formula for `clampedWitness`. -/
theorem clampedWitness_def : clampedWitness = intervalHsOfPolynomial 0 1 4 witnessPoly := by
  rw [clampedWitness]

private lemma witnessPoly_eval (t : ℝ) : witnessPoly.eval t = t ^ 2 * (1 - t) ^ 2 := by
  rw [witnessPoly_def]; simp

private lemma witnessPoly_deriv1_eval (t : ℝ) :
    witnessPoly.derivative.eval t = 2 * t * (1 - t) ^ 2 - 2 * t ^ 2 * (1 - t) := by
  have h : HasDerivAt (fun y : ℝ ↦ witnessPoly.eval y) (witnessPoly.derivative.eval t) t :=
    witnessPoly.hasDerivAt t
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * (1 - y) ^ 2)
      (2 * t * (1 - t) ^ 2 - 2 * t ^ 2 * (1 - t)) t := by
    have ha : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hb : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - t)) t := by
      have hsub : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - y) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hp := (hasDerivAt_pow 2 (1 - t)).comp t hsub
      refine hp.congr_deriv ?_
      ring
    have hm := ha.mul hb
    refine hm.congr_deriv ?_
    ring
  have heq : (fun y : ℝ ↦ witnessPoly.eval y) = fun y : ℝ ↦ y ^ 2 * (1 - y) ^ 2 :=
    funext witnessPoly_eval
  rw [heq] at h
  exact h.unique h2

private lemma witnessPoly_deriv4_eval (t : ℝ) :
    (Polynomial.derivative^[4] witnessPoly).eval t = 24 := by
  have hexp : witnessPoly =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    rw [witnessPoly_def]; ring
  rw [hexp]
  simp [Function.iterate_succ, Function.comp_apply]
  norm_num

/-- `clampedWitness` satisfies homogeneous clamped boundary conditions `Eq1.3` on `(0, 1)`. -/
theorem clampedWitness_isClamped : IsClamped (by norm_num : (0 : ℝ) < 1) clampedWitness := by
  rw [isClamped_iff, clampedWitness_def]
  have h01 : (0 : ℝ) < 1 := by norm_num
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have ht0 : intervalHsTrace h01 0 (intervalHsOfPolynomial 0 1 4 witnessPoly) =
      fun p : Icc (0 : ℝ) 1 ↦ witnessPoly.eval p.1 := by
    ext p
    exact intervalHsTrace_intervalHsOfPolynomial h01 h4 (by norm_num) witnessPoly p
  have ht1 : intervalHsTrace h01 1 (intervalHsOfPolynomial 0 1 4 witnessPoly) =
      fun p : Icc (0 : ℝ) 1 ↦ witnessPoly.derivative.eval p.1 := by
    ext p
    exact intervalHsTrace_intervalHsOfPolynomial h01 h4 (by norm_num) witnessPoly p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun f : Icc (0 : ℝ) 1 → ℝ ↦ f ⟨0, left_mem_Icc.mpr h01.le⟩) ht0
    dsimp only at h; rw [h, witnessPoly_eval]; norm_num
  · have h := congrArg (fun f : Icc (0 : ℝ) 1 → ℝ ↦ f ⟨1, right_mem_Icc.mpr h01.le⟩) ht0
    dsimp only at h; rw [h, witnessPoly_eval]; norm_num
  · have h := congrArg (fun f : Icc (0 : ℝ) 1 → ℝ ↦ f ⟨0, left_mem_Icc.mpr h01.le⟩) ht1
    dsimp only at h; rw [h, witnessPoly_deriv1_eval]; norm_num
  · have h := congrArg (fun f : Icc (0 : ℝ) 1 → ℝ ↦ f ⟨1, right_mem_Icc.mpr h01.le⟩) ht1
    dsimp only at h; rw [h, witnessPoly_deriv1_eval]; norm_num

/-- At the midpoint `x = 1 / 2`, `clampedWitness` evaluates to `1 / 16 ≠ 0`. -/
theorem clampedWitness_midpoint_trace :
    intervalHsTrace (by norm_num : (0 : ℝ) < 1) 0 clampedWitness
      ⟨1 / 2, by constructor <;> norm_num⟩ = 1 / 16 := by
  rw [clampedWitness_def, intervalHsTrace_intervalHsOfPolynomial (by norm_num) (by norm_num)
    (by norm_num)]
  simp only [Function.iterate_zero, id_eq]
  rw [witnessPoly_eval]
  norm_num

/-- `clampedWitness` is nonzero in `IntervalHs 0 1 4`. -/
theorem clampedWitness_ne_zero : clampedWitness ≠ 0 := by
  intro hz
  have h := congrArg
    (fun u : IntervalHs 0 1 4 ↦
      intervalHsTrace (by norm_num : (0 : ℝ) < 1) 0 u ⟨1 / 2, by constructor <;> norm_num⟩) hz
  rw [clampedWitness_midpoint_trace, map_zero, ContinuousMap.zero_apply] at h
  norm_num at h

/-- Strict positivity of `intervalHsNormSq clampedWitness`. -/
theorem clampedWitness_normSq_pos : 0 < intervalHsNormSq clampedWitness := by
  refine lt_of_le_of_ne (intervalHsNormSq_nonneg clampedWitness) fun heq ↦ ?_
  have hdef := intervalHsNormSq_def clampedWitness
  have hf4 : Int.fract (4 : ℝ) = 0 := by norm_num
  simp only [hf4, ↓reduceIte, add_zero] at hdef
  have hsq : ‖clampedWitness.1‖ ^ 2 = 0 := by linarith
  exact clampedWitness_ne_zero (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))

/-- The restricted global witness `brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness` is
nonzero in `BrokenHs witnessSubdiv_strict 4`. -/
theorem brokenWitness_ne_zero :
    brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness ≠ 0 := by
  intro hz
  have htr := congrArg
    (fun v : BrokenHs witnessSubdiv_strict 4 ↦
      brokenCellTrace witnessSubdiv_strict 0 0 v
        ⟨1 / 2, right_mem_Icc.mpr (witnessSubdiv_strict.apply_castSucc_lt_succ 0).le⟩) hz
  rw [map_zero, ContinuousMap.zero_apply, brokenCellTrace_def, LinearMap.comp_apply,
    brokenCell_brokenHsOfGlobal,
    intervalHsTrace_intervalHsRestrict (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc _).1
      (witnessSubdiv_strict.apply_castSucc_lt_succ 0)
      (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc _).2 (by norm_num) (by norm_num)] at htr
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hpt : (⟨witnessSubdiv (0 : Fin 2).succ,
      ⟨(witnessSubdiv_strict.isIntervalSubdivision.mem_Icc _).1.trans
        (right_mem_Icc.mpr (witnessSubdiv_strict.apply_castSucc_lt_succ 0).le).1,
      (right_mem_Icc.mpr (witnessSubdiv_strict.apply_castSucc_lt_succ 0).le).2.trans
        (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc _).2⟩⟩ : Icc (0 : ℝ) 1) =
      ⟨1 / 2, by constructor <;> norm_num⟩ := by
    ext; simp [witnessSubdiv_apply]
  have htr' := (congrArg (intervalHsTrace h01 0 clampedWitness) hpt).symm.trans htr
  rw [clampedWitness_midpoint_trace] at htr'
  norm_num at htr'

private lemma witnessHermite_zero_mem :
    (12 * Polynomial.X ^ 2 - 16 * Polynomial.X ^ 3 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3 := by
  rw [Polynomial.mem_degreeLE]; compute_degree!

private lemma witnessHermite_one_mem :
    (12 * (1 - Polynomial.X) ^ 2 - 16 * (1 - Polynomial.X) ^ 3 : ℝ[X]) ∈
      Polynomial.degreeLE ℝ 3 := by
  rw [Polynomial.mem_degreeLE]
  have hexp : 12 * (1 - Polynomial.X) ^ 2 - 16 * (1 - Polynomial.X) ^ 3 =
      (-4 : ℝ[X]) + 24 * Polynomial.X - 36 * Polynomial.X ^ 2 + 16 * Polynomial.X ^ 3 := by
    ring
  rw [hexp]; compute_degree!

/-- Piecewise cubic Hermite polynomial tuple on `witnessSubdiv` (`S(0) = S'(0) = 0`,
`S(1 / 2) = 1`, `S'(1 / 2) = 0`, `S(1) = S'(1) = 0`). -/
def witnessHermiteCellPoly (i : Fin 2) : Polynomial.degreeLE ℝ 3 :=
  if i = 0 then ⟨12 * Polynomial.X ^ 2 - 16 * Polynomial.X ^ 3, witnessHermite_zero_mem⟩
  else ⟨12 * (1 - Polynomial.X) ^ 2 - 16 * (1 - Polynomial.X) ^ 3, witnessHermite_one_mem⟩

/-- Evaluation of `witnessHermiteCellPoly 0` at `t : ℝ`. -/
@[simp] theorem witnessHermiteCellPoly_zero_eval (t : ℝ) :
    (witnessHermiteCellPoly 0).1.eval t = 12 * t ^ 2 - 16 * t ^ 3 := by
  rw [witnessHermiteCellPoly]
  simp

/-- Evaluation of `witnessHermiteCellPoly 1` at `t : ℝ`. -/
@[simp] theorem witnessHermiteCellPoly_one_eval (t : ℝ) :
    (witnessHermiteCellPoly 1).1.eval t = 12 * (1 - t) ^ 2 - 16 * (1 - t) ^ 3 := by
  rw [witnessHermiteCellPoly]
  simp

private lemma witnessHermiteCellPoly_zero_deriv_eval (t : ℝ) :
    (witnessHermiteCellPoly 0).1.derivative.eval t = 24 * t - 48 * t ^ 2 := by
  have h1 := (witnessHermiteCellPoly 0).1.hasDerivAt t
  have h2 : HasDerivAt (fun y : ℝ ↦ 12 * y ^ 2 - 16 * y ^ 3) (24 * t - 48 * t ^ 2) t := by
    have ha := (hasDerivAt_pow 2 t).const_mul 12
    have hb := (hasDerivAt_pow 3 t).const_mul 16
    refine (ha.sub hb).congr_deriv ?_
    ring
  have heq : (fun y : ℝ ↦ (witnessHermiteCellPoly 0).1.eval y) =
      fun y : ℝ ↦ 12 * y ^ 2 - 16 * y ^ 3 := funext witnessHermiteCellPoly_zero_eval
  rw [heq] at h1
  exact h1.unique h2

private lemma witnessHermiteCellPoly_one_deriv_eval (t : ℝ) :
    (witnessHermiteCellPoly 1).1.derivative.eval t =
      -24 * (1 - t) + 48 * (1 - t) ^ 2 := by
  have h1 := (witnessHermiteCellPoly 1).1.hasDerivAt t
  have h2 : HasDerivAt (fun y : ℝ ↦ 12 * (1 - y) ^ 2 - 16 * (1 - y) ^ 3)
      (-24 * (1 - t) + 48 * (1 - t) ^ 2) t := by
    have hsub : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - y) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have ha := ((hasDerivAt_pow 2 (1 - t)).comp t hsub).const_mul 12
    have hb := ((hasDerivAt_pow 3 (1 - t)).comp t hsub).const_mul 16
    refine (ha.sub hb).congr_deriv ?_
    ring
  have heq : (fun y : ℝ ↦ (witnessHermiteCellPoly 1).1.eval y) =
      fun y : ℝ ↦ 12 * (1 - y) ^ 2 - 16 * (1 - y) ^ 3 := funext witnessHermiteCellPoly_one_eval
  rw [heq] at h1
  exact h1.unique h2

/-- Piecewise cubic Hermite test bump `χ ∈ BrokenHsPolySpace witnessSubdiv_strict 4 3`. -/
def witnessHermiteBump : BrokenHsPolySpace witnessSubdiv_strict 4 3 :=
  brokenPolyOfTuple witnessSubdiv_strict 4 3 witnessHermiteCellPoly

/-- Definitional formula for `witnessHermiteBump`. -/
theorem witnessHermiteBump_def :
    witnessHermiteBump = brokenPolyOfTuple witnessSubdiv_strict 4 3 witnessHermiteCellPoly := by
  rw [witnessHermiteBump]

/-- `witnessHermiteBump` is `C¹`-conforming and clamped at every mesh node of `witnessSubdiv`. -/
theorem witnessHermiteBump_clamped (n : Fin 3) :
    nodeJump witnessSubdiv_strict 0 n witnessHermiteBump.1 = 0 ∧
      nodeJump witnessSubdiv_strict 1 n witnessHermiteBump.1 = 0 := by
  rw [witnessHermiteBump_def]
  have htr : ∀ (j : ℕ) (_ : j ≤ 1) (i : Fin 2)
      (p : Icc (witnessSubdiv i.castSucc) (witnessSubdiv i.succ)),
      brokenCellTrace witnessSubdiv_strict j i
        (brokenPolyOfTuple witnessSubdiv_strict 4 3 witnessHermiteCellPoly).1 p =
      (Polynomial.derivative^[j] (witnessHermiteCellPoly i).1).eval p.1 := fun j hj i p ↦
    brokenCellTrace_brokenPolyOfTuple witnessSubdiv_strict (by norm_num)
      (by have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
          linarith) witnessHermiteCellPoly i p
  fin_cases n
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
      nodeJump_zero_node, nodeJump_zero_node, brokenTraceRight_apply, brokenTraceRight_apply,
      htr 0 (by omega), htr 1 (by omega)]
    simp [witnessSubdiv_apply, witnessHermiteCellPoly_zero_deriv_eval]
  · simp only [nodeJump_def, one_ne_zero, ↓reduceDIte,
      show (1 : ℕ) < 2 by omega, LinearMap.sub_apply, brokenTraceLeft_apply,
      brokenTraceRight_apply, htr 0 (by omega), htr 1 (by omega)]
    simp [witnessSubdiv_apply, witnessHermiteCellPoly_zero_deriv_eval,
      witnessHermiteCellPoly_one_deriv_eval]
    norm_num
  · rw [show (⟨2, by decide⟩ : Fin 3) = Fin.last 2 from rfl,
      nodeJump_last_node, nodeJump_last_node,
      brokenTraceLeft_apply, brokenTraceLeft_apply, htr 0 (by omega), htr 1 (by omega)]
    simp [witnessSubdiv_apply, witnessHermiteCellPoly_one_deriv_eval]

private lemma clampedWitness_cell_fourthDeriv_ae_eq (i : Fin 2) :
    (wkpIntervalDeriv (witnessSubdiv i.castSucc) (witnessSubdiv i.succ) ⌊(4 : ℝ)⌋₊ 4
      (brokenCell witnessSubdiv_strict i
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))]
      fun _ ↦ (24 : ℝ) := by
  have hca : (0 : ℝ) ≤ witnessSubdiv i.castSucc :=
    (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc i.castSucc).1
  have hdb : witnessSubdiv i.succ ≤ 1 :=
    (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc i.succ).2
  have hcd := witnessSubdiv_strict.apply_castSucc_lt_succ i
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hcont : ContDiff ℝ 4 (fun t : ℝ ↦ witnessPoly.eval t) :=
    contDiff_eval_poly_local 4 witnessPoly
  let w_cell := wkpOfContDiff (witnessSubdiv i.castSucc) (witnessSubdiv i.succ) ⌊(4 : ℝ)⌋₊
    (fun t ↦ witnessPoly.eval t) (by rw [hfl4]; exact hcont)
  have htr_cell := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd (by norm_num : (0 : ℝ) ≤ 4)
    (j := 0) (by norm_num) (brokenCell witnessSubdiv_strict i
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness))
  have hval1 : (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊
      (brokenCell witnessSubdiv_strict i
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))]
      fun t ↦ witnessPoly.eval t := by
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at htr_cell
    filter_upwards [htr_cell, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, brokenCell_brokenHsOfGlobal,
      intervalHsTrace_intervalHsRestrict hca hcd hdb (by norm_num) (by norm_num) clampedWitness,
      clampedWitness_def, intervalHsTrace_intervalHsOfPolynomial h01 (by norm_num) (by norm_num)]
    simp only [Function.iterate_zero, id_eq]
    rw [congrArg Subtype.val (projIcc_of_mem hcd.le (Ioo_subset_Icc_self htI))]
  have hval2 : (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ w_cell : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))]
      fun t ↦ witnessPoly.eval t :=
    wkpOfContDiff_value_ae_eq _ _ _ _
  have hwkp_eq : (brokenCell witnessSubdiv_strict i
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1 = w_cell :=
    TauCeti.Wkp.ext ⌊(4 : ℝ)⌋₊ (Lp.ext (hval1.trans hval2.symm))
  rw [hwkp_eq]
  have hd4 := wkpIntervalDeriv_wkpOfContDiff_ae_eq
    (witnessSubdiv i.castSucc) (witnessSubdiv i.succ) ⌊(4 : ℝ)⌋₊ 4 (by omega)
    (by rw [hfl4]; exact hcont)
  refine hd4.trans (Eventually.of_forall fun t ↦ ?_)
  rw [iteratedDeriv_eval_poly_local, witnessPoly_deriv4_eval]

/-- Explicit bilinear pairing `B(clampedWitness, witnessHermiteBump) = 12 ≠ 0` on
`witnessSubdiv` for arbitrary `β, σ₀, σ₁`. -/
theorem rosenauBilinear_clampedWitness_bump (β σ₀ σ₁ : ℝ) :
    rosenauBilinear witnessSubdiv_strict β σ₀ σ₁
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) witnessHermiteBump.1 = 12 := by
  have hcl := clampedWitness_isClamped
  rw [rosenauBilinear_consistency witnessSubdiv_strict β σ₀ σ₁ le_rfl clampedWitness
    hcl.val_left hcl.val_right hcl.deriv_left hcl.deriv_right witnessHermiteBump.1]
  have hcell_bump : ∀ i : Fin 2,
      (witnessHermiteBump.1.1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))]
      fun t ↦ (witnessHermiteCellPoly i).1.eval t := fun i ↦ by
    rw [witnessHermiteBump_def]
    have h1 := brokenCell_value_ae_eq witnessSubdiv_strict i
      (brokenPolyOfTuple witnessSubdiv_strict 4 3 witnessHermiteCellPoly).1
    rw [brokenCell_brokenPolyOfTuple] at h1
    exact h1.symm.trans (intervalHsOfPolynomial_value_ae_eq _ _ 4 _)
  have hsum : ∀ i : Fin 2,
      ∫ t in Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ),
        wkpIntervalDeriv (witnessSubdiv i.castSucc) (witnessSubdiv i.succ) ⌊(4 : ℝ)⌋₊ 4
          (brokenCell witnessSubdiv_strict i
            (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1 t *
          witnessHermiteBump.1.1 t =
      24 * ∫ t in (witnessSubdiv i.castSucc)..(witnessSubdiv i.succ),
        (witnessHermiteCellPoly i).1.eval t := fun i ↦ by
    have hlt := (witnessSubdiv_strict.apply_castSucc_lt_succ i).le
    rw [intervalIntegral.integral_of_le hlt, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [clampedWitness_cell_fourthDeriv_ae_eq i, hcell_bump i] with t ht1 ht2
    rw [ht1, ht2]
  rw [Fin.sum_univ_two, hsum 0, hsum 1]
  have hint0 : ∫ t in (witnessSubdiv (0 : Fin 2).castSucc)..(witnessSubdiv (0 : Fin 2).succ),
      (witnessHermiteCellPoly 0).1.eval t = 1 / 4 := by
    have hpts : witnessSubdiv (0 : Fin 2).castSucc = 0 ∧
        witnessSubdiv (0 : Fin 2).succ = 1 / 2 := by simp [witnessSubdiv_apply]
    rw [hpts.1, hpts.2]
    have heq : (fun t ↦ (witnessHermiteCellPoly 0).1.eval t) =
        fun t ↦ 12 * t ^ 2 - 16 * t ^ 3 := funext witnessHermiteCellPoly_zero_eval
    rw [heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ 4 * t ^ 3 - 4 * t ^ 4)
      (f' := fun t : ℝ ↦ 12 * t ^ 2 - 16 * t ^ 3)
      (a := 0) (b := 1 / 2) (fun t _ ↦ by
        have ha := (hasDerivAt_pow 3 t).const_mul 4
        have hb := (hasDerivAt_pow 4 t).const_mul 4
        refine (ha.sub hb).congr_deriv ?_
        ring)
      (((continuous_const.mul (continuous_pow 2)).sub
        (continuous_const.mul (continuous_pow 3))).intervalIntegrable _ _)
    rw [hftc]
    norm_num
  have hint1 : ∫ t in (witnessSubdiv (1 : Fin 2).castSucc)..(witnessSubdiv (1 : Fin 2).succ),
      (witnessHermiteCellPoly 1).1.eval t = 1 / 4 := by
    have hpts : witnessSubdiv (1 : Fin 2).castSucc = 1 / 2 ∧
        witnessSubdiv (1 : Fin 2).succ = 1 := by simp [witnessSubdiv_apply]
    rw [hpts.1, hpts.2]
    have heq : (fun t ↦ (witnessHermiteCellPoly 1).1.eval t) =
        fun t ↦ 12 * (1 - t) ^ 2 - 16 * (1 - t) ^ 3 := funext witnessHermiteCellPoly_one_eval
    rw [heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -(4 * (1 - t) ^ 3 - 4 * (1 - t) ^ 4))
      (f' := fun t : ℝ ↦ 12 * (1 - t) ^ 2 - 16 * (1 - t) ^ 3)
      (a := 1 / 2) (b := 1) (fun t _ ↦ by
        have hsub : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - y) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
        have ha := ((hasDerivAt_pow 3 (1 - t)).comp t hsub).const_mul 4
        have hb := ((hasDerivAt_pow 4 (1 - t)).comp t hsub).const_mul 4
        refine (ha.sub hb).neg.congr_deriv ?_
        ring)
      (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).sub
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))).intervalIntegrable
        _ _)
    rw [hftc]
    norm_num
  rw [hint0, hint1]
  norm_num

/-- Non-degeneracy of the Wheeler projection on `(0, 1)`: for every coercive choice `(β, σ₀, σ₁)`,
`wheelerProj ... clampedWitness ≠ 0`. -/
theorem wheelerProj_clampedWitness_ne_zero {β σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
      (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁ v.1 ≤
        rosenauBilinear witnessSubdiv_strict β σ₀ σ₁ v.1 v.1) :
    wheelerProj witnessSubdiv_strict β hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) 3 hcoerc
      clampedWitness ≠ 0 := by
  intro hz
  have hgal := wheelerProj_galerkin_orthogonality witnessSubdiv_strict β hσ₀ hσ₁
    (by norm_num : (7 / 2 : ℝ) < 4) 3 hcoerc clampedWitness witnessHermiteBump
  rw [hz, ZeroMemClass.coe_zero, sub_zero, rosenauBilinear_clampedWitness_bump] at hgal
  norm_num at hgal

/-- Exact fixed-time PDE right-hand side `u_w + u_w'''' = x^2 (1 - x)^2 + 24` in `L²(0, 1)` for
`clampedWitness`. -/
def witnessRhs : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 0 clampedWitness.1 +
    wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 4 clampedWitness.1

/-- Definitional formula for `witnessRhs`. -/
theorem witnessRhs_def :
    witnessRhs =
      wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 0 clampedWitness.1 +
        wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 4 clampedWitness.1 := by
  rw [witnessRhs]

/-- Almost-everywhere formula `witnessRhs(y) = y^2 (1 - y)^2 + 24` on `(0, 1)`. -/
theorem witnessRhs_ae_eq :
    (witnessRhs : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun y ↦ y ^ 2 * (1 - y) ^ 2 + 24 := by
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hcont : ContDiff ℝ 4 (fun t : ℝ ↦ witnessPoly.eval t) :=
    contDiff_eval_poly_local 4 witnessPoly
  let w_glob := wkpOfContDiff (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ (fun t ↦ witnessPoly.eval t)
    (by rw [hfl4]; exact hcont)
  have hval1 : (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ clampedWitness.1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ witnessPoly.eval t := by
    rw [clampedWitness_def]
    exact intervalHsOfPolynomial_value_ae_eq 0 1 4 witnessPoly
  have hval2 : (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ w_glob : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ witnessPoly.eval t :=
    wkpOfContDiff_value_ae_eq 0 1 ⌊(4 : ℝ)⌋₊ _
  have hwkp_eq : clampedWitness.1 = w_glob :=
    TauCeti.Wkp.ext ⌊(4 : ℝ)⌋₊ (Lp.ext (hval1.trans hval2.symm))
  have hd0 : (wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 0 clampedWitness.1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun y ↦ y ^ 2 * (1 - y) ^ 2 := by
    rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
    exact hval1.trans (Eventually.of_forall witnessPoly_eval)
  have hd4 : (wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 4 clampedWitness.1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (24 : ℝ) := by
    rw [hwkp_eq]
    refine (wkpIntervalDeriv_wkpOfContDiff_ae_eq (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 4 (by omega)
      (by rw [hfl4]; exact hcont)).trans ?_
    exact Eventually.of_forall fun y ↦ by
      rw [iteratedDeriv_eval_poly_local, witnessPoly_deriv4_eval]
  rw [witnessRhs_def]
  filter_upwards [Lp.coeFn_add (wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 0 clampedWitness.1)
    (wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 4 clampedWitness.1), hd0, hd4] with y hsum h0 h4
  rw [hsum, Pi.add_apply, h0, h4]

/-- `witnessRhs` is nonzero in `L²(0, 1)`. -/
theorem witnessRhs_ne_zero : witnessRhs ≠ 0 := by
  intro hz
  have hpos : (0 : ℝ) < ∫ y in Ioo (0 : ℝ) 1, witnessRhs y := by
    have heq : ∫ y in Ioo (0 : ℝ) 1, witnessRhs y =
        ∫ y in Ioo (0 : ℝ) 1, (y ^ 2 * (1 - y) ^ 2 + 24) :=
      integral_congr_ae witnessRhs_ae_eq
    have hge : ∫ y in Ioo (0 : ℝ) 1, (24 : ℝ) ≤
        ∫ y in Ioo (0 : ℝ) 1, (y ^ 2 * (1 - y) ^ 2 + 24) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by norm_num) ?_
        (ae_of_all _ fun y ↦ by nlinarith [sq_nonneg (y * (1 - y))])
      exact ((continuous_id.pow 2).mul ((continuous_const.sub continuous_id).pow 2) |>.add
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h24 : ∫ _ in Ioo (0 : ℝ) 1, (24 : ℝ) = 24 := by
      simp [MeasureTheory.integral_const]
    linarith
  have hz0 : ∫ y in Ioo (0 : ℝ) 1, (witnessRhs : ℝ → ℝ) y = 0 := by
    rw [hz]
    exact (integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))).trans
      (MeasureTheory.integral_zero _ _)
  linarith

/-- Nonzero fixed-time DG weak solution instance on `witnessSubdiv` (`IsRosenauWeakSolAt`). -/
theorem clampedWitness_isRosenauWeakSolAt (β σ₀ σ₁ : ℝ) :
    IsRosenauWeakSolAt witnessSubdiv_strict β σ₀ σ₁
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) witnessRhs := by
  have hcl := clampedWitness_isClamped
  refine weakFormulation_of_classical_rosenau witnessSubdiv_strict β σ₀ σ₁ le_rfl clampedWitness
    hcl.val_left hcl.val_right hcl.deriv_left hcl.deriv_right ?_
  rw [witnessRhs_def]
  filter_upwards [Lp.coeFn_add (wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 0 clampedWitness.1)
    (wkpIntervalDeriv (0 : ℝ) 1 ⌊(4 : ℝ)⌋₊ 4 clampedWitness.1)] with y hy
  rw [hy, Pi.add_apply]

/-- Nonzero constant-in-time DG weak solution instance (`IsRosenauWeakSol`) with `f = 0`. -/
theorem clampedWitness_isRosenauWeakSol (β σ₀ σ₁ T : ℝ) :
    IsRosenauWeakSol witnessSubdiv_strict β σ₀ σ₁ T (contDiff_const (c := (0 : ℝ)))
      (fun _ ↦ brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) (fun _ ↦ 0)
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) := by
  rw [isRosenauWeakSol_iff]
  refine ⟨rfl, fun i t _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simpa using hasDerivWithinAt_const t (Icc 0 T)
      (brokenCell witnessSubdiv_strict i
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1
  · have hflux0 : brokenFluxDeriv witnessSubdiv_strict
        (f := fun _ : ℝ ↦ (0 : ℝ)) (contDiff_const (c := (0 : ℝ)))
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) = 0 := by
      apply Lp.ext
      refine ((brokenHs_ae_eq_of_cells_local (fun i ↦ ?_)).trans
        (Lp.coeFn_zero ℝ 2 _).symm)
      filter_upwards [brokenFluxDeriv_ae_eq_cell witnessSubdiv_strict
        (contDiff_const (c := (0 : ℝ)))
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) i] with y hy
      rw [hy, deriv_const', zero_mul]; rfl
    rw [hflux0]
    exact isRosenauWeakSolAt_zero witnessSubdiv_strict β σ₀ σ₁
where
  brokenHs_ae_eq_of_cells_local {F G : ℝ → ℝ}
      (hc : ∀ i : Fin 2,
        F =ᵐ[volume.restrict (Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))] G) :
      F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] G := by
    have hu : F =ᵐ[volume.restrict
        (⋃ i : Fin 2, Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))] G :=
      (ae_restrict_iUnion_iff _ _).mpr hc
    rwa [Measure.restrict_congr_set (iUnion_cells_ae_eq_Ioo witnessSubdiv_strict)] at hu

/-- **Joint non-vacuity witness for every `β ≥ 3`**: simultaneously constructs penalty parameters
`(σ₀, σ₁)` satisfying coercivity on `BrokenHsPolySpace witnessSubdiv_strict 4 3`, non-degenerate
`clampedWitness ≠ 0`, `IsClamped`, `wheelerProj ... clampedWitness ≠ 0`, `IsRosenauWeakSolAt`,
`IsSemidiscreteSol`, `semidiscrete_apriori_bound`, `exists_wheeler_energy_error_le`, and
`exists_wheeler_L2_error_le`. -/
theorem joint_nonvacuity_witness_of_three_le {β : ℝ} (hβ : 3 ≤ β) :
    ∃ (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
      (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
        (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁ v.1 ≤
          rosenauBilinear witnessSubdiv_strict β σ₀ σ₁ v.1 v.1)
      (C_ap C_en C_L2 : ℝ),
      0 < C_ap ∧ 0 < C_en ∧ 0 < C_L2 ∧
      let u_h0 := wheelerProj witnessSubdiv_strict β hσ₀ hσ₁
        (by norm_num : (7 / 2 : ℝ) < 4) 3 hcoerc clampedWitness
      clampedWitness ≠ 0 ∧
      IsClamped (by norm_num : (0 : ℝ) < 1) clampedWitness ∧
      u_h0 ≠ 0 ∧
      0 < rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ u_h0.1 ∧
      IsRosenauWeakSolAt witnessSubdiv_strict β σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) witnessRhs ∧
      IsSemidiscreteSol witnessSubdiv_strict β σ₀ σ₁ 0 1 (fun _ ↦ u_h0) 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖u_h0.1.1‖ + rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ u_h0.1 ≤
          C_ap * rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ u_h0.1) ∧
      rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - u_h0.1) ≤
        C_en * (1 / 2 : ℝ) ^ (4 : ℝ) * intervalHsNormSq clampedWitness ∧
      ‖(brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - u_h0.1).1‖ ^ 2 ≤
        C_L2 * (1 / 2 : ℝ) ^ (8 : ℝ) * intervalHsNormSq clampedWitness := by
  obtain ⟨σ₀_c, hσ₀_c, σ₁_c, hσ₁_c, hcoerc_gen⟩ :=
    exists_rosenauBilinear_coercive 3 (a := 0) (b := 1) one_pos hβ
  obtain ⟨σ₀_a, hσ₀_a, σ₁_a, hσ₁_a, hap_gen⟩ :=
    semidiscrete_apriori_bound 3 (a := 0) (b := 1) zero_lt_one one_pos hβ
  set σ₀ := max σ₀_c σ₀_a
  set σ₁ := max σ₁_c σ₁_a
  have hσ₀ : 0 < σ₀ := lt_of_lt_of_le hσ₀_c (le_max_left _ _)
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le hσ₁_c (le_max_left _ _)
  have hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
      (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁ v.1 ≤
        rosenauBilinear witnessSubdiv_strict β σ₀ σ₁ v.1 v.1 :=
    fun v ↦ hcoerc_gen (le_max_left _ _) (le_max_left _ _) witnessSubdiv_strict
      witnessSubdiv_quasiUniform (by norm_num) v
  obtain ⟨C_ap, hCap_pos, hCap⟩ := hap_gen (le_max_right _ _) (le_max_right _ _) le_rfl zero_le_one
  obtain ⟨C_en, hCen_pos, hCen⟩ :=
    exists_wheeler_energy_error_le (a := 0) (b := 1) (k := 3) (s := 4)
      le_rfl (by norm_num) one_pos hβ hσ₀ hσ₁
  obtain ⟨C_L2, hCL2_pos, hCL2⟩ :=
    exists_wheeler_L2_error_le (a := 0) (b := 1) (k := 3) (s := 4)
      le_rfl (by norm_num) one_pos hβ hσ₀ hσ₁
  set u_h0 := wheelerProj witnessSubdiv_strict β hσ₀ hσ₁
    (by norm_num : (7 / 2 : ℝ) < 4) 3 hcoerc clampedWitness
  have hu_ne : u_h0 ≠ 0 := wheelerProj_clampedWitness_ne_zero hσ₀ hσ₁ hcoerc
  have hen_pos : 0 < rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ u_h0.1 := by
    rw [rosenauEnergyNorm_def]
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne
      (rosenauEnergyNormSq_nonneg witnessSubdiv_strict β hσ₀.le hσ₁.le u_h0.1) fun heq ↦ ?_)
    exact hu_ne (eq_zero_of_rosenauEnergyNormSq_eq_zero witnessSubdiv_strict β hσ₀ hσ₁
      (by norm_num) u_h0 heq.symm)
  have hsemisol : IsSemidiscreteSol witnessSubdiv_strict β σ₀ σ₁ 0 1 (fun _ ↦ u_h0) 0 :=
    isSemidiscreteSol_const_zero_flux witnessSubdiv_strict β σ₀ σ₁ 1 u_h0
  have hμ : min (((3 : ℕ) : ℝ) + 1) (4 : ℝ) = 4 := by norm_num
  have hen_err := hCen witnessSubdiv_strict witnessSubdiv_quasiUniform hcoerc clampedWitness
    clampedWitness_isClamped
  have hl2_err := hCL2 witnessSubdiv_strict witnessSubdiv_quasiUniform hcoerc clampedWitness
    clampedWitness_isClamped
  rw [witnessSubdiv_meshSize] at hen_err hl2_err
  have hexp4 : 2 * (min (((3 : ℕ) : ℝ) + 1) (4 : ℝ) - 2) = (4 : ℝ) := by rw [hμ]; norm_num
  have hexp8 : 2 * min (((3 : ℕ) : ℝ) + 1) (4 : ℝ) = (8 : ℝ) := by rw [hμ]; norm_num
  rw [hexp4] at hen_err
  rw [hexp8] at hl2_err
  refine ⟨σ₀, σ₁, hσ₀, hσ₁, hcoerc, C_ap, C_en, C_L2, hCap_pos, hCen_pos, hCL2_pos,
    clampedWitness_ne_zero, clampedWitness_isClamped, hu_ne, hen_pos,
    clampedWitness_isRosenauWeakSolAt β σ₀ σ₁, hsemisol, fun t ht ↦ ?_, hen_err, hl2_err⟩
  exact hCap witnessSubdiv_strict witnessSubdiv_quasiUniform (by norm_num)
    (fun _ ↦ by simp) hsemisol t ht

/-- Joint non-vacuity witness instantiated at `β = 3`. -/
theorem joint_nonvacuity_witness_beta_three :
    ∃ (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
      (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
        (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict 3 σ₀ σ₁ v.1 ≤
          rosenauBilinear witnessSubdiv_strict 3 σ₀ σ₁ v.1 v.1)
      (C_ap C_en C_L2 : ℝ),
      0 < C_ap ∧ 0 < C_en ∧ 0 < C_L2 ∧
      let u_h0 := wheelerProj witnessSubdiv_strict 3 hσ₀ hσ₁
        (by norm_num : (7 / 2 : ℝ) < 4) 3 hcoerc clampedWitness
      clampedWitness ≠ 0 ∧
      IsClamped (by norm_num : (0 : ℝ) < 1) clampedWitness ∧
      u_h0 ≠ 0 ∧
      0 < rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ u_h0.1 ∧
      IsRosenauWeakSolAt witnessSubdiv_strict 3 σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) witnessRhs ∧
      IsSemidiscreteSol witnessSubdiv_strict 3 σ₀ σ₁ 0 1 (fun _ ↦ u_h0) 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖u_h0.1.1‖ + rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ u_h0.1 ≤
          C_ap * rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ u_h0.1) ∧
      rosenauEnergyNormSq witnessSubdiv_strict 3 σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - u_h0.1) ≤
        C_en * (1 / 2 : ℝ) ^ (4 : ℝ) * intervalHsNormSq clampedWitness ∧
      ‖(brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - u_h0.1).1‖ ^ 2 ≤
        C_L2 * (1 / 2 : ℝ) ^ (8 : ℝ) * intervalHsNormSq clampedWitness :=
  joint_nonvacuity_witness_of_three_le le_rfl

/-- Joint non-vacuity witness instantiated at `β = 5`. -/
theorem joint_nonvacuity_witness_beta_five :
    ∃ (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
      (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
        (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict 5 σ₀ σ₁ v.1 ≤
          rosenauBilinear witnessSubdiv_strict 5 σ₀ σ₁ v.1 v.1)
      (C_ap C_en C_L2 : ℝ),
      0 < C_ap ∧ 0 < C_en ∧ 0 < C_L2 ∧
      let u_h0 := wheelerProj witnessSubdiv_strict 5 hσ₀ hσ₁
        (by norm_num : (7 / 2 : ℝ) < 4) 3 hcoerc clampedWitness
      clampedWitness ≠ 0 ∧
      IsClamped (by norm_num : (0 : ℝ) < 1) clampedWitness ∧
      u_h0 ≠ 0 ∧
      0 < rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ u_h0.1 ∧
      IsRosenauWeakSolAt witnessSubdiv_strict 5 σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) witnessRhs ∧
      IsSemidiscreteSol witnessSubdiv_strict 5 σ₀ σ₁ 0 1 (fun _ ↦ u_h0) 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖u_h0.1.1‖ + rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ u_h0.1 ≤
          C_ap * rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ u_h0.1) ∧
      rosenauEnergyNormSq witnessSubdiv_strict 5 σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - u_h0.1) ≤
        C_en * (1 / 2 : ℝ) ^ (4 : ℝ) * intervalHsNormSq clampedWitness ∧
      ‖(brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - u_h0.1).1‖ ^ 2 ≤
        C_L2 * (1 / 2 : ℝ) ^ (8 : ℝ) * intervalHsNormSq clampedWitness :=
  joint_nonvacuity_witness_of_three_le (by norm_num)

end Papers.arxiv_1911_12795
