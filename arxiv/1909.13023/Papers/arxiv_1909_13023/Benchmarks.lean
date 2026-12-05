module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan, G. Naga Raju, Ashlesha A. Bhise, "Simple smoothness indicator WENO-Z scheme for
hyperbolic conservation laws", arXiv:1909.13023, https://arxiv.org/abs/1909.13023 (DOI:
10.1016/j.apnum.2020.06.006). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmark Problems and Compressible Euler Systems for WENO-UD5

This file formalizes the scalar advection benchmarks, discontinuous reconstruction test function,
initial profiles, and one- and two-dimensional compressible Euler gas dynamics systems from
Sections 3.2–3.4 and 4.1–4.4 of Rathan, Raju, and Bhise (`arXiv:1909.13023`).

## Main declarations

### Scalar advection and critical-point benchmarks
* `Papers.arxiv_1909_13023.advectionInitCase1`: smooth sinusoidal initial profile
  `u₀(x) = sin(π x)` with smoothness, 2-periodicity, and exact linear advection PDE solution.
* `Papers.arxiv_1909_13023.advectionInitCase2`: initial profile
  `u₀(x) = sin(π x - sin(π x) / π)` with smoothness, 2-periodicity, and existence of a genuine
  first-order critical point (`u' = 0`, `u'' ≠ 0`, `u''' ≠ 0`) in `[-1, 1]`.
* `Papers.arxiv_1909_13023.advectionInitSinCube`: initial profile `u₀(x) = sin³(π x)` with
  smoothness and a genuine second-order critical point at `0` (`u'(0) = 0`, `u''(0) = 0`,
  `u'''(0) = 6 π³ ≠ 0`).
* `Papers.arxiv_1909_13023.discontinuousTestFn`: piecewise smooth test function with
  `f'(0) = 0` and a jump discontinuity of size `1` at `x = 1 / 2`.
* `Papers.arxiv_1909_13023.nonlinearWeightTestInit`: Section 4.1 piecewise smooth initial profile
  for weight-distribution diagnostics.
* `Papers.arxiv_1909_13023.gaussianSquareInit`: Section 4.2 Gaussian-plus-square-wave initial
  profile.

### Compressible Euler equations and benchmark initial states
* `Papers.arxiv_1909_13023.euler1DPressure`, `Papers.arxiv_1909_13023.euler1DEnergy`,
  `Papers.arxiv_1909_13023.euler1DConsState`, `Papers.arxiv_1909_13023.euler1DFlux`:
  1D polytropic ideal-gas equation of state, conserved state, and conservative physical flux.
* `Papers.arxiv_1909_13023.euler1DJacobian`: exact Jacobian matrix `A(U) = ∂F/∂U`.
* `Papers.arxiv_1909_13023.hasFDerivAt_euler1DFlux`: Fréchet differentiability of the 1D Euler
  flux with exact derivative `euler1DJacobian`.
* `Papers.arxiv_1909_13023.euler1DSoundSpeedSq`, `Papers.arxiv_1909_13023.euler1DSoundSpeed`:
  squared and positive sound speed.
* `Papers.arxiv_1909_13023.charpoly_euler1DJacobian`,
  `Papers.arxiv_1909_13023.charpoly_euler1DJacobian_eq_mul`: exact characteristic polynomial and
  factorization over `u - c`, `u`, `u + c`.
* `Papers.arxiv_1909_13023.euler1DRightEigvec₁`, `Papers.arxiv_1909_13023.euler1DRightEigvec₂`,
  `Papers.arxiv_1909_13023.euler1DRightEigvec₃`: explicit right eigenvectors for `u - c`, `u`,
  `u + c` and strict hyperbolicity for `0 < c`.
* `Papers.arxiv_1909_13023.euler2DPressure`, `Papers.arxiv_1909_13023.euler2DEnergy`,
  `Papers.arxiv_1909_13023.euler2DConsState`: 2D polytropic equation of state.
* `Papers.arxiv_1909_13023.sodInit`, `Papers.arxiv_1909_13023.laxInit`,
  `Papers.arxiv_1909_13023.mach3Init`, `Papers.arxiv_1909_13023.riemann2DInit`: initial states
  for the Sod, Lax, Mach 3 shock-entropy, and 2D Riemann benchmarks, with positivity of density,
  pressure, and sound speed (`γ = 7 / 5`).

## Source correspondence

* Section 3.2, Case 1: `advectionInitCase1`,
  `contDiff_advectionInitCase1`, `advectionInitCase1_periodic`, `advectionSolCase1_pde`.
* Section 3.2, Case 2: `advectionInitCase2`, `contDiff_advectionInitCase2`,
  `advectionInitCase2_periodic`, `exists_firstOrderCriticalPoint_advectionInitCase2`.
* Section 3.3 (discontinuous test function): `discontinuousTestFn`,
  `deriv_discontinuousTestFn_zero`, `tendsto_discontinuousTestFn_left`,
  `tendsto_discontinuousTestFn_right`.
* Section 3.4 (second-order critical point test): `advectionInitSinCube`,
  `contDiff_advectionInitSinCube`, `deriv_advectionInitSinCube_zero`,
  `iteratedDeriv_two_advectionInitSinCube_zero`, `iteratedDeriv_three_advectionInitSinCube_zero`.
* Section 4.1: `nonlinearWeightTestInit`.
* Section 4.2: `gaussianKernel`, `gaussianSquareInit`.
* Section 4.3: `euler1DPressure`, `euler1DEnergy`, `euler1DConsState`,
  `euler1DFlux`, `euler1DJacobian`, `hasFDerivAt_euler1DFlux`, `euler1DSoundSpeedSq`,
  `euler1DSoundSpeed`, `charpoly_euler1DJacobian`, `charpoly_euler1DJacobian_eq_mul`,
  `euler1DRightEigvec₁`, `euler1DRightEigvec₂`, `euler1DRightEigvec₃`, `sodInit`, `laxInit`,
  `mach3Init`.
* Section 4.4: `euler2DPressure`, `euler2DEnergy`, `euler2DConsState`,
  `riemann2DInit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_13023

open Filter Topology

/-! ### Section 3.2–3.4 and 4.1–4.2: Scalar Advection and Critical-Point Benchmarks -/

private lemma hasDerivAt_pi_mul (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
  simpa using (hasDerivAt_id x).const_mul Real.pi

private lemma hasDerivAt_sin_pi_mul (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x :=
  (Real.hasDerivAt_sin (Real.pi * x)).comp x (hasDerivAt_pi_mul x)

private lemma hasDerivAt_cos_pi_mul (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x :=
  (Real.hasDerivAt_cos (Real.pi * x)).comp x (hasDerivAt_pi_mul x)

/-- Case 1 smooth initial condition `u₀(x) = sin(π x)` for the linear advection equation. -/
noncomputable def advectionInitCase1 (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

lemma advectionInitCase1_def (x : ℝ) :
    advectionInitCase1 x = Real.sin (Real.pi * x) := rfl

@[simp, grind =]
lemma advectionInitCase1_apply (x : ℝ) :
    advectionInitCase1 x = Real.sin (Real.pi * x) := rfl

/-- The Case 1 initial condition `sin(π x)` is infinitely differentiable. -/
theorem contDiff_advectionInitCase1 : ContDiff ℝ ⊤ advectionInitCase1 := by
  unfold advectionInitCase1
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The Case 1 initial condition `sin(π x)` is 2-periodic. -/
theorem advectionInitCase1_periodic (x : ℝ) :
    advectionInitCase1 (x + 2) = advectionInitCase1 x := by
  simp only [advectionInitCase1_apply]
  have h : Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

/-- Exact traveling-wave solution `u(x, t) = u₀(x - t)` for the Case 1 linear advection test. -/
noncomputable def advectionSolCase1 (x t : ℝ) : ℝ :=
  advectionInitCase1 (x - t)

lemma advectionSolCase1_def (x t : ℝ) :
    advectionSolCase1 x t = advectionInitCase1 (x - t) := rfl

@[simp, grind =]
lemma advectionSolCase1_apply (x t : ℝ) :
    advectionSolCase1 x t = Real.sin (Real.pi * (x - t)) := rfl

/-- Exact spatial derivative of the Case 1 linear advection solution. -/
theorem hasDerivAt_advectionSolCase1_x (x t : ℝ) :
    HasDerivAt (fun ξ ↦ advectionSolCase1 ξ t)
      (Real.pi * Real.cos (Real.pi * (x - t))) x := by
  have h1 : HasDerivAt (fun ξ ↦ Real.pi * (ξ - t)) Real.pi x := by
    simpa using ((hasDerivAt_id x).sub_const t).const_mul Real.pi
  have h2 := (Real.hasDerivAt_sin (Real.pi * (x - t))).comp x h1
  have hmul : Real.cos (Real.pi * (x - t)) * Real.pi = Real.pi * Real.cos (Real.pi * (x - t)) :=
    mul_comm _ _
  rw [hmul] at h2
  exact h2

/-- Exact temporal derivative of the Case 1 linear advection solution. -/
theorem hasDerivAt_advectionSolCase1_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ advectionSolCase1 x τ)
      (-(Real.pi * Real.cos (Real.pi * (x - t)))) t := by
  have h1 : HasDerivAt (fun τ ↦ Real.pi * (x - τ)) (-Real.pi) t := by
    simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul Real.pi
  have h2 := (Real.hasDerivAt_sin (Real.pi * (x - t))).comp t h1
  have hmul :
      Real.cos (Real.pi * (x - t)) * (-Real.pi) = -(Real.pi * Real.cos (Real.pi * (x - t))) := by
    ring
  rw [hmul] at h2
  exact h2

/-- The traveling wave `u(x, t) = sin(π (x - t))` solves the linear advection PDE
`u_t + u_x = 0`. -/
theorem advectionSolCase1_pde (x t : ℝ) :
    deriv (fun τ ↦ advectionSolCase1 x τ) t +
      deriv (fun ξ ↦ advectionSolCase1 ξ t) x = 0 := by
  rw [(hasDerivAt_advectionSolCase1_t x t).deriv, (hasDerivAt_advectionSolCase1_x x t).deriv]
  ring

/-- Phase function `g(x) = π x - sin(π x) / π` appearing in the Case 2 critical-point test. -/
noncomputable def advectionPhaseCase2 (x : ℝ) : ℝ :=
  Real.pi * x - Real.sin (Real.pi * x) / Real.pi

lemma advectionPhaseCase2_def (x : ℝ) :
    advectionPhaseCase2 x = Real.pi * x - Real.sin (Real.pi * x) / Real.pi := rfl

@[simp, grind =]
lemma advectionPhaseCase2_apply (x : ℝ) :
    advectionPhaseCase2 x = Real.pi * x - Real.sin (Real.pi * x) / Real.pi := rfl

/-- Case 2 smooth initial condition `u₀(x) = sin(π x - sin(π x) / π)` with a first-order
critical point in `[-1, 1]`. -/
noncomputable def advectionInitCase2 (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi)

lemma advectionInitCase2_def (x : ℝ) :
    advectionInitCase2 x = Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) := rfl

@[simp, grind =]
lemma advectionInitCase2_apply (x : ℝ) :
    advectionInitCase2 x = Real.sin (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) := rfl

/-- The Case 2 initial condition is infinitely differentiable. -/
theorem contDiff_advectionInitCase2 : ContDiff ℝ ⊤ advectionInitCase2 := by
  unfold advectionInitCase2
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.pi * x) := contDiff_const.mul contDiff_id
  have hsin : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin (Real.pi * x)) := Real.contDiff_sin.comp hlin
  exact Real.contDiff_sin.comp (hlin.sub (hsin.div_const Real.pi))

/-- The Case 2 initial condition is 2-periodic. -/
theorem advectionInitCase2_periodic (x : ℝ) :
    advectionInitCase2 (x + 2) = advectionInitCase2 x := by
  simp only [advectionInitCase2_apply]
  have h1 : Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi := by ring
  rw [h1, Real.sin_add_two_pi]
  have h2 :
      Real.pi * x + 2 * Real.pi - Real.sin (Real.pi * x) / Real.pi =
        (Real.pi * x - Real.sin (Real.pi * x) / Real.pi) + 2 * Real.pi := by ring
  rw [h2, Real.sin_add_two_pi]

private lemma hasDerivAt_advectionPhaseCase2 (x : ℝ) :
    HasDerivAt advectionPhaseCase2 (Real.pi - Real.cos (Real.pi * x)) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y) / Real.pi)
      (Real.cos (Real.pi * x)) x := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simpa [mul_div_cancel_right₀ _ hpi] using (hasDerivAt_sin_pi_mul x).div_const Real.pi
  exact (hasDerivAt_pi_mul x).sub hdiv

private lemma hasDerivAt_phasePrimeCase2 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.pi - Real.cos (Real.pi * y))
      (Real.pi * Real.sin (Real.pi * x)) x := by
  have h := (hasDerivAt_const x Real.pi).sub (hasDerivAt_cos_pi_mul x)
  have hval : 0 - -Real.sin (Real.pi * x) * Real.pi = Real.pi * Real.sin (Real.pi * x) := by ring
  rw [hval] at h
  exact h

private lemma hasDerivAt_advectionInitCase2 (x : ℝ) :
    HasDerivAt advectionInitCase2
      (Real.cos (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x))) x :=
  (Real.hasDerivAt_sin (advectionPhaseCase2 x)).comp x (hasDerivAt_advectionPhaseCase2 x)

private lemma deriv_advectionInitCase2 (x : ℝ) :
    deriv advectionInitCase2 x =
      Real.cos (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) :=
  (hasDerivAt_advectionInitCase2 x).deriv

private lemma hasDerivAt_deriv_advectionInitCase2 (x : ℝ) :
    HasDerivAt (deriv advectionInitCase2)
      (-Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) ^ 2 +
        Real.cos (advectionPhaseCase2 x) * (Real.pi * Real.sin (Real.pi * x))) x := by
  have hfun : deriv advectionInitCase2 =
      fun y ↦ Real.cos (advectionPhaseCase2 y) * (Real.pi - Real.cos (Real.pi * y)) :=
    funext deriv_advectionInitCase2
  rw [hfun]
  have h1 : HasDerivAt (fun y ↦ Real.cos (advectionPhaseCase2 y))
      (-Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x))) x :=
    (Real.hasDerivAt_cos (advectionPhaseCase2 x)).comp x (hasDerivAt_advectionPhaseCase2 x)
  have hprod := h1.mul (hasDerivAt_phasePrimeCase2 x)
  have hval :
      -Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) *
          (Real.pi - Real.cos (Real.pi * x)) +
        Real.cos (advectionPhaseCase2 x) * (Real.pi * Real.sin (Real.pi * x)) =
      -Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) ^ 2 +
        Real.cos (advectionPhaseCase2 x) * (Real.pi * Real.sin (Real.pi * x)) := by ring
  rw [hval] at hprod
  exact hprod

private lemma iteratedDeriv_two_advectionInitCase2 (x : ℝ) :
    iteratedDeriv 2 advectionInitCase2 x =
      -Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) ^ 2 +
        Real.cos (advectionPhaseCase2 x) * (Real.pi * Real.sin (Real.pi * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_advectionInitCase2 x).deriv

private lemma hasDerivAt_iteratedDeriv_two_advectionInitCase2 (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 advectionInitCase2)
      (-(Real.cos (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) ^ 3) -
        3 * Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) *
          (Real.pi * Real.sin (Real.pi * x)) +
        Real.cos (advectionPhaseCase2 x) * (Real.pi ^ 2 * Real.cos (Real.pi * x))) x := by
  have hfun : iteratedDeriv 2 advectionInitCase2 = fun y ↦
      -Real.sin (advectionPhaseCase2 y) * (Real.pi - Real.cos (Real.pi * y)) ^ 2 +
        Real.cos (advectionPhaseCase2 y) * (Real.pi * Real.sin (Real.pi * y)) :=
    funext iteratedDeriv_two_advectionInitCase2
  rw [hfun]
  have hg := hasDerivAt_advectionPhaseCase2 x
  have hgp := hasDerivAt_phasePrimeCase2 x
  have h1 : HasDerivAt (fun y ↦ -Real.sin (advectionPhaseCase2 y))
      (-(Real.cos (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)))) x :=
    ((Real.hasDerivAt_sin (advectionPhaseCase2 x)).comp x hg).neg
  have h2 : HasDerivAt (fun y ↦ (Real.pi - Real.cos (Real.pi * y)) ^ 2)
      ((2 : ℕ) * (Real.pi - Real.cos (Real.pi * x)) ^ (2 - 1) *
        (Real.pi * Real.sin (Real.pi * x))) x :=
    hgp.pow 2
  have h3 : HasDerivAt (fun y ↦ Real.cos (advectionPhaseCase2 y))
      (-Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x))) x :=
    (Real.hasDerivAt_cos (advectionPhaseCase2 x)).comp x hg
  have h4 : HasDerivAt (fun y ↦ Real.pi * Real.sin (Real.pi * y))
      (Real.pi * (Real.cos (Real.pi * x) * Real.pi)) x :=
    (hasDerivAt_sin_pi_mul x).const_mul Real.pi
  have htot := (h1.mul h2).add (h3.mul h4)
  have hval :
      -(Real.cos (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x))) *
          (Real.pi - Real.cos (Real.pi * x)) ^ 2 +
        -Real.sin (advectionPhaseCase2 x) *
          ((2 : ℕ) * (Real.pi - Real.cos (Real.pi * x)) ^ (2 - 1) *
            (Real.pi * Real.sin (Real.pi * x))) +
        (-Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) *
            (Real.pi * Real.sin (Real.pi * x)) +
          Real.cos (advectionPhaseCase2 x) * (Real.pi * (Real.cos (Real.pi * x) * Real.pi))) =
      -(Real.cos (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) ^ 3) -
        3 * Real.sin (advectionPhaseCase2 x) * (Real.pi - Real.cos (Real.pi * x)) *
          (Real.pi * Real.sin (Real.pi * x)) +
        Real.cos (advectionPhaseCase2 x) * (Real.pi ^ 2 * Real.cos (Real.pi * x)) := by
    norm_num
    ring
  rw [hval] at htot
  exact htot

/-- The Case 2 initial profile possesses a genuine first-order critical point `x₀ ∈ [-1, 1]`
where `u₀'(x₀) = 0`, `u₀''(x₀) ≠ 0`, and `u₀'''(x₀) ≠ 0`. -/
theorem exists_firstOrderCriticalPoint_advectionInitCase2 :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1,
      deriv advectionInitCase2 x₀ = 0 ∧
      iteratedDeriv 2 advectionInitCase2 x₀ ≠ 0 ∧
      iteratedDeriv 3 advectionInitCase2 x₀ ≠ 0 := by
  have hcont : ContinuousOn advectionPhaseCase2 (Set.Icc (0 : ℝ) 1) := by
    intro y _
    exact (hasDerivAt_advectionPhaseCase2 y).continuousAt.continuousWithinAt
  have h0 : advectionPhaseCase2 0 = 0 := by
    simp [advectionPhaseCase2_apply]
  have h1 : advectionPhaseCase2 1 = Real.pi := by
    simp [advectionPhaseCase2_apply]
  have hmem : Real.pi / 2 ∈ Set.Ioo (advectionPhaseCase2 0) (advectionPhaseCase2 1) := by
    rw [h0, h1]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨x₀, hx₀_Ioo, hx₀_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hx₀_Icc : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx₀_Ioo.1], le_of_lt hx₀_Ioo.2⟩
  have hgp_pos : 0 < Real.pi - Real.cos (Real.pi * x₀) := by
    have hcos : Real.cos (Real.pi * x₀) ≤ 1 := Real.cos_le_one _
    linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin (Real.pi * x₀) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos hx₀_Ioo.1
    · nlinarith [hx₀_Ioo.2, Real.pi_pos]
  refine ⟨x₀, hx₀_Icc, ?_, ?_, ?_⟩
  · rw [deriv_advectionInitCase2, hx₀_eq, Real.cos_pi_div_two, zero_mul]
  · rw [iteratedDeriv_two_advectionInitCase2, hx₀_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    nlinarith [sq_pos_of_pos hgp_pos]
  · rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_advectionInitCase2 x₀).deriv,
      hx₀_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hprod : 0 < Real.pi * Real.sin (Real.pi * x₀) := mul_pos Real.pi_pos hsin_pos
    nlinarith [mul_pos hgp_pos hprod]

/-- Section 3.4 initial profile `u₀(x) = sin³(π x)` with a second-order critical point at `0`. -/
noncomputable def advectionInitSinCube (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x)) ^ 3

lemma advectionInitSinCube_def (x : ℝ) :
    advectionInitSinCube x = (Real.sin (Real.pi * x)) ^ 3 := rfl

@[simp, grind =]
lemma advectionInitSinCube_apply (x : ℝ) :
    advectionInitSinCube x = (Real.sin (Real.pi * x)) ^ 3 := rfl

/-- The Section 3.4 initial condition `sin³(π x)` is infinitely differentiable. -/
theorem contDiff_advectionInitSinCube : ContDiff ℝ ⊤ advectionInitSinCube := by
  unfold advectionInitSinCube
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 3

private lemma hasDerivAt_advectionInitSinCube (x : ℝ) :
    HasDerivAt advectionInitSinCube
      (3 * Real.pi * (Real.sin (Real.pi * x)) ^ 2 * Real.cos (Real.pi * x)) x := by
  have h := (hasDerivAt_sin_pi_mul x).pow 3
  have hval :
      (3 : ℕ) * Real.sin (Real.pi * x) ^ (3 - 1) * (Real.cos (Real.pi * x) * Real.pi) =
        3 * Real.pi * Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) := by
    norm_num
    ring
  rw [hval] at h
  exact h

private lemma deriv_advectionInitSinCube (x : ℝ) :
    deriv advectionInitSinCube x =
      3 * Real.pi * (Real.sin (Real.pi * x)) ^ 2 * Real.cos (Real.pi * x) :=
  (hasDerivAt_advectionInitSinCube x).deriv

private lemma hasDerivAt_deriv_advectionInitSinCube (x : ℝ) :
    HasDerivAt (deriv advectionInitSinCube)
      (6 * Real.pi ^ 2 * Real.sin (Real.pi * x) * (Real.cos (Real.pi * x)) ^ 2 -
        3 * Real.pi ^ 2 * (Real.sin (Real.pi * x)) ^ 3) x := by
  have hfun : deriv advectionInitSinCube =
      fun y ↦ 3 * Real.pi * (Real.sin (Real.pi * y)) ^ 2 * Real.cos (Real.pi * y) :=
    funext deriv_advectionInitSinCube
  rw [hfun]
  have h1 : HasDerivAt (fun y ↦ 3 * Real.pi * (Real.sin (Real.pi * y)) ^ 2)
      (3 * Real.pi * ((2 : ℕ) * Real.sin (Real.pi * x) ^ (2 - 1) *
        (Real.cos (Real.pi * x) * Real.pi))) x :=
    ((hasDerivAt_sin_pi_mul x).pow 2).const_mul (3 * Real.pi)
  have htot := h1.mul (hasDerivAt_cos_pi_mul x)
  have hval :
      3 * Real.pi * ((2 : ℕ) * Real.sin (Real.pi * x) ^ (2 - 1) *
          (Real.cos (Real.pi * x) * Real.pi)) * Real.cos (Real.pi * x) +
        3 * Real.pi * Real.sin (Real.pi * x) ^ 2 * (-Real.sin (Real.pi * x) * Real.pi) =
      6 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) ^ 2 -
        3 * Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 3 := by
    norm_num
    ring
  rw [hval] at htot
  exact htot

private lemma iteratedDeriv_two_advectionInitSinCube (x : ℝ) :
    iteratedDeriv 2 advectionInitSinCube x =
      6 * Real.pi ^ 2 * Real.sin (Real.pi * x) * (Real.cos (Real.pi * x)) ^ 2 -
        3 * Real.pi ^ 2 * (Real.sin (Real.pi * x)) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_advectionInitSinCube x).deriv

private lemma hasDerivAt_iteratedDeriv_two_advectionInitSinCube (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 advectionInitSinCube)
      (6 * Real.pi ^ 3 * (Real.cos (Real.pi * x)) ^ 3 -
        21 * Real.pi ^ 3 * (Real.sin (Real.pi * x)) ^ 2 * Real.cos (Real.pi * x)) x := by
  have hfun : iteratedDeriv 2 advectionInitSinCube = fun y ↦
      6 * Real.pi ^ 2 * Real.sin (Real.pi * y) * (Real.cos (Real.pi * y)) ^ 2 -
        3 * Real.pi ^ 2 * (Real.sin (Real.pi * y)) ^ 3 :=
    funext iteratedDeriv_two_advectionInitSinCube
  rw [hfun]
  have hcos2 : HasDerivAt (fun y ↦ (Real.cos (Real.pi * y)) ^ 2)
      ((2 : ℕ) * Real.cos (Real.pi * x) ^ (2 - 1) * (-Real.sin (Real.pi * x) * Real.pi)) x :=
    (hasDerivAt_cos_pi_mul x).pow 2
  have h1 := ((hasDerivAt_sin_pi_mul x).const_mul (6 * Real.pi ^ 2)).mul hcos2
  have h2 : HasDerivAt (fun y ↦ 3 * Real.pi ^ 2 * (Real.sin (Real.pi * y)) ^ 3)
      (3 * Real.pi ^ 2 * ((3 : ℕ) * Real.sin (Real.pi * x) ^ (3 - 1) *
        (Real.cos (Real.pi * x) * Real.pi))) x :=
    ((hasDerivAt_sin_pi_mul x).pow 3).const_mul (3 * Real.pi ^ 2)
  have htot := h1.sub h2
  have hval :
      6 * Real.pi ^ 2 * (Real.cos (Real.pi * x) * Real.pi) * Real.cos (Real.pi * x) ^ 2 +
        6 * Real.pi ^ 2 * Real.sin (Real.pi * x) *
          ((2 : ℕ) * Real.cos (Real.pi * x) ^ (2 - 1) * (-Real.sin (Real.pi * x) * Real.pi)) -
        3 * Real.pi ^ 2 * ((3 : ℕ) * Real.sin (Real.pi * x) ^ (3 - 1) *
          (Real.cos (Real.pi * x) * Real.pi)) =
      6 * Real.pi ^ 3 * Real.cos (Real.pi * x) ^ 3 -
        21 * Real.pi ^ 3 * Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) := by
    norm_num
    ring
  rw [hval] at htot
  exact htot

/-- The first derivative of `sin³(π x)` vanishes at `x = 0`. -/
@[simp]
theorem deriv_advectionInitSinCube_zero :
    deriv advectionInitSinCube 0 = 0 := by
  simp [deriv_advectionInitSinCube]

/-- The second derivative of `sin³(π x)` vanishes at `x = 0`. -/
@[simp]
theorem iteratedDeriv_two_advectionInitSinCube_zero :
    iteratedDeriv 2 advectionInitSinCube 0 = 0 := by
  simp [iteratedDeriv_two_advectionInitSinCube]

/-- The third derivative of `sin³(π x)` at `x = 0` equals `6 π³`. -/
@[simp]
theorem iteratedDeriv_three_advectionInitSinCube_zero :
    iteratedDeriv 3 advectionInitSinCube 0 = 6 * Real.pi ^ 3 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_advectionInitSinCube 0).deriv]
  simp

/-- The third derivative of `sin³(π x)` at `x = 0` is nonzero, confirming a genuine
second-order critical point at `0`. -/
theorem iteratedDeriv_three_advectionInitSinCube_zero_ne_zero :
    iteratedDeriv 3 advectionInitSinCube 0 ≠ 0 := by
  rw [iteratedDeriv_three_advectionInitSinCube_zero]
  positivity

/-- Section 3.3 discontinuous benchmark function with a unit jump at `x = 1 / 2` and a
first-order critical point at `x = 0`. -/
noncomputable def discontinuousTestFn (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then x ^ 3 + Real.cos x else x ^ 3 + Real.cos x + 1

lemma discontinuousTestFn_def (x : ℝ) :
    discontinuousTestFn x =
      if x ≤ 1 / 2 then x ^ 3 + Real.cos x else x ^ 3 + Real.cos x + 1 := rfl

lemma discontinuousTestFn_of_le {x : ℝ} (hx : x ≤ 1 / 2) :
    discontinuousTestFn x = x ^ 3 + Real.cos x := by
  rw [discontinuousTestFn_def]
  split_ifs
  rfl

lemma discontinuousTestFn_of_gt {x : ℝ} (hx : 1 / 2 < x) :
    discontinuousTestFn x = x ^ 3 + Real.cos x + 1 := by
  rw [discontinuousTestFn_def]
  split_ifs with h
  · exact absurd h (not_le.mpr hx)
  · rfl

/-- The discontinuous benchmark function satisfies `f'(0) = 0`. -/
@[simp]
theorem deriv_discontinuousTestFn_zero :
    deriv discontinuousTestFn 0 = 0 := by
  have heq : discontinuousTestFn =ᶠ[𝓝 (0 : ℝ)] fun x ↦ x ^ 3 + Real.cos x := by
    filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact discontinuousTestFn_of_le (le_of_lt hx)
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 + Real.cos x)
      ((3 : ℕ) * (0 : ℝ) ^ (3 - 1) + -Real.sin 0) 0 :=
    (hasDerivAt_pow 3 (0 : ℝ)).add (Real.hasDerivAt_cos 0)
  rw [h1.deriv]
  simp

/-- Left-hand limit of the Section 3.3 benchmark function at `x = 1 / 2`. -/
theorem tendsto_discontinuousTestFn_left :
    Tendsto discontinuousTestFn (𝓝[≤] (1 / 2 : ℝ))
      (𝓝 ((1 / 2 : ℝ) ^ 3 + Real.cos (1 / 2))) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 3 + Real.cos x) :=
    (continuous_pow 3).add Real.continuous_cos
  refine (hcont.tendsto (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (discontinuousTestFn_of_le hx).symm

/-- Right-hand limit of the Section 3.3 benchmark function at `x = 1 / 2`. -/
theorem tendsto_discontinuousTestFn_right :
    Tendsto discontinuousTestFn (𝓝[>] (1 / 2 : ℝ))
      (𝓝 ((1 / 2 : ℝ) ^ 3 + Real.cos (1 / 2) + 1)) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 3 + Real.cos x + 1) :=
    ((continuous_pow 3).add Real.continuous_cos).add continuous_const
  refine (hcont.tendsto (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (discontinuousTestFn_of_gt hx).symm

/-- Section 4.1 initial profile `u₀(x) = -sin(π x) - x³ / 2 + 1_{[0, 1]}(x)` used to test the
distribution of nonlinear weights across a jump at `x = 0`. -/
noncomputable def nonlinearWeightTestInit (x : ℝ) : ℝ :=
  if x < 0 then -Real.sin (Real.pi * x) - (1 / 2) * x ^ 3
  else -Real.sin (Real.pi * x) - (1 / 2) * x ^ 3 + 1

lemma nonlinearWeightTestInit_def (x : ℝ) :
    nonlinearWeightTestInit x =
      if x < 0 then -Real.sin (Real.pi * x) - (1 / 2) * x ^ 3
      else -Real.sin (Real.pi * x) - (1 / 2) * x ^ 3 + 1 := rfl

@[simp, grind =]
lemma nonlinearWeightTestInit_of_lt {x : ℝ} (hx : x < 0) :
    nonlinearWeightTestInit x = -Real.sin (Real.pi * x) - (1 / 2) * x ^ 3 := by
  rw [nonlinearWeightTestInit_def]
  split_ifs
  rfl

@[simp, grind =]
lemma nonlinearWeightTestInit_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    nonlinearWeightTestInit x = -Real.sin (Real.pi * x) - (1 / 2) * x ^ 3 + 1 := by
  rw [nonlinearWeightTestInit_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hx)
  · rfl

/-- Gaussian kernel `G(x, z) = exp(-β (x - z)²)` from the Section 4.2 linear advection test,
where `β = log(2) / (36 δ²)`. -/
noncomputable def gaussianKernel (δ x z : ℝ) : ℝ :=
  Real.exp (-(Real.log 2 / (36 * δ ^ 2)) * (x - z) ^ 2)

lemma gaussianKernel_def (δ x z : ℝ) :
    gaussianKernel δ x z = Real.exp (-(Real.log 2 / (36 * δ ^ 2)) * (x - z) ^ 2) := rfl

@[simp, grind =]
lemma gaussianKernel_apply (δ x z : ℝ) :
    gaussianKernel δ x z = Real.exp (-(Real.log 2 / (36 * δ ^ 2)) * (x - z) ^ 2) := rfl

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos (δ x z : ℝ) : 0 < gaussianKernel δ x z :=
  Real.exp_pos _

/-- Section 4.2 Gaussian-plus-square-wave initial condition on `[-1, 1]` with `z = -7 / 10`
and parameter `δ`. -/
noncomputable def gaussianSquareInit (δ x : ℝ) : ℝ :=
  if -(4 / 5 : ℝ) < x ∧ x < 1 / 5 then
    (1 / 6 : ℝ) * (gaussianKernel δ x (-(7 / 10) - δ) + gaussianKernel δ x (-(7 / 10)) +
      4 * gaussianKernel δ x (-(7 / 10) + δ))
  else if (1 / 5 : ℝ) ≤ x ∧ x ≤ 4 / 5 then 1
  else 0

lemma gaussianSquareInit_def (δ x : ℝ) :
    gaussianSquareInit δ x =
      if -(4 / 5 : ℝ) < x ∧ x < 1 / 5 then
        (1 / 6 : ℝ) * (gaussianKernel δ x (-(7 / 10) - δ) + gaussianKernel δ x (-(7 / 10)) +
          4 * gaussianKernel δ x (-(7 / 10) + δ))
      else if (1 / 5 : ℝ) ≤ x ∧ x ≤ 4 / 5 then 1
      else 0 := rfl

/-! ### Section 4.3: One-Dimensional Compressible Euler Equations -/

/-- Pressure `p = (γ - 1) (E - m² / (2 ρ))` for a 1D ideal polytropic gas with conserved state
`U = (ρ, m, E)` and ratio of specific heats `γ`. -/
noncomputable def euler1DPressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (U 2 - (U 1) ^ 2 / (2 * U 0))

lemma euler1DPressure_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U = (γ - 1) * (U 2 - (U 1) ^ 2 / (2 * U 0)) := rfl

@[simp, grind =]
lemma euler1DPressure_apply (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U = (γ - 1) * (U 2 - (U 1) ^ 2 / (2 * U 0)) := rfl

/-- Total energy `E = p / (γ - 1) + (1 / 2) ρ u²` for a 1D ideal polytropic gas. -/
noncomputable def euler1DEnergy (γ ρ u p : ℝ) : ℝ :=
  p / (γ - 1) + (1 / 2) * ρ * u ^ 2

lemma euler1DEnergy_def (γ ρ u p : ℝ) :
    euler1DEnergy γ ρ u p = p / (γ - 1) + (1 / 2) * ρ * u ^ 2 := rfl

@[simp, grind =]
lemma euler1DEnergy_apply (γ ρ u p : ℝ) :
    euler1DEnergy γ ρ u p = p / (γ - 1) + (1 / 2) * ρ * u ^ 2 := rfl

/-- Conserved state vector `U = (ρ, ρ u, E)` from primitive variables `(ρ, u, p)`. -/
noncomputable def euler1DConsState (γ ρ u p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * u, euler1DEnergy γ ρ u p]

lemma euler1DConsState_def (γ ρ u p : ℝ) :
    euler1DConsState γ ρ u p = ![ρ, ρ * u, euler1DEnergy γ ρ u p] := rfl

@[simp, grind =]
lemma euler1DConsState_zero (γ ρ u p : ℝ) : euler1DConsState γ ρ u p 0 = ρ := rfl

@[simp, grind =]
lemma euler1DConsState_one (γ ρ u p : ℝ) : euler1DConsState γ ρ u p 1 = ρ * u := rfl

@[simp, grind =]
lemma euler1DConsState_two (γ ρ u p : ℝ) :
    euler1DConsState γ ρ u p 2 = euler1DEnergy γ ρ u p := rfl

/-- Conservative physical flux `F(U) = (m, m² / ρ + p, (m / ρ) (E + p))` for the 1D Euler
equations. -/
noncomputable def euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, (U 1) ^ 2 / U 0 + euler1DPressure γ U,
    (U 1 / U 0) * (U 2 + euler1DPressure γ U)]

lemma euler1DFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U =
      ![U 1, (U 1) ^ 2 / U 0 + euler1DPressure γ U,
        (U 1 / U 0) * (U 2 + euler1DPressure γ U)] := rfl

@[simp, grind =]
lemma euler1DFlux_zero (γ : ℝ) (U : Fin 3 → ℝ) : euler1DFlux γ U 0 = U 1 := rfl

@[simp, grind =]
lemma euler1DFlux_one (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 1 = (U 1) ^ 2 / U 0 + euler1DPressure γ U := rfl

@[simp, grind =]
lemma euler1DFlux_two (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U 2 = (U 1 / U 0) * (U 2 + euler1DPressure γ U) := rfl

/-- Evaluating the polytropic pressure on `euler1DConsState γ ρ u p` recovers `p`. -/
theorem euler1DPressure_euler1DConsState {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DPressure γ (euler1DConsState γ ρ u p) = p := by
  simp only [euler1DPressure_apply, euler1DConsState_zero, euler1DConsState_one,
    euler1DConsState_two, euler1DEnergy_apply]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  field_simp [hγ1, h2ρ]
  ring

/-- Evaluating the 1D conservative Euler flux on primitive variables `(ρ, u, p)` gives
`(ρ u, ρ u² + p, u (E + p))`. -/
theorem euler1DFlux_euler1DConsState {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DFlux γ (euler1DConsState γ ρ u p) =
      ![ρ * u, ρ * u ^ 2 + p, u * (euler1DEnergy γ ρ u p + p)] := by
  ext i
  fin_cases i
  · simp
  · change euler1DFlux γ (euler1DConsState γ ρ u p) 1 =
      ![ρ * u, ρ * u ^ 2 + p, u * (euler1DEnergy γ ρ u p + p)] 1
    rw [euler1DFlux_one, euler1DConsState_one, euler1DConsState_zero,
      euler1DPressure_euler1DConsState hγ hρ]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hρ]
  · change euler1DFlux γ (euler1DConsState γ ρ u p) 2 =
      ![ρ * u, ρ * u ^ 2 + p, u * (euler1DEnergy γ ρ u p + p)] 2
    rw [euler1DFlux_two, euler1DConsState_one, euler1DConsState_zero,
      euler1DConsState_two, euler1DPressure_euler1DConsState hγ hρ]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hρ]

/-- Exact flux Jacobian matrix `A(U) = ∂F/∂U` of the 1D compressible Euler equations, written in
terms of velocity `u = U 1 / U 0` and total specific enthalpy `H = (U 2 + p) / U 0`. -/
noncomputable def euler1DJacobian (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / U 0
  let H := (U 2 + euler1DPressure γ U) / U 0
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => ((γ - 3) / 2) * u ^ 2
    | 1, 1 => (3 - γ) * u
    | 1, 2 => γ - 1
    | 2, 0 => u * (((γ - 1) / 2) * u ^ 2 - H)
    | 2, 1 => H - (γ - 1) * u ^ 2
    | 2, 2 => γ * u

lemma euler1DJacobian_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U =
      let u := U 1 / U 0
      let H := (U 2 + euler1DPressure γ U) / U 0
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => ((γ - 3) / 2) * u ^ 2
        | 1, 1 => (3 - γ) * u
        | 1, 2 => γ - 1
        | 2, 0 => u * (((γ - 1) / 2) * u ^ 2 - H)
        | 2, 1 => H - (γ - 1) * u ^ 2
        | 2, 2 => γ * u := rfl

@[simp, grind =] lemma euler1DJacobian_00 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 0 0 = 0 := rfl

@[simp, grind =] lemma euler1DJacobian_01 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 0 1 = 1 := rfl

@[simp, grind =] lemma euler1DJacobian_02 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 0 2 = 0 := rfl

@[simp, grind =] lemma euler1DJacobian_10 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 1 0 = ((γ - 3) / 2) * (U 1 / U 0) ^ 2 := rfl

@[simp, grind =] lemma euler1DJacobian_11 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 1 1 = (3 - γ) * (U 1 / U 0) := rfl

@[simp, grind =] lemma euler1DJacobian_12 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 1 2 = γ - 1 := rfl

@[simp, grind =] lemma euler1DJacobian_20 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 2 0 =
      (U 1 / U 0) * (((γ - 1) / 2) * (U 1 / U 0) ^ 2 -
        (U 2 + euler1DPressure γ U) / U 0) := rfl

@[simp, grind =] lemma euler1DJacobian_21 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 2 1 =
      (U 2 + euler1DPressure γ U) / U 0 - (γ - 1) * (U 1 / U 0) ^ 2 := rfl

@[simp, grind =] lemma euler1DJacobian_22 (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DJacobian γ U 2 2 = γ * (U 1 / U 0) := rfl

private lemma hasFDerivAt_proj (i : Fin 3) (U : Fin 3 → ℝ) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_inv_proj0 {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 0)⁻¹)
      ((-((U 0) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) U := by
  have h := (hasFDerivAt_inv hρ).comp U (hasFDerivAt_proj 0 U)
  refine h.congr_fderiv ?_
  ext d
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The 1D compressible Euler flux `euler1DFlux γ` is Fréchet differentiable at any conserved
state with nonzero density `U 0 ≠ 0`, with exact Jacobian `euler1DJacobian γ U`. -/
theorem hasFDerivAt_euler1DFlux {γ : ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (euler1DFlux γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (euler1DJacobian γ U))) U := by
  have hp1 := hasFDerivAt_proj 1 U
  have hp2 := hasFDerivAt_proj 2 U
  have hinv := hasFDerivAt_inv_proj0 hρ
  have hsq1 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 1) ^ 2)
      ((2 * U 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) U := by
    have h := hp1.pow 2
    refine h.congr_fderiv ?_
    ext d
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
  have hmom : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 1) ^ 2 / V 0)
      ((U 1) ^ 2 • ((-((U 0) ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
        (U 0)⁻¹ • ((2 * U 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1)) U := by
    have hfun : (fun V : Fin 3 → ℝ ↦ (V 1) ^ 2 / V 0) =
        fun V ↦ (V 1) ^ 2 * (V 0)⁻¹ := by
      ext V
      exact div_eq_mul_inv _ _
    rw [hfun]
    exact hsq1.mul hinv
  have hkin : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 1) ^ 2 / (2 * V 0))
      ((1 / 2 : ℝ) • ((U 1) ^ 2 • ((-((U 0) ^ 2)⁻¹) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
          (U 0)⁻¹ • ((2 * U 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1))) U := by
    have hfun : (fun V : Fin 3 → ℝ ↦ (V 1) ^ 2 / (2 * V 0)) =
        fun V ↦ (1 / 2 : ℝ) * ((V 1) ^ 2 / V 0) := by
      ext V
      ring
    rw [hfun]
    exact hmom.const_mul (1 / 2 : ℝ)
  have hp : HasFDerivAt (euler1DPressure γ)
      ((γ - 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
        (1 / 2 : ℝ) • ((U 1) ^ 2 • ((-((U 0) ^ 2)⁻¹) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
            (U 0)⁻¹ • ((2 * U 1) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1)))) U := by
    have hfun : euler1DPressure γ =
        fun V : Fin 3 → ℝ ↦ (γ - 1) * (V 2 - (V 1) ^ 2 / (2 * V 0)) := rfl
    rw [hfun]
    exact (hp2.sub hkin).const_mul (γ - 1)
  have hu : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 1 / V 0)
      (U 1 • ((-((U 0) ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
        (U 0)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) U := by
    have hfun : (fun V : Fin 3 → ℝ ↦ V 1 / V 0) = fun V ↦ V 1 * (V 0)⁻¹ := by
      ext V
      exact div_eq_mul_inv _ _
    rw [hfun]
    exact hp1.mul hinv
  have hf0 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ euler1DFlux γ V 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (euler1DJacobian γ U)))) U := by
    refine hp1.congr_fderiv ?_
    ext d
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hf1 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ euler1DFlux γ V 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (euler1DJacobian γ U)))) U := by
    refine (hmom.add hp).congr_fderiv ?_
    ext d
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, euler1DJacobian_10, euler1DJacobian_11, euler1DJacobian_12, smul_eq_mul]
    field_simp [hρ]
    ring
  have hf2 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ euler1DFlux γ V 2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (euler1DJacobian γ U)))) U := by
    refine (hu.mul (hp2.add hp)).congr_fderiv ?_
    ext d
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, euler1DJacobian_20, euler1DJacobian_21, euler1DJacobian_22,
      euler1DPressure_apply, smul_eq_mul]
    field_simp [hρ]
    ring
  have hpi : HasFDerivAt (fun V : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ euler1DFlux γ V i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (euler1DJacobian γ U)))) U := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  refine hpi.congr_fderiv ?_
  ext d i
  simp

/-- Squared acoustic speed `c² = γ p / ρ` for the 1D ideal polytropic Euler equations. -/
noncomputable def euler1DSoundSpeedSq (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  γ * euler1DPressure γ U / U 0

lemma euler1DSoundSpeedSq_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeedSq γ U = γ * euler1DPressure γ U / U 0 := rfl

@[simp, grind =]
lemma euler1DSoundSpeedSq_apply (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeedSq γ U = γ * euler1DPressure γ U / U 0 := rfl

/-- Acoustic speed `c = √(γ p / ρ)` for the 1D ideal polytropic Euler equations. -/
noncomputable def euler1DSoundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (euler1DSoundSpeedSq γ U)

lemma euler1DSoundSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeed γ U = Real.sqrt (euler1DSoundSpeedSq γ U) := rfl

@[simp, grind =]
lemma euler1DSoundSpeed_apply (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeed γ U = Real.sqrt (euler1DSoundSpeedSq γ U) := rfl

/-- Thermodynamic identity `(γ - 1) (H - u² / 2) = c²` relating total specific enthalpy `H`,
velocity `u`, and squared sound speed `c²`. -/
theorem euler1D_enthalpy_soundSpeedSq {γ : ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    (γ - 1) * ((U 2 + euler1DPressure γ U) / U 0 - (1 / 2) * (U 1 / U 0) ^ 2) =
      euler1DSoundSpeedSq γ U := by
  simp only [euler1DSoundSpeedSq_apply, euler1DPressure_apply]
  field_simp [hρ]
  ring

/-- Exact characteristic polynomial of the 1D compressible Euler flux Jacobian:
`charpoly A(U) = (X - u) ((X - u)² - c²)`. -/
theorem charpoly_euler1DJacobian {γ : ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    (euler1DJacobian γ U).charpoly =
      (Polynomial.X - Polynomial.C (U 1 / U 0)) *
        ((Polynomial.X - Polynomial.C (U 1 / U 0)) ^ 2 -
          Polynomial.C (euler1DSoundSpeedSq γ U)) := by
  have hident :
      (γ - 1) * ((U 2 + euler1DPressure γ U) / U 0 - (1 / 2) * (U 1 / U 0) ^ 2) =
        euler1DSoundSpeedSq γ U := euler1D_enthalpy_soundSpeedSq hρ
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    euler1DJacobian_00, euler1DJacobian_01, euler1DJacobian_02,
    euler1DJacobian_10, euler1DJacobian_11, euler1DJacobian_12,
    euler1DJacobian_20, euler1DJacobian_21, euler1DJacobian_22]
  set u : ℝ := U 1 / U 0
  set H : ℝ := (U 2 + euler1DPressure γ U) / U 0
  have hc : euler1DSoundSpeedSq γ U = (γ - 1) * (H - (1 / 2) * u ^ 2) := hident.symm
  rw [hc]
  simp only [div_eq_mul_inv, map_zero, map_one, map_mul, map_sub, map_pow, map_ofNat]
  have h2 : Polynomial.C ((2 : ℝ)⁻¹) * (2 : Polynomial ℝ) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  linear_combination
    (Polynomial.X * Polynomial.C u ^ 2 * 2 - Polynomial.C u ^ 3 -
      Polynomial.X * Polynomial.C γ * Polynomial.C u ^ 2) * h2

/-- Factored characteristic polynomial of the 1D Euler flux Jacobian when `0 ≤ c²`, displaying
the three real eigenvalues `u - c`, `u`, `u + c`. -/
theorem charpoly_euler1DJacobian_eq_mul {γ : ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hc : 0 ≤ euler1DSoundSpeedSq γ U) :
    (euler1DJacobian γ U).charpoly =
      (Polynomial.X - Polynomial.C (U 1 / U 0 - euler1DSoundSpeed γ U)) *
        (Polynomial.X - Polynomial.C (U 1 / U 0)) *
        (Polynomial.X - Polynomial.C (U 1 / U 0 + euler1DSoundSpeed γ U)) := by
  rw [charpoly_euler1DJacobian hρ]
  have hsq : (euler1DSoundSpeed γ U) ^ 2 = euler1DSoundSpeedSq γ U := by
    simpa [euler1DSoundSpeed_apply] using Real.sq_sqrt hc
  rw [← hsq]
  simp only [map_sub, map_add, map_pow]
  ring

/-- First right eigenvector `r₁ = (1, u - c, H - u c)` associated with eigenvalue `u - c`. -/
noncomputable def euler1DRightEigvec₁ (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1, U 1 / U 0 - euler1DSoundSpeed γ U,
    (U 2 + euler1DPressure γ U) / U 0 - (U 1 / U 0) * euler1DSoundSpeed γ U]

lemma euler1DRightEigvec₁_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DRightEigvec₁ γ U =
      ![1, U 1 / U 0 - euler1DSoundSpeed γ U,
        (U 2 + euler1DPressure γ U) / U 0 - (U 1 / U 0) * euler1DSoundSpeed γ U] := rfl

/-- Second right eigenvector `r₂ = (1, u, u² / 2)` associated with eigenvalue `u`. -/
noncomputable def euler1DRightEigvec₂ (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1, U 1 / U 0, (1 / 2) * (U 1 / U 0) ^ 2]

@[simp, grind =]
lemma euler1DRightEigvec₂_zero (U : Fin 3 → ℝ) : euler1DRightEigvec₂ U 0 = 1 := rfl

@[simp, grind =]
lemma euler1DRightEigvec₂_one (U : Fin 3 → ℝ) : euler1DRightEigvec₂ U 1 = U 1 / U 0 := rfl

@[simp, grind =]
lemma euler1DRightEigvec₂_two (U : Fin 3 → ℝ) :
    euler1DRightEigvec₂ U 2 = (1 / 2) * (U 1 / U 0) ^ 2 := rfl

/-- Third right eigenvector `r₃ = (1, u + c, H + u c)` associated with eigenvalue `u + c`. -/
noncomputable def euler1DRightEigvec₃ (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1, U 1 / U 0 + euler1DSoundSpeed γ U,
    (U 2 + euler1DPressure γ U) / U 0 + (U 1 / U 0) * euler1DSoundSpeed γ U]

lemma euler1DRightEigvec₃_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DRightEigvec₃ γ U =
      ![1, U 1 / U 0 + euler1DSoundSpeed γ U,
        (U 2 + euler1DPressure γ U) / U 0 + (U 1 / U 0) * euler1DSoundSpeed γ U] := rfl

/-- `r₁` is an exact right eigenvector of the 1D Euler Jacobian with eigenvalue `u - c`. -/
theorem euler1DJacobian_mulVec_rightEigvec₁ {γ : ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hc : 0 ≤ euler1DSoundSpeedSq γ U) :
    (euler1DJacobian γ U).mulVec (euler1DRightEigvec₁ γ U) =
      (U 1 / U 0 - euler1DSoundSpeed γ U) • euler1DRightEigvec₁ γ U := by
  have hsq : (euler1DSoundSpeed γ U) ^ 2 = euler1DSoundSpeedSq γ U := by
    simpa [euler1DSoundSpeed_apply] using Real.sq_sqrt hc
  have hident := euler1D_enthalpy_soundSpeedSq (γ := γ) hρ
  ext i
  fin_cases i
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₁ γ U) 0 =
      ((U 1 / U 0 - euler1DSoundSpeed γ U) • euler1DRightEigvec₁ γ U) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₁_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, euler1DJacobian_00, euler1DJacobian_01,
      euler1DJacobian_02]
    ring
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₁ γ U) 1 =
      ((U 1 / U 0 - euler1DSoundSpeed γ U) • euler1DRightEigvec₁ γ U) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₁_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, euler1DJacobian_10, euler1DJacobian_11,
      euler1DJacobian_12]
    linear_combination hident - hsq
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₁ γ U) 2 =
      ((U 1 / U 0 - euler1DSoundSpeed γ U) • euler1DRightEigvec₁ γ U) 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₁_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, euler1DJacobian_20, euler1DJacobian_21,
      euler1DJacobian_22]
    linear_combination (U 1 / U 0) * (hident - hsq)

/-- `r₂` is an exact right eigenvector of the 1D Euler Jacobian with eigenvalue `u`. -/
theorem euler1DJacobian_mulVec_rightEigvec₂ (γ : ℝ) (U : Fin 3 → ℝ) :
    (euler1DJacobian γ U).mulVec (euler1DRightEigvec₂ U) =
      (U 1 / U 0) • euler1DRightEigvec₂ U := by
  ext i
  fin_cases i
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₂ U) 0 =
      ((U 1 / U 0) • euler1DRightEigvec₂ U) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₂_zero, euler1DRightEigvec₂_one, euler1DRightEigvec₂_two,
      euler1DJacobian_00, euler1DJacobian_01, euler1DJacobian_02]
    ring
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₂ U) 1 =
      ((U 1 / U 0) • euler1DRightEigvec₂ U) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₂_zero, euler1DRightEigvec₂_one, euler1DRightEigvec₂_two,
      euler1DJacobian_10, euler1DJacobian_11, euler1DJacobian_12]
    ring
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₂ U) 2 =
      ((U 1 / U 0) • euler1DRightEigvec₂ U) 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₂_zero, euler1DRightEigvec₂_one, euler1DRightEigvec₂_two,
      euler1DJacobian_20, euler1DJacobian_21, euler1DJacobian_22]
    ring

/-- `r₃` is an exact right eigenvector of the 1D Euler Jacobian with eigenvalue `u + c`. -/
theorem euler1DJacobian_mulVec_rightEigvec₃ {γ : ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hc : 0 ≤ euler1DSoundSpeedSq γ U) :
    (euler1DJacobian γ U).mulVec (euler1DRightEigvec₃ γ U) =
      (U 1 / U 0 + euler1DSoundSpeed γ U) • euler1DRightEigvec₃ γ U := by
  have hsq : (euler1DSoundSpeed γ U) ^ 2 = euler1DSoundSpeedSq γ U := by
    simpa [euler1DSoundSpeed_apply] using Real.sq_sqrt hc
  have hident := euler1D_enthalpy_soundSpeedSq (γ := γ) hρ
  ext i
  fin_cases i
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₃ γ U) 0 =
      ((U 1 / U 0 + euler1DSoundSpeed γ U) • euler1DRightEigvec₃ γ U) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₃_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, euler1DJacobian_00, euler1DJacobian_01,
      euler1DJacobian_02]
    ring
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₃ γ U) 1 =
      ((U 1 / U 0 + euler1DSoundSpeed γ U) • euler1DRightEigvec₃ γ U) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₃_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, euler1DJacobian_10, euler1DJacobian_11,
      euler1DJacobian_12]
    linear_combination hident - hsq
  · change (euler1DJacobian γ U).mulVec (euler1DRightEigvec₃ γ U) 2 =
      ((U 1 / U 0 + euler1DSoundSpeed γ U) • euler1DRightEigvec₃ γ U) 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      euler1DRightEigvec₃_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, euler1DJacobian_20, euler1DJacobian_21,
      euler1DJacobian_22]
    linear_combination (U 1 / U 0) * (hident - hsq)

/-- Strict hyperbolicity of the 1D Euler equations: whenever `γ > 0`, `ρ > 0`, and `p > 0`, the
acoustic speed is strictly positive and the three eigenvalues satisfy `u - c < u < u + c`. -/
theorem euler1D_strictly_hyperbolic {γ : ℝ} {U : Fin 3 → ℝ} (hγ : 0 < γ) (hρ : 0 < U 0)
    (hp : 0 < euler1DPressure γ U) :
    0 < euler1DSoundSpeed γ U ∧
      U 1 / U 0 - euler1DSoundSpeed γ U < U 1 / U 0 ∧
      U 1 / U 0 < U 1 / U 0 + euler1DSoundSpeed γ U := by
  have hc2 : 0 < euler1DSoundSpeedSq γ U := div_pos (mul_pos hγ hp) hρ
  have hc : 0 < euler1DSoundSpeed γ U := Real.sqrt_pos.mpr hc2
  exact ⟨hc, by linarith, by linarith⟩

/-- Positive sound speed for any conserved state constructed from primitive variables with
`1 < γ`, `0 < ρ`, and `0 < p`. -/
theorem euler1DSoundSpeed_euler1DConsState_pos {γ ρ u p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hp : 0 < p) :
    0 < euler1DSoundSpeed γ (euler1DConsState γ ρ u p) := by
  have hγ_ne : γ ≠ 1 := ne_of_gt hγ
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hpres : 0 < euler1DPressure γ (euler1DConsState γ ρ u p) := by
    rw [euler1DPressure_euler1DConsState hγ_ne hρ_ne]
    exact hp
  exact (euler1D_strictly_hyperbolic (by linarith) hρ hpres).1

/-! ### Section 4.4: Two-Dimensional Polytropic Gas Equation of State -/

/-- Pressure `p = (γ - 1) (E - (m_x² + m_y²) / (2 ρ))` for the 2D ideal polytropic Euler
equations with conserved state `U = (ρ, m_x, m_y, E)`. -/
noncomputable def euler2DPressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (U 3 - ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0))

lemma euler2DPressure_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ U = (γ - 1) * (U 3 - ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0)) := rfl

@[simp, grind =]
lemma euler2DPressure_apply (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ U = (γ - 1) * (U 3 - ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0)) := rfl

/-- Total energy `E = p / (γ - 1) + (1 / 2) ρ (u² + v²)` for a 2D ideal polytropic gas. -/
noncomputable def euler2DEnergy (γ ρ u v p : ℝ) : ℝ :=
  p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)

lemma euler2DEnergy_def (γ ρ u v p : ℝ) :
    euler2DEnergy γ ρ u v p = p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2) := rfl

@[simp, grind =]
lemma euler2DEnergy_apply (γ ρ u v p : ℝ) :
    euler2DEnergy γ ρ u v p = p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2) := rfl

/-- Conserved 2D Euler state vector `U = (ρ, ρ u, ρ v, E)` from primitive variables
`(ρ, u, v, p)`. -/
noncomputable def euler2DConsState (γ ρ u v p : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * u, ρ * v, euler2DEnergy γ ρ u v p]

lemma euler2DConsState_def (γ ρ u v p : ℝ) :
    euler2DConsState γ ρ u v p = ![ρ, ρ * u, ρ * v, euler2DEnergy γ ρ u v p] := rfl

/-- Evaluating the 2D polytropic pressure on `euler2DConsState γ ρ u v p` recovers `p`. -/
theorem euler2DPressure_euler2DConsState {γ ρ u v p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler2DPressure γ (euler2DConsState γ ρ u v p) = p := by
  simp only [euler2DPressure_apply, euler2DConsState_def, euler2DEnergy_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  field_simp [hγ1, h2ρ]
  ring

/-! ### Section 4.3–4.4: Initial States for Euler Gas Dynamics Benchmarks -/

/-- Sod's shock tube initial primitive state `(ρ, u, p)` on `[-5, 5]`. -/
noncomputable def sodInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 0 then (1, 0, 1) else (1 / 8, 0, 1 / 10)

lemma sodInit_def (x : ℝ) :
    sodInit x = if x < 0 then (1, 0, 1) else (1 / 8, 0, 1 / 10) := rfl

/-- Sod's shock tube initial state has strictly positive density and pressure everywhere. -/
theorem sodInit_pos (x : ℝ) : 0 < (sodInit x).1 ∧ 0 < (sodInit x).2.2 := by
  unfold sodInit
  split_ifs <;> norm_num

/-- Sod's shock tube initial conserved state has strictly positive sound speed for `γ = 7 / 5`. -/
theorem euler1DSoundSpeed_sodInit_pos (x : ℝ) :
    0 < euler1DSoundSpeed (7 / 5)
      (euler1DConsState (7 / 5) (sodInit x).1 (sodInit x).2.1 (sodInit x).2.2) :=
  euler1DSoundSpeed_euler1DConsState_pos (by norm_num) (sodInit_pos x).1 (sodInit_pos x).2

/-- Lax's shock tube initial primitive state `(ρ, u, p)` on `[-5, 5]`. -/
noncomputable def laxInit (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < 0 then (445 / 1000, 698 / 1000, 3528 / 1000) else (1 / 2, 0, 571 / 1000)

lemma laxInit_def (x : ℝ) :
    laxInit x =
      if x < 0 then (445 / 1000, 698 / 1000, 3528 / 1000) else (1 / 2, 0, 571 / 1000) := rfl

/-- Lax's shock tube initial state has strictly positive density and pressure everywhere. -/
theorem laxInit_pos (x : ℝ) : 0 < (laxInit x).1 ∧ 0 < (laxInit x).2.2 := by
  unfold laxInit
  split_ifs <;> norm_num

/-- Lax's shock tube initial conserved state has strictly positive sound speed for `γ = 7 / 5`. -/
theorem euler1DSoundSpeed_laxInit_pos (x : ℝ) :
    0 < euler1DSoundSpeed (7 / 5)
      (euler1DConsState (7 / 5) (laxInit x).1 (laxInit x).2.1 (laxInit x).2.2) :=
  euler1DSoundSpeed_euler1DConsState_pos (by norm_num) (laxInit_pos x).1 (laxInit_pos x).2

/-- Mach 3 shock-entropy wave interaction initial primitive state `(ρ, u, p)` on `[-5, 5]`
with wave number `k = 5`. -/
noncomputable def mach3Init (x : ℝ) : ℝ × ℝ × ℝ :=
  if x < -4 then (3857143 / 1000000, 2629369 / 1000000, 31 / 3)
  else (1 + (1 / 5) * Real.sin (5 * x), 0, 1)

lemma mach3Init_def (x : ℝ) :
    mach3Init x =
      if x < -4 then (3857143 / 1000000, 2629369 / 1000000, 31 / 3)
      else (1 + (1 / 5) * Real.sin (5 * x), 0, 1) := rfl

/-- The Mach 3 shock-entropy initial state has strictly positive density and pressure
everywhere. -/
theorem mach3Init_pos (x : ℝ) : 0 < (mach3Init x).1 ∧ 0 < (mach3Init x).2.2 := by
  unfold mach3Init
  split_ifs
  · norm_num
  · refine ⟨?_, by norm_num⟩
    linarith [Real.neg_one_le_sin (5 * x)]

/-- The Mach 3 shock-entropy initial conserved state has strictly positive sound speed for
`γ = 7 / 5`. -/
theorem euler1DSoundSpeed_mach3Init_pos (x : ℝ) :
    0 < euler1DSoundSpeed (7 / 5)
      (euler1DConsState (7 / 5) (mach3Init x).1 (mach3Init x).2.1 (mach3Init x).2.2) :=
  euler1DSoundSpeed_euler1DConsState_pos (by norm_num) (mach3Init_pos x).1 (mach3Init_pos x).2

/-- 2D Riemann gas dynamics initial primitive state `(ρ, u, v, p)` on `[0, 1] × [0, 1]`
divided by the lines `x = 4 / 5` and `y = 4 / 5`. -/
noncomputable def riemann2DInit (x y : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if 4 / 5 ≤ x ∧ 4 / 5 ≤ y then (3 / 2, 0, 0, 3 / 2)
  else if x < 4 / 5 ∧ 4 / 5 ≤ y then (5323 / 10000, 1206 / 1000, 0, 3 / 10)
  else if x < 4 / 5 ∧ y < 4 / 5 then (138 / 1000, 1206 / 1000, 1206 / 1000, 29 / 1000)
  else (5323 / 10000, 0, 1206 / 1000, 3 / 10)

lemma riemann2DInit_def (x y : ℝ) :
    riemann2DInit x y =
      if 4 / 5 ≤ x ∧ 4 / 5 ≤ y then (3 / 2, 0, 0, 3 / 2)
      else if x < 4 / 5 ∧ 4 / 5 ≤ y then (5323 / 10000, 1206 / 1000, 0, 3 / 10)
      else if x < 4 / 5 ∧ y < 4 / 5 then (138 / 1000, 1206 / 1000, 1206 / 1000, 29 / 1000)
      else (5323 / 10000, 0, 1206 / 1000, 3 / 10) := rfl

/-- The 2D Riemann initial state has strictly positive density and pressure everywhere. -/
theorem riemann2DInit_pos (x y : ℝ) :
    0 < (riemann2DInit x y).1 ∧ 0 < (riemann2DInit x y).2.2.2 := by
  unfold riemann2DInit
  split_ifs <;> norm_num

/-- The 2D Riemann initial conserved state recovers strictly positive polytropic pressure for
`γ = 7 / 5`. -/
theorem euler2DPressure_riemann2DInit_pos (x y : ℝ) :
    0 < euler2DPressure (7 / 5)
      (euler2DConsState (7 / 5) (riemann2DInit x y).1 (riemann2DInit x y).2.1
        (riemann2DInit x y).2.2.1 (riemann2DInit x y).2.2.2) := by
  have hpos := riemann2DInit_pos x y
  rw [euler2DPressure_euler2DConsState (by norm_num) (ne_of_gt hpos.1)]
  exact hpos.2

end Papers.arxiv_1909_13023

end
