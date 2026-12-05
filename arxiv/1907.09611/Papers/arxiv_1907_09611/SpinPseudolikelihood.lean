module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1907_09611.LatticeErgodic
public import Papers.arxiv_1907_09611.Pseudolikelihood
public import Papers.arxiv_1907_09611.RegressionModels

import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Shared `{-1, 1}` spin pseudolikelihood calculus and dominated Hessian differentiation

This module formalizes the common `{-1, 1}` spin exponential family (`q(y | η) = exp(η y - κ(η))`
with `κ(η) = log(exp η + exp(-η))`) shared by the Boltzmann machine (§7.3) and Ising model (§7.4)
in Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2), together with global derivative bounds (`|κ'| ≤ 1`, `0 < κ'' ≤ 1`,
`|κ'''| ≤ 2`), dominated parametric differentiation of the population loss under the expectation
sign, and shared standard-Gaussian and $\mathbb{Z}^1$ Rademacher witness helpers under standard Lean
axioms.

## Main declarations
* `spinBaseMeasure`, `spin_pseudolikDomain`, `spin_pseudolikCumulant`,
  `spin_pseudolikDensity_eq_isingCondProb`, `spin_pseudolikMeasure_injOn`: 1D exponential-family
  primitives and identifiability on `{-1, 1}`.
* `spin_cumulant_bounds`, `hasDerivAt_spin_cumulant`, `abs_deriv_spin_cumulant_le`,
  `hasDerivAt_deriv_spin_cumulant`, `deriv_two_spin_cumulant_bounds`,
  `abs_deriv_three_spin_cumulant_le`: exact derivatives and global uniform bounds.
* `integrable_spinPseudolik_term`, `hasFDerivAt_spinPseudolikPopulationLoss`,
  `coordGradient_spinPseudolikPopulationLoss`, `hasFDerivAt_fderiv_spinPseudolikPopulationLoss`,
  `contDiff_two_spinPseudolikPopulationLoss`, `coordHessian_spinPseudolikPopulationLoss_of_bounded`:
  dominated first- and second-order Fréchet and coordinate differentiation under `∫ ∂P`.
* `stdGaussianPrior_props`, `z1ZigzagEquiv`, `z1RademacherMeasure`, `z1RademacherProcess`,
  `z1Rademacher_moments`: shared prior and $\mathbb{Z}^1$ Rademacher lattice moment helpers for
  graphical model witnesses.

## Source correspondence
* `section:boltzmann`, `section:ising`, `theorem:boltzmann`, `theorem:ising` (`arXiv:1907.09611v2`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Spin exponential-family primitives and global derivative bounds -/

section SpinCumulant

/-- Two-point counting reference measure `δ_{-1} + δ₁` on `ℝ` for Ising and Boltzmann models. -/
def spinBaseMeasure : Measure ℝ := Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ)

theorem spinBaseMeasure_def :
    spinBaseMeasure = Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ) := by rfl

@[simp, grind =] theorem spinBaseMeasure_apply (B : Set ℝ) :
    spinBaseMeasure B = Measure.dirac (-1 : ℝ) B + Measure.dirac (1 : ℝ) B := by rfl

private lemma spin_expFamilyPartition (η : ℝ) :
    expFamilyPartition spinBaseMeasure (pseudolikCanonicalStat id)
      (EuclideanSpace.single 0 η) = ENNReal.ofReal (Real.exp η + Real.exp (-η)) := by
  rw [expFamilyPartition_def, spinBaseMeasure_def, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac]
  simp [pseudolikCanonicalStat_def, EuclideanSpace.inner_single_left,
    ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, add_comm]

/-- The natural domain of the `{-1, 1}` spin exponential family is all of `ℝ`. -/
theorem spin_pseudolikDomain : pseudolikDomain spinBaseMeasure id = Set.univ := by
  ext η; simp only [Set.mem_univ, iff_true, mem_pseudolikDomain_iff, spin_expFamilyPartition]
  exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)), ENNReal.ofReal_ne_top⟩

/-- Closed-form cumulant generating function `κ(η) = log(exp η + exp(-η))`. -/
theorem spin_pseudolikCumulant (η : ℝ) :
    pseudolikCumulant spinBaseMeasure id η = Real.log (Real.exp η + Real.exp (-η)) := by
  rw [pseudolikCumulant_def, expFamilyCumulant_def, spin_expFamilyPartition,
    ENNReal.toReal_ofReal (by positivity)]

/-- Agreement of `pseudolikDensity spinBaseMeasure id` with `isingCondProb`. -/
theorem spin_pseudolikDensity_eq_isingCondProb (η y : ℝ) :
    pseudolikDensity spinBaseMeasure id η y = isingCondProb y η := by
  rw [pseudolikDensity_apply, isingCondProb_def, spin_pseudolikCumulant, id_eq, mul_comm]

/-- Identifiability of the `{-1, 1}` spin exponential family on `ℝ`. -/
theorem spin_pseudolikMeasure_injOn :
    Set.InjOn (pseudolikMeasure spinBaseMeasure id) (pseudolikDomain spinBaseMeasure id) := by
  have hmass : ∀ η : ℝ, pseudolikMeasure spinBaseMeasure id η {1} =
      ENNReal.ofReal (Real.exp η / (Real.exp η + Real.exp (-η))) := fun η ↦ by
    rw [pseudolikMeasure_apply _ _ _ (measurableSet_singleton 1),
      ← lintegral_indicator (measurableSet_singleton 1)]
    simp_rw [spin_pseudolikCumulant]
    rw [spinBaseMeasure_def, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [Set.mem_singleton_iff, show (-1 : ℝ) ≠ 1 by norm_num, not_false_eq_true,
      Set.indicator_of_notMem, Set.indicator_of_mem, zero_add, id_eq, mul_one, Real.exp_sub,
      Real.exp_log (by positivity : 0 < Real.exp η + Real.exp (-η))]
  intro η₁ _ η₂ _ h12
  have hpt := congrArg ENNReal.toReal (congrArg (fun μ : Measure ℝ ↦ μ {1}) h12)
  rw [hmass η₁, hmass η₂, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_eq_div_iff (by positivity) (by positivity)] at hpt
  have h2 : Real.exp (η₁ - η₂) = Real.exp (η₂ - η₁) := by
    simpa only [Real.exp_sub, div_eq_mul_inv, Real.exp_neg] using
      (by linarith : Real.exp η₁ * Real.exp (-η₂) = Real.exp η₂ * Real.exp (-η₁))
  linarith [Real.exp_injective h2]

/-- Smoothness (`ContDiff ℝ ⊤`) of `pseudolikCumulant spinBaseMeasure id` on `ℝ`. -/
theorem contDiff_spin_cumulant :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (pseudolikCumulant spinBaseMeasure id) := by
  have hfn : pseudolikCumulant spinBaseMeasure id =
      fun η ↦ Real.log (Real.exp η + Real.exp (-η)) := funext spin_pseudolikCumulant
  rw [hfn]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).log
    fun η ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

/-- Factorization `log(exp η + exp(-η)) = -η + log(1 + exp(2η))`. -/
theorem spin_cumulant_eq_neg_add_log (η : ℝ) :
    pseudolikCumulant spinBaseMeasure id η = -η + Real.log (1 + Real.exp (2 * η)) := by
  have hprod : Real.exp η + Real.exp (-η) = Real.exp (-η) * (1 + Real.exp (2 * η)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_comm (Real.exp η) (Real.exp (-η))]
    congr 2; ring
  rw [spin_pseudolikCumulant, hprod,
    Real.log_mul (Real.exp_pos (-η)).ne' (by positivity : 1 + Real.exp (2 * η) ≠ 0),
    Real.log_exp]

/-- Global bounds `0 ≤ κ(η) ≤ |η| + log 2` for `κ(η) = log(exp η + exp(-η))`. -/
theorem spin_cumulant_bounds (η : ℝ) :
    0 ≤ pseudolikCumulant spinBaseMeasure id η ∧
      pseudolikCumulant spinBaseMeasure id η ≤ |η| + Real.log 2 := by
  rw [spin_pseudolikCumulant]
  refine ⟨Real.log_nonneg ?_, ?_⟩
  · rcases le_total 0 η with hη | hη
    · linarith [Real.one_le_exp hη, Real.exp_pos (-η)]
    · linarith [Real.one_le_exp (neg_nonneg.mpr hη), Real.exp_pos η]
  · have hexp_le : Real.exp η + Real.exp (-η) ≤ 2 * Real.exp |η| := by
      linarith [Real.exp_le_exp.mpr (le_abs_self η), Real.exp_le_exp.mpr (neg_le_abs η)]
    calc Real.log (Real.exp η + Real.exp (-η))
        ≤ Real.log (2 * Real.exp |η|) := Real.log_le_log (by positivity) hexp_le
      _ = |η| + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm]

private lemma hasDerivAt_sigmoid_two (η : ℝ) :
    HasDerivAt (fun t ↦ logisticSigmoid (2 * t))
      (2 * (logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)))) η := by
  have hfn : (fun t ↦ logisticSigmoid (2 * t)) = fun t ↦ (1 + Real.exp (-(2 * t)))⁻¹ := by
    ext t; rw [logisticSigmoid_apply]
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 η := by
    simpa using (hasDerivAt_id η).const_mul 2
  have h1 := ((h2t.neg.exp.const_add 1).inv (by positivity : 1 + Real.exp (-(2 * η)) ≠ 0))
  rw [hfn]
  refine h1.congr_deriv ?_
  simp only [Pi.neg_apply, logisticSigmoid_apply]
  have hp : (0 : ℝ) < 1 + Real.exp (-(2 * η)) := by positivity
  field_simp [hp.ne']
  ring

/-- First derivative of `pseudolikCumulant spinBaseMeasure id`: `κ'(η) = 2 * σ(2η) - 1`. -/
theorem hasDerivAt_spin_cumulant (η : ℝ) :
    HasDerivAt (pseudolikCumulant spinBaseMeasure id) (2 * logisticSigmoid (2 * η) - 1) η := by
  have hfun : pseudolikCumulant spinBaseMeasure id =
      fun t ↦ -t + Real.log (1 + Real.exp (2 * t)) :=
    funext spin_cumulant_eq_neg_add_log
  rw [hfun]
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 η := by
    simpa using (hasDerivAt_id η).const_mul 2
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (2 * t)) (Real.exp (2 * η) * 2) η :=
    ((Real.hasDerivAt_exp (2 * η)).comp η h2t).const_add 1
  have hlog := (hasDerivAt_neg η).add (hadd.log (by positivity : 1 + Real.exp (2 * η) ≠ 0))
  refine hlog.congr_deriv ?_
  rw [logisticSigmoid_apply, Real.exp_neg]
  field_simp [(Real.exp_pos (2 * η)).ne']
  ring

theorem deriv_spin_cumulant_eq (η : ℝ) :
    deriv (pseudolikCumulant spinBaseMeasure id) η = 2 * logisticSigmoid (2 * η) - 1 :=
  (hasDerivAt_spin_cumulant η).deriv

/-- Global first-derivative bound `|κ'(η)| ≤ 1`. -/
theorem abs_deriv_spin_cumulant_le (η : ℝ) :
    |deriv (pseudolikCumulant spinBaseMeasure id) η| ≤ 1 := by
  rw [deriv_spin_cumulant_eq]
  have h0 := logisticSigmoid_pos (2 * η)
  have h1 := logisticSigmoid_lt_one (2 * η)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Second derivative of `pseudolikCumulant spinBaseMeasure id`:
`κ''(η) = 4 * σ(2η) * (1 - σ(2η))`. -/
theorem hasDerivAt_deriv_spin_cumulant (η : ℝ) :
    HasDerivAt (deriv (pseudolikCumulant spinBaseMeasure id))
      (4 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η))) η := by
  rw [show deriv (pseudolikCumulant spinBaseMeasure id) =
      fun t ↦ 2 * logisticSigmoid (2 * t) - 1 from funext deriv_spin_cumulant_eq]
  exact (((hasDerivAt_sigmoid_two η).const_mul 2).sub_const 1).congr_deriv (by ring)

theorem deriv_two_spin_cumulant_eq (η : ℝ) :
    deriv (deriv (pseudolikCumulant spinBaseMeasure id)) η =
      4 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)) :=
  (hasDerivAt_deriv_spin_cumulant η).deriv

/-- Global second-derivative bounds `0 < κ''(η) ≤ 1` for the spin cumulant function. -/
theorem deriv_two_spin_cumulant_bounds (η : ℝ) :
    0 < deriv (deriv (pseudolikCumulant spinBaseMeasure id)) η ∧
      deriv (deriv (pseudolikCumulant spinBaseMeasure id)) η ≤ 1 := by
  rw [deriv_two_spin_cumulant_eq]
  have h0 := logisticSigmoid_pos (2 * η)
  have h1 := logisticSigmoid_lt_one (2 * η)
  exact ⟨mul_pos (mul_pos (by norm_num) h0) (sub_pos.mpr h1),
    by nlinarith [sq_nonneg (logisticSigmoid (2 * η) - 1 / 2)]⟩

/-- Global third-derivative bound `|κ'''(η)| ≤ 2` for the spin cumulant function. -/
theorem abs_deriv_three_spin_cumulant_le (η : ℝ) :
    |deriv (deriv (deriv (pseudolikCumulant spinBaseMeasure id))) η| ≤ 2 := by
  have hfun : deriv (deriv (pseudolikCumulant spinBaseMeasure id)) =
      fun t ↦ 4 * logisticSigmoid (2 * t) * (1 - logisticSigmoid (2 * t)) :=
    funext deriv_two_spin_cumulant_eq
  have hsig := hasDerivAt_sigmoid_two η
  have hprod : HasDerivAt (fun t ↦ 4 * logisticSigmoid (2 * t) * (1 - logisticSigmoid (2 * t)))
      (8 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)) *
        (1 - 2 * logisticSigmoid (2 * η))) η :=
    ((hsig.const_mul 4).mul ((hasDerivAt_const η 1).sub hsig)).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  rw [hfun, hprod.deriv]
  have h0 := logisticSigmoid_pos (2 * η)
  have h1 := logisticSigmoid_lt_one (2 * η)
  have hb2 : 0 ≤ 4 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)) ∧
      4 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)) ≤ 1 :=
    ⟨by nlinarith, by nlinarith [sq_nonneg (logisticSigmoid (2 * η) - 1 / 2)]⟩
  have hmid : |1 - 2 * logisticSigmoid (2 * η)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show 8 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)) *
      (1 - 2 * logisticSigmoid (2 * η)) =
      2 * (4 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η))) *
        (1 - 2 * logisticSigmoid (2 * η)) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hb2.1]
  nlinarith [hb2.1, hb2.2, hmid]

private lemma continuous_logisticSigmoid : Continuous logisticSigmoid := by
  have h : logisticSigmoid = fun η ↦ (1 + Real.exp (-η))⁻¹ := funext logisticSigmoid_apply
  rw [h]; exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
    fun η ↦ (add_pos zero_lt_one (Real.exp_pos (-η))).ne'

private lemma continuous_deriv_spin_cumulant :
    Continuous (deriv (pseudolikCumulant spinBaseMeasure id)) := by
  have h : deriv (pseudolikCumulant spinBaseMeasure id) = fun η ↦ 2 * logisticSigmoid (2 * η) - 1 :=
    funext deriv_spin_cumulant_eq
  rw [h]; exact (continuous_const.mul
    (continuous_logisticSigmoid.comp (continuous_const.mul continuous_id))).sub continuous_const

private lemma continuous_deriv_two_spin_cumulant :
    Continuous (deriv (deriv (pseudolikCumulant spinBaseMeasure id))) := by
  have h : deriv (deriv (pseudolikCumulant spinBaseMeasure id)) =
      fun η ↦ 4 * logisticSigmoid (2 * η) * (1 - logisticSigmoid (2 * η)) :=
    funext deriv_two_spin_cumulant_eq
  rw [h]; exact (continuous_const.mul
    (continuous_logisticSigmoid.comp (continuous_const.mul continuous_id))).mul
    (continuous_const.sub (continuous_logisticSigmoid.comp (continuous_const.mul continuous_id)))

end SpinCumulant

/-! ### 2. Dominated differentiation under the expectation sign for spin losses -/

section DominatedSpinHessian

private lemma norm_innerSL_le {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x v

private lemma hasFDerivAt_innerSL_right {D : ℕ} (x θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) (innerSL ℝ x) θ := by
  have h : (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) = ⇑(innerSL ℝ x) :=
    funext fun η ↦ real_inner_comm x η
  rw [h]; exact (innerSL ℝ x).hasFDerivAt

private lemma opNorm_smulRight_le_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] ℝ) (ψ : F) :
    ‖ContinuousLinearMap.smulRight φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc |φ u| * ‖ψ‖ ≤ (‖φ‖ * ‖u‖) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using φ.le_opNorm u)
            (norm_nonneg _)
      _ = (‖φ‖ * ‖ψ‖) * ‖u‖ := by ring

private lemma spin_F'_aestronglyMeasurable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ} (hX_meas : Measurable X₀)
    (hS_meas : Measurable S₀) (η : EuclideanSpace ℝ (Fin D)) :
    AEStronglyMeasurable (fun ω ↦
      (deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ - S₀ ω) • innerSL ℝ (X₀ ω)) P := by
  have hsm : (fun ω ↦ (deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ - S₀ ω) •
        innerSL ℝ (X₀ ω)) =
      fun ω ↦ ∑ r : Fin D,
        ((deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ - S₀ ω) * X₀ ω r) •
          (EuclideanSpace.proj (𝕜 := ℝ) r : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) := by
    ext ω v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, FunLike.coe_sum, Finset.sum_apply, EuclideanSpace.coe_proj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsm]
  refine Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦ ?_
  have hm1 : Measurable fun ω ↦
      (deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ - S₀ ω) * X₀ ω r :=
    ((continuous_deriv_spin_cumulant.measurable.comp
      ((innerSL ℝ η).continuous.measurable.comp hX_meas)).sub hS_meas).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp hX_meas)
  exact hm1.aestronglyMeasurable.smul_const _

private lemma norm_spin_F'_le {D : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin D)} {s : ℝ}
    (hx : ‖x‖ ≤ B) (hs : |s| ≤ 1) (η : EuclideanSpace ℝ (Fin D)) :
    ‖(deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, x⟫_ℝ - s) • innerSL ℝ x‖ ≤ 2 * B := by
  rw [norm_smul, Real.norm_eq_abs]
  have hc1 : |deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, x⟫_ℝ - s| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_deriv_spin_cumulant_le _) hs).trans_eq (by norm_num))
  exact mul_le_mul hc1 ((norm_innerSL_le x).trans hx) (norm_nonneg _) zero_le_two

private lemma norm_spin_F''_le {D : ℕ} {B : ℝ} (hB : 0 ≤ B) {x : EuclideanSpace ℝ (Fin D)}
    (hx : ‖x‖ ≤ B) (η : EuclideanSpace ℝ (Fin D)) :
    ‖ContinuousLinearMap.smulRight (innerSL ℝ x)
      (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, x⟫_ℝ • innerSL ℝ x)‖ ≤
      B ^ 2 := by
  have hb := deriv_two_spin_cumulant_bounds ⟪η, x⟫_ℝ
  have hnorm_in := (norm_innerSL_le x).trans hx
  calc ‖ContinuousLinearMap.smulRight (innerSL ℝ x)
          (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, x⟫_ℝ • innerSL ℝ x)‖
      ≤ ‖innerSL ℝ x‖ *
          ‖deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, x⟫_ℝ • innerSL ℝ x‖ :=
        opNorm_smulRight_le_mul _ _
    _ = ‖innerSL ℝ x‖ *
          (|deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, x⟫_ℝ| * ‖innerSL ℝ x‖) := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ B * (1 * B) := mul_le_mul hnorm_in
        (mul_le_mul (by rw [abs_of_pos hb.1]; exact hb.2) hnorm_in (norm_nonneg _) zero_le_one)
        (by positivity) hB
    _ = B ^ 2 := by ring

private lemma integrable_spin_F'' {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {B : ℝ} (hB : 0 ≤ B)
    (hX_meas : Measurable X₀) (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
      (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ, X₀ ω⟫_ℝ •
        innerSL ℝ (X₀ ω))) P := by
  let k₂ := deriv (deriv (pseudolikCumulant spinBaseMeasure id))
  have hsm : (fun ω ↦ ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
        (k₂ ⟪θ, X₀ ω⟫_ℝ • innerSL ℝ (X₀ ω))) =
      fun ω ↦ ∑ r : Fin D, ∑ t : Fin D, (k₂ ⟪θ, X₀ ω⟫_ℝ * X₀ ω r * X₀ ω t) •
        ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) r)
          (EuclideanSpace.proj (𝕜 := ℝ) t) := by
    ext ω u v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, FunLike.coe_sum, Finset.sum_apply,
      EuclideanSpace.coe_proj, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hc (r : Fin D) : Measurable fun ω ↦ X₀ ω r :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp hX_meas
  have hmeas : Measurable fun ω ↦ ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
      (k₂ ⟪θ, X₀ ω⟫_ℝ • innerSL ℝ (X₀ ω)) := by
    rw [hsm]; refine Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun t _ ↦ ?_
    exact (((continuous_deriv_two_spin_cumulant.measurable.comp
      ((innerSL ℝ θ).continuous.measurable.comp hX_meas)).mul (hc r)).mul (hc t)).smul
      measurable_const
  exact (integrable_const (B ^ 2)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_spin_F''_le hB (hX_bdd ω) θ)

/-- Integrability of the spin pseudolikelihood loss integrand under bounded covariates and response.
-/
theorem integrable_spinPseudolik_term {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ} {B : ℝ}
    (hX_meas : Measurable X₀) (hS_meas : Measurable S₀) (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B)
    (hS_bdd : ∀ ω, |S₀ ω| ≤ 1) (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ pseudolikCumulant spinBaseMeasure id ⟪θ, X₀ ω⟫_ℝ -
      S₀ ω * ⟪θ, X₀ ω⟫_ℝ) P := by
  have hin_meas : Measurable fun ω ↦ ⟪θ, X₀ ω⟫_ℝ :=
    (innerSL ℝ θ).continuous.measurable.comp hX_meas
  have hmeas : Measurable fun ω ↦
      pseudolikCumulant spinBaseMeasure id ⟪θ, X₀ ω⟫_ℝ - S₀ ω * ⟪θ, X₀ ω⟫_ℝ :=
    (contDiff_spin_cumulant.continuous.measurable.comp hin_meas).sub (hS_meas.mul hin_meas)
  refine (integrable_const (2 * (‖θ‖ * B) + Real.log 2)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hb := spin_cumulant_bounds ⟪θ, X₀ ω⟫_ℝ
  have hinn : |⟪θ, X₀ ω⟫_ℝ| ≤ ‖θ‖ * B := (abs_real_inner_le_norm θ (X₀ ω)).trans
    (mul_le_mul_of_nonneg_left (hX_bdd ω) (norm_nonneg θ))
  rw [Real.norm_eq_abs]
  calc |pseudolikCumulant spinBaseMeasure id ⟪θ, X₀ ω⟫_ℝ - S₀ ω * ⟪θ, X₀ ω⟫_ℝ|
      ≤ |pseudolikCumulant spinBaseMeasure id ⟪θ, X₀ ω⟫_ℝ| + |S₀ ω * ⟪θ, X₀ ω⟫_ℝ| := abs_sub _ _
    _ = pseudolikCumulant spinBaseMeasure id ⟪θ, X₀ ω⟫_ℝ + |S₀ ω| * |⟪θ, X₀ ω⟫_ℝ| := by
        rw [abs_of_nonneg hb.1, abs_mul]
    _ ≤ (|⟪θ, X₀ ω⟫_ℝ| + Real.log 2) + 1 * |⟪θ, X₀ ω⟫_ℝ| :=
        add_le_add hb.2 (mul_le_mul_of_nonneg_right (hS_bdd ω) (abs_nonneg _))
    _ ≤ 2 * (‖θ‖ * B) + Real.log 2 := by linarith

/-- First Fréchet derivative of `pseudolikSeqPopulationLoss spinBaseMeasure id` under bounded
covariates and response. -/
theorem hasFDerivAt_spinPseudolikPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ}
    {B : ℝ} (_hB : 0 ≤ B) (hX_meas : Measurable X₀) (hS_meas : Measurable S₀)
    (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (hS_bdd : ∀ ω, |S₀ ω| ≤ 1)
    (θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀)
      (∫ ω, (deriv (pseudolikCumulant spinBaseMeasure id) ⟪θ, X₀ ω⟫_ℝ - S₀ ω) •
        innerSL ℝ (X₀ ω) ∂P) θ := by
  let F : EuclideanSpace ℝ (Fin D) → Ω → ℝ :=
    fun η ω ↦ pseudolikCumulant spinBaseMeasure id ⟪η, X₀ ω⟫_ℝ - S₀ ω * ⟪η, X₀ ω⟫_ℝ
  let F' : EuclideanSpace ℝ (Fin D) → Ω → (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    fun η ω ↦ (deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ - S₀ ω) •
      innerSL ℝ (X₀ ω)
  have hloss_eq : pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀ =
      fun η ↦ ∫ ω, F η ω ∂P := by
    ext η; rw [pseudolikSeqPopulationLoss_apply]
    simp_rw [log_pseudolikDensity, id_eq]
    rw [← integral_neg]; congr 1 with ω; dsimp [F]; ring
  have hF_meas : ∀ η, AEStronglyMeasurable (F η) P := fun η ↦
    (integrable_spinPseudolik_term P hX_meas hS_meas hX_bdd hS_bdd η).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      ‖F' η ω‖ ≤ 2 * B := Eventually.of_forall fun ω η _ ↦ norm_spin_F'_le (hX_bdd ω) (hS_bdd ω) η
  have h_diff : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      HasFDerivAt (F · ω) (F' η ω) η := Eventually.of_forall fun ω η _ ↦ by
    have hin : HasFDerivAt (fun ξ ↦ ⟪ξ, X₀ ω⟫_ℝ) (innerSL ℝ (X₀ ω)) η :=
      hasFDerivAt_innerSL_right (X₀ ω) η
    have h1 := (hasDerivAt_spin_cumulant ⟪η, X₀ ω⟫_ℝ).hasFDerivAt.comp η hin
    have h1' : HasFDerivAt (fun ξ ↦ pseudolikCumulant spinBaseMeasure id ⟪ξ, X₀ ω⟫_ℝ)
        (deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ • innerSL ℝ (X₀ ω)) η := by
      refine h1.congr_fderiv ?_
      ext v; simp [deriv_spin_cumulant_eq, smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun ξ ↦ S₀ ω * ⟪ξ, X₀ ω⟫_ℝ) (S₀ ω • innerSL ℝ (X₀ ω)) η :=
      (hin.const_mul (S₀ ω)).congr_fderiv (by ext v; simp [smul_eq_mul])
    exact (h1'.sub h2).congr_fderiv (sub_smul _ _ _).symm
  rw [hloss_eq]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) (integrable_spinPseudolik_term P hX_meas hS_meas hX_bdd hS_bdd θ)
    (spin_F'_aestronglyMeasurable P hX_meas hS_meas θ) h_bound (integrable_const (2 * B)) h_diff

/-- Coordinate gradient formula for `pseudolikSeqPopulationLoss spinBaseMeasure id` under bounded
covariates and response. -/
theorem coordGradient_spinPseudolikPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hX_meas : Measurable X₀) (hS_meas : Measurable S₀)
    (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (hS_bdd : ∀ ω, |S₀ ω| ≤ 1)
    (θ : EuclideanSpace ℝ (Fin D)) (r : Fin D) :
    coordGradient (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) θ r =
      ∫ ω, (deriv (pseudolikCumulant spinBaseMeasure id) ⟪θ, X₀ ω⟫_ℝ - S₀ ω) * X₀ ω r ∂P := by
  let F' : Ω → (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) := fun ω ↦
    (deriv (pseudolikCumulant spinBaseMeasure id) ⟪θ, X₀ ω⟫_ℝ - S₀ ω) • innerSL ℝ (X₀ ω)
  have hF'_int : Integrable F' P := (integrable_const (2 * B)).mono'
    (spin_F'_aestronglyMeasurable P hX_meas hS_meas θ)
    (Eventually.of_forall fun ω ↦ norm_spin_F'_le (hX_bdd ω) (hS_bdd ω) θ)
  have hfd := (hasFDerivAt_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd θ).fderiv
  rw [coordGradient_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd,
    ContinuousLinearMap.integral_apply hF'_int (EuclideanSpace.single r 1)]
  congr 1 with ω; simp [F', EuclideanSpace.inner_single_right]

/-- Second Fréchet derivative of `pseudolikSeqPopulationLoss spinBaseMeasure id` under bounded
covariates and response. -/
theorem hasFDerivAt_fderiv_spinPseudolikPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hX_meas : Measurable X₀) (hS_meas : Measurable S₀)
    (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (hS_bdd : ∀ ω, |S₀ ω| ≤ 1)
    (θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀))
      (∫ ω, ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
        (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ, X₀ ω⟫_ℝ •
          innerSL ℝ (X₀ ω)) ∂P) θ := by
  let F : EuclideanSpace ℝ (Fin D) → Ω → (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    fun η ω ↦ (deriv (pseudolikCumulant spinBaseMeasure id) ⟪η, X₀ ω⟫_ℝ - S₀ ω) •
      innerSL ℝ (X₀ ω)
  let F' : EuclideanSpace ℝ (Fin D) → Ω →
      (EuclideanSpace ℝ (Fin D) →L[ℝ] (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)) :=
    fun η ω ↦ ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
      (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, X₀ ω⟫_ℝ • innerSL ℝ (X₀ ω))
  have hf_eq : fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) =
      fun η ↦ ∫ ω, F η ω ∂P := funext fun η ↦
    (hasFDerivAt_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd η).fderiv
  have hF_int : Integrable (F θ) P := (integrable_const (2 * B)).mono'
    (spin_F'_aestronglyMeasurable P hX_meas hS_meas θ)
    (Eventually.of_forall fun ω ↦ norm_spin_F'_le (hX_bdd ω) (hS_bdd ω) θ)
  have h_bound : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      ‖F' η ω‖ ≤ B ^ 2 :=
    Eventually.of_forall fun ω η _ ↦ norm_spin_F''_le hB (hX_bdd ω) η
  have h_diff : ∀ᵐ ω ∂P, ∀ η ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin D))),
      HasFDerivAt (F · ω) (F' η ω) η := Eventually.of_forall fun ω η _ ↦ by
    have hin : HasFDerivAt (fun ξ ↦ ⟪ξ, X₀ ω⟫_ℝ) (innerSL ℝ (X₀ ω)) η :=
      hasFDerivAt_innerSL_right (X₀ ω) η
    have h1 := (hasDerivAt_deriv_spin_cumulant ⟪η, X₀ ω⟫_ℝ).hasFDerivAt.comp η hin
    have h1' : HasFDerivAt (fun ξ ↦ deriv (pseudolikCumulant spinBaseMeasure id) ⟪ξ, X₀ ω⟫_ℝ - S₀ ω)
        (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, X₀ ω⟫_ℝ • innerSL ℝ (X₀ ω))
        η := by
      refine (h1.sub_const (S₀ ω)).congr_fderiv ?_
      ext v; simp [deriv_two_spin_cumulant_eq, smul_eq_mul]; ring
    refine (h1'.smul_const (innerSL ℝ (X₀ ω))).congr_fderiv ?_
    ext u v
    simp only [F', ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    ring
  rw [hf_eq]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall (spin_F'_aestronglyMeasurable P hX_meas hS_meas)) hF_int
    (integrable_spin_F'' P hB hX_meas hX_bdd θ).aestronglyMeasurable
    h_bound (integrable_const (B ^ 2)) h_diff

/-- Global $C^2$ regularity of `pseudolikSeqPopulationLoss spinBaseMeasure id` under bounded
covariates and response. -/
theorem contDiff_two_spinPseudolikPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hX_meas : Measurable X₀) (hS_meas : Measurable S₀)
    (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (hS_bdd : ∀ ω, |S₀ ω| ≤ 1) :
    ContDiff ℝ 2 (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) := by
  have hd1 : Differentiable ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) := fun θ ↦
    (hasFDerivAt_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd θ).differentiableAt
  have hd2 : Differentiable ℝ
      (fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀)) := fun θ ↦
    (hasFDerivAt_fderiv_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd
      θ).differentiableAt
  have hcont2 : Continuous
      (fderiv ℝ (fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀))) := by
    have heq : fderiv ℝ (fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀)) =
        fun θ ↦ ∫ ω, ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
          (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ, X₀ ω⟫_ℝ •
            innerSL ℝ (X₀ ω)) ∂P := funext fun θ ↦
      (hasFDerivAt_fderiv_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd θ).fderiv
    rw [heq, continuous_iff_continuousAt]; intro θ₀
    refine continuousAt_of_dominated (bound := fun _ ↦ B ^ 2)
      (Eventually.of_forall fun η ↦
        (integrable_spin_F'' P hB hX_meas hX_bdd η).aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ Eventually.of_forall fun ω ↦
        norm_spin_F''_le hB (hX_bdd ω) η)
      (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
    have hc : Continuous fun η : EuclideanSpace ℝ (Fin D) ↦ ContinuousLinearMap.smulRight
          (innerSL ℝ (X₀ ω))
          (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪η, X₀ ω⟫_ℝ •
            innerSL ℝ (X₀ ω)) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin D))
        (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (innerSL ℝ (X₀ ω))).continuous.comp
          (((continuous_deriv_two_spin_cumulant.comp
            (innerSL ℝ (X₀ ω)).continuous).congr
              fun η ↦ by simp [real_inner_comm]).smul continuous_const)
    exact hc.continuousAt
  exact contDiff_succ_iff_fderiv.mpr ⟨hd1, fun h ↦ by simp at h,
    contDiff_one_iff_fderiv.mpr ⟨hd2, hcont2⟩⟩

private def matEntryCLMSpin {D : ℕ} (r t : Fin D) : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A r t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma matEntryCLMSpin_apply {D : ℕ} (r t : Fin D) (A : Matrix (Fin D) (Fin D) ℝ) :
    matEntryCLMSpin r t A = A r t := rfl

/-- Integrability and exact expectation-Hessian formula for
`pseudolikSeqPopulationLoss spinBaseMeasure id` under bounded covariates and response. -/
theorem coordHessian_spinPseudolikPopulationLoss_of_bounded {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {S₀ : Ω → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hX_meas : Measurable X₀) (hS_meas : Measurable S₀)
    (hX_bdd : ∀ ω, ‖X₀ ω‖ ≤ B) (hS_bdd : ∀ ω, |S₀ ω| ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ Matrix.of fun r t : Fin D ↦
      deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
        X₀ ω r * X₀ ω t) P ∧
      coordHessian (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) θ₀ =
        ∫ ω, Matrix.of (fun r t : Fin D ↦
          deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
            X₀ ω r * X₀ ω t) ∂P := by
  have hc (r : Fin D) : Measurable fun ω ↦ X₀ ω r :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp hX_meas
  have hsm : (fun ω ↦ Matrix.of fun r t : Fin D ↦
        deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
          X₀ ω r * X₀ ω t) =
      fun ω ↦ ∑ r : Fin D, ∑ t : Fin D,
        (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
          X₀ ω r * X₀ ω t) • Matrix.single r t (1 : ℝ) := by
    ext ω p q; simp [Matrix.single, Matrix.sum_apply, ite_and]
  have hM_meas : Measurable fun ω ↦ Matrix.of fun r t : Fin D ↦
      deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
        X₀ ω r * X₀ ω t := by
    rw [hsm]; refine Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun t _ ↦ ?_
    exact (((continuous_deriv_two_spin_cumulant.measurable.comp
      ((innerSL ℝ θ₀).continuous.measurable.comp hX_meas)).mul
      (hc r)).mul (hc t)).smul measurable_const
  let C_mat : ℝ := ∑ r : Fin D, ∑ t : Fin D, B ^ 2 * ‖Matrix.single (n := Fin D) r t (1 : ℝ)‖
  have hint_mat : Integrable (fun ω ↦ Matrix.of fun r t : Fin D ↦
      deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
        X₀ ω r * X₀ ω t) P := by
    refine (integrable_const C_mat).mono' hM_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have h2 := deriv_two_spin_cumulant_bounds ⟪θ₀, X₀ ω⟫_ℝ
    have habs : ∀ r t : Fin D, |deriv (deriv (pseudolikCumulant spinBaseMeasure id))
        ⟪θ₀, X₀ ω⟫_ℝ * X₀ ω r * X₀ ω t| ≤ B ^ 2 := fun r t ↦ by
      rw [abs_mul, abs_mul, abs_of_pos h2.1]
      have hr : |X₀ ω r| ≤ B := (PiLp.norm_apply_le (X₀ ω) r).trans (hX_bdd ω)
      have ht : |X₀ ω t| ≤ B := (PiLp.norm_apply_le (X₀ ω) t).trans (hX_bdd ω)
      exact (mul_le_mul (mul_le_mul h2.2 hr (abs_nonneg _) zero_le_one) ht (abs_nonneg _)
        (by positivity : 0 ≤ 1 * B)).trans_eq (by ring)
    rw [congrFun hsm ω]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun t _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (habs r t) (norm_nonneg _)
  refine ⟨hint_mat, ?_⟩
  have hintF := integrable_spin_F'' P hB hX_meas hX_bdd θ₀
  have hintF_r (r : Fin D) : Integrable (fun ω ↦
      (ContinuousLinearMap.smulRight (innerSL ℝ (X₀ ω))
        (deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ •
          innerSL ℝ (X₀ ω))) (EuclideanSpace.single r 1)) P :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single r 1)).integrable_comp hintF
  have hd2 : DifferentiableAt ℝ
      (fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀)) θ₀ :=
    (hasFDerivAt_fderiv_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd
      θ₀).differentiableAt
  ext r t
  have hlhs : coordHessian (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) θ₀ r t =
      TauCeti.coordinateDeriv [r, t]
        (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) θ₀ := by
    rw [coordHessian_apply]
  have hrhs : (∫ ω, Matrix.of (fun r' t' : Fin D ↦
        deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
          X₀ ω r' * X₀ ω t') ∂P) r t =
      matEntryCLMSpin r t (∫ ω, Matrix.of (fun r' t' : Fin D ↦
        deriv (deriv (pseudolikCumulant spinBaseMeasure id)) ⟪θ₀, X₀ ω⟫_ℝ *
          X₀ ω r' * X₀ ω t') ∂P) := rfl
  have hfun : TauCeti.coordinateDeriv [t]
      (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single t (1 : ℝ))) ∘
        fderiv ℝ (pseudolikSeqPopulationLoss spinBaseMeasure id P X₀ S₀) := by
    ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
  rw [hlhs, hrhs, ← (matEntryCLMSpin r t).integral_comp_comm hint_mat,
    TauCeti.coordinateDeriv_cons, hfun,
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single t (1 : ℝ))).hasFDerivAt.comp θ₀
      hd2.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    (hasFDerivAt_fderiv_spinPseudolikPopulationLoss P hB hX_meas hS_meas hX_bdd hS_bdd θ₀).fderiv,
    ContinuousLinearMap.integral_apply hintF (EuclideanSpace.single r 1),
    ContinuousLinearMap.integral_apply (hintF_r r) (EuclideanSpace.single t 1)]
  congr 1 with ω
  rw [matEntryCLMSpin_apply, Matrix.of_apply, ContinuousLinearMap.smulRight_apply]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial]
  ring

end DominatedSpinHessian

/-! ### 3. Shared prior and $\mathbb{Z}^1$ Rademacher lattice moment helpers -/

section SharedWitnessHelpers

/-- Standard multivariate normal probability density helper on `EuclideanSpace ℝ (Fin D)`
for concrete BvM prior witnesses. -/
theorem stdGaussianPrior_props (D : ℕ) :
    let π : EuclideanSpace ℝ (Fin D) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    Measurable π ∧ (∀ θ, 0 ≤ π θ) ∧ (∫ θ, π θ = 1) ∧ (∀ θ, ContinuousAt π θ) ∧
      (∀ θ, 0 < π θ) ∧
      ((volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin D)))).withDensity
        (fun θ ↦ ENNReal.ofReal (π θ)) = stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  set π : EuclideanSpace ℝ (Fin D) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
  have hπ_eq : ∀ x : EuclideanSpace ℝ (Fin D),
      π x = (2 * Real.pi) ^ (-(Fintype.card (Fin D) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
    fun x ↦ by
      dsimp only [π]; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
      have hlin : (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin (x - 0) = x := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [inv_one, hlin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero,
        real_inner_self_eq_norm_sq]
  have hμ_std : (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin D)))).withDensity
      (fun θ ↦ ENNReal.ofReal (π θ)) = stdGaussian (EuclideanSpace ℝ (Fin D)) := by
    rw [Measure.restrict_univ, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hπ_eq x])
  have hπ_meas : Measurable π := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1
  have hπ_nn : ∀ θ : EuclideanSpace ℝ (Fin D), 0 ≤ π θ :=
    fun θ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 θ
  have hπ_cont : ∀ θ, ContinuousAt π θ := fun θ ↦
    (show Continuous π by rw [funext hπ_eq]; fun_prop).continuousAt
  have hπ_pos : ∀ θ, 0 < π θ := fun θ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      (by simp : (0 : ℝ) < (1 : Matrix (Fin D) (Fin D) ℝ).det) 0 θ
  have hπ_int1 : ∫ θ, π θ = 1 := by
    have h1 : (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) Set.univ = 1 := by
      have hstd_eq := hμ_std; rw [Measure.restrict_univ] at hstd_eq
      rw [hstd_eq]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hπ_int : Integrable π volume := ⟨hπ_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hπ_nn), h1]
      exact ENNReal.one_lt_top⟩
    have h2 := ofReal_integral_eq_lintegral_ofReal hπ_int (Eventually.of_forall hπ_nn)
    rw [h1] at h2
    simpa [ENNReal.toReal_ofReal (integral_nonneg hπ_nn)] using congrArg ENNReal.toReal h2
  exact ⟨hπ_meas, hπ_nn, hπ_int1, hπ_cont, hπ_pos, hμ_std⟩

/-- Explicit $R$-monotone zigzag bijection `ℕ ≃ (Fin 1 → ℤ)` mapping `0, 1, 2, 3, 4, …` to
`0, 1, -1, 2, -2, …`. -/
def z1ZigzagEquiv : ℕ ≃ (Fin 1 → ℤ) where
  toFun n _ := if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ))
  invFun j := if 0 < j 0 then 2 * (j 0).natAbs - 1 else 2 * (j 0).natAbs
  left_inv n := by
    by_cases h : n % 2 = 1
    · have hpos : (0 : ℤ) < (((n + 1) / 2 : ℕ) : ℤ) :=
        by exact_mod_cast (show 0 < (n + 1) / 2 by omega)
      simp only [h, ↓reduceIte, hpos, Int.natAbs_natCast]; omega
    · have hn : ¬ ((0 : ℤ) < -(((n / 2 : ℕ) : ℤ))) := by omega
      simp only [h, ↓reduceIte, hn, Int.natAbs_neg, Int.natAbs_natCast]; omega
  right_inv j := by
    ext k; rw [Fin.fin_one_eq_zero k]
    rcases Int.natAbs_eq (j 0) with hj | hj
    · by_cases ha : (j 0).natAbs = 0
      · have hj0 : j 0 = 0 := by omega
        simp [hj0]
      · have hpos : 0 < j 0 := by omega
        have hmod : (2 * (j 0).natAbs - 1) % 2 = 1 := by omega
        simp only [hpos, ↓reduceIte, hmod]; omega
    · have hnp : ¬ (0 < j 0) := by omega
      have hmod : ¬ ((2 * (j 0).natAbs) % 2 = 1) := by omega
      simp only [hnp, ↓reduceIte, hmod]; omega

@[simp, grind =] theorem z1ZigzagEquiv_apply (n : ℕ) (k : Fin 1) :
    z1ZigzagEquiv n k = if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ)) := by
  rfl

/-- Monotonicity of `n ↦ latticeSupNorm (z1ZigzagEquiv n)`. -/
theorem monotone_z1ZigzagEquiv : Monotone (fun n ↦ latticeSupNorm (z1ZigzagEquiv n)) := by
  have hsup : ∀ n, latticeSupNorm (z1ZigzagEquiv n) = (n + 1) / 2 := fun n ↦ by
    have heq : latticeSupNorm (z1ZigzagEquiv n) = (z1ZigzagEquiv n 0).natAbs := by
      rw [latticeSupNorm_def]; simp
    rw [heq, z1ZigzagEquiv_apply]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
  intro a b hab; simp only [hsup]; omega

/-- Fair coin probability measure `(2 : ℝ≥0∞)⁻¹ • Measure.count` on `Bool`. -/
def z1FairBoolMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

theorem z1FairBoolMeasure_def : z1FairBoolMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

instance instIsProbabilityMeasureZ1FairBoolMeasure : IsProbabilityMeasure z1FairBoolMeasure := ⟨by
  rw [z1FairBoolMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Product i.i.d. Rademacher base measure on `(Fin 1 → ℤ) → Bool`. -/
def z1RademacherMeasure : Measure ((Fin 1 → ℤ) → Bool) :=
  Measure.infinitePi fun _ : Fin 1 → ℤ ↦ z1FairBoolMeasure

theorem z1RademacherMeasure_def :
    z1RademacherMeasure = Measure.infinitePi fun _ : Fin 1 → ℤ ↦ z1FairBoolMeasure := by rfl

instance instIsProbabilityMeasureZ1RademacherMeasure :
    IsProbabilityMeasure z1RademacherMeasure := by
  rw [z1RademacherMeasure_def]; infer_instance

/-- `{-1, 1}`-valued i.i.d. Rademacher process on $\mathbb{Z}^1$ along `z1ZigzagEquiv`. -/
def z1RademacherProcess (i : ℕ) (ω : (Fin 1 → ℤ) → Bool) : ℝ :=
  if ω (z1ZigzagEquiv i) then 1 else -1

theorem z1RademacherProcess_def (i : ℕ) (ω : (Fin 1 → ℤ) → Bool) :
    z1RademacherProcess i ω = if ω (z1ZigzagEquiv i) then 1 else -1 := by rfl

/-- Stationarity, ergodicity, spin values, zero mean, unit second moment, pairwise
uncorrelatedness, and site-0 neighborhood formulas for `z1RademacherProcess`. -/
theorem z1Rademacher_moments :
    let v := z1ZigzagEquiv
    let P := z1RademacherMeasure
    let Y := z1RademacherProcess
    (∀ i, Measurable (Y i)) ∧
      (∀ i ω, Y i ω = -1 ∨ Y i ω = 1) ∧
      (∀ k : Fin 1, MeasurePreserving (latticeCoordShift k)
        (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω))) ∧
      (∃ k₀ : Fin 1, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω))) ∧
      (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
      (∀ i, ∫ ω, (Y i ω) ^ 2 ∂P = 1) ∧
      (∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = 0) ∧
      (latticeNeighborVec v Y 0 = fun ω ↦ WithLp.toLp 2 ![Y 1 ω, Y 2 ω]) ∧
      (latticeNeighborSum v Y 0 = fun ω ↦ Y 1 ω + Y 2 ω) := by
  let v := z1ZigzagEquiv
  let P := z1RademacherMeasure
  let Y := z1RademacherProcess
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ by
    have heq : Y i = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω ↦ ω (v i) :=
      funext fun ω ↦ z1RademacherProcess_def i ω
    rw [heq]
    exact (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply (v i))
  have hspin : ∀ i ω, Y i ω = -1 ∨ Y i ω = 1 := fun i ω ↦ by
    rw [show Y i ω = z1RademacherProcess i ω from rfl, z1RademacherProcess_def]
    split_ifs <;> simp
  let spinMap : ((Fin 1 → ℤ) → Bool) → ((Fin 1 → ℤ) → ℝ) := fun ω j ↦ if ω j then 1 else -1
  have hspin_meas : Measurable spinMap := Measurable.of_eval fun j ↦
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply j)
  have hfield_eq : (fun ω j ↦ Y (v.symm j) ω) = spinMap := by
    ext ω j; simp [Y, z1RademacherProcess_def, v, spinMap]
  have herg_base : Ergodic (latticeCoordShift (0 : Fin 1)) P := by
    have hne : ∀ n : ℕ, n ≠ 0 → n • (Pi.single 0 1 : Fin 1 → ℤ) ≠ 0 := fun n hn h0 ↦
      hn (by simpa using congr_fun h0 0)
    have hsh : latticeCoordShift (α := Bool) (0 : Fin 1) =
        MeasureTheory.coordShift (· + Pi.single 0 1) := by
      ext ω j; simp [latticeCoordShift_apply, MeasureTheory.coordShift_apply]
    rw [hsh]; change Ergodic (MeasureTheory.coordShift (· + Pi.single 0 1)) z1RademacherMeasure
    rw [z1RademacherMeasure_def]
    exact MeasureTheory.ergodic_coordShift_add_infinitePi z1FairBoolMeasure hne
  have hpush_mp : MeasurePreserving spinMap P (P.map spinMap) := ⟨hspin_meas, rfl⟩
  have hsemi : ∀ k : Fin 1, Function.Semiconj spinMap (latticeCoordShift k) (latticeCoordShift k) :=
    fun k x ↦ by ext j; simp [spinMap, latticeCoordShift_apply]
  have hmeas_lcs : Measurable (latticeCoordShift (α := ℝ) (0 : Fin 1)) := by
    rw [latticeCoordShift_def]; exact measurable_latticeShift _
  have herg_push : ∀ k : Fin 1, Ergodic (latticeCoordShift k) (P.map spinMap) := fun k ↦ by
    rw [Fin.fin_one_eq_zero k]
    exact hpush_mp.ergodic_of_ergodic_semiconj herg_base hmeas_lcs (hsemi 0)
  have hstat : ∀ k : Fin 1, MeasurePreserving (latticeCoordShift k)
      (P.map (fun ω j ↦ Y (v.symm j) ω)) (P.map (fun ω j ↦ Y (v.symm j) ω)) := by
    rw [hfield_eq]; exact fun k ↦ (herg_push k).toMeasurePreserving
  have herg : ∃ k₀ : Fin 1, Ergodic (latticeCoordShift k₀) (P.map (fun ω j ↦ Y (v.symm j) ω)) := by
    rw [hfield_eq]; exact ⟨0, herg_push 0⟩
  let toSpin : Bool → ℝ := fun b ↦ if b then 1 else -1
  have htoSpin : Measurable toSpin := measurable_of_finite _
  have hint1 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval_infinitePi (μ := fun _ : Fin 1 → ℤ ↦ z1FairBoolMeasure) (v i)
    have heq : Y i = fun ω ↦ toSpin (Function.eval (v i) ω) :=
      funext fun ω ↦ z1RademacherProcess_def i ω
    rw [heq]; change ∫ ω, toSpin (Function.eval (v i) ω) ∂z1RademacherMeasure = 0
    rw [z1RademacherMeasure_def, ← integral_map hmp.measurable.aemeasurable
      htoSpin.aestronglyMeasurable, hmp.map_eq, z1FairBoolMeasure_def, integral_smul_measure,
      integral_fintype Integrable.of_finite]
    simp [toSpin, Measure.real_def]
  have hint2 : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂P = 1 := fun i ↦ by
    have h1 : (fun ω ↦ (Y i ω) ^ 2) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      rw [show Y i ω = z1RademacherProcess i ω from rfl, z1RademacherProcess_def]
      split_ifs <;> norm_num
    rw [h1, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
  have hindep : iIndepFun Y P := by
    have hbase : iIndepFun (fun j (ω : (Fin 1 → ℤ) → Bool) ↦ ω j) P := by
      change iIndepFun (fun j (ω : (Fin 1 → ℤ) → Bool) ↦ ω j) z1RademacherMeasure
      rw [z1RademacherMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : Fin 1 → ℤ ↦ z1FairBoolMeasure)
        (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
    have hsub : iIndepFun (fun i (ω : (Fin 1 → ℤ) → Bool) ↦ toSpin (ω (v i))) P :=
      (hbase.precomp v.injective).comp (fun _ ↦ toSpin) (fun _ ↦ htoSpin)
    have hEqY : Y = fun i (ω : (Fin 1 → ℤ) → Bool) ↦ toSpin (ω (v i)) :=
      funext fun i ↦ funext fun ω ↦ z1RademacherProcess_def i ω
    rwa [hEqY]
  have hint_prod : ∀ i j, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = 0 := fun i j hij ↦ by
    have h := (hindep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hY_meas i).aestronglyMeasurable (hY_meas j).aestronglyMeasurable
    rw [h, hint1 i, hint1 j, zero_mul]
  have hv0 : v 0 = 0 := by ext k; rw [Fin.fin_one_eq_zero k]; simp [v]
  have hs0 : v.symm (v 0 + latticeUnitSteps 1 0) = 1 := by
    apply v.injective; simp only [Equiv.apply_symm_apply, hv0, zero_add]
    ext k; rw [Fin.fin_one_eq_zero k]
    rw [latticeUnitSteps_def]; simp [v]
  have hs1 : v.symm (v 0 + latticeUnitSteps 1 1) = 2 := by
    apply v.injective; simp only [Equiv.apply_symm_apply, hv0, zero_add]
    ext k; rw [Fin.fin_one_eq_zero k]
    rw [latticeUnitSteps_def]; simp [v]
  have hvec0 : latticeNeighborVec v Y 0 = fun ω ↦ WithLp.toLp 2 ![Y 1 ω, Y 2 ω] := by
    ext ω r; fin_cases r
    · simp [latticeNeighborVec_apply, hs0]
    · simp [latticeNeighborVec_apply, hs1]
  have hsum0 : latticeNeighborSum v Y 0 = fun ω ↦ Y 1 ω + Y 2 ω := by
    ext ω; rw [latticeNeighborSum_def]; simp [Fin.sum_univ_two, hs0, hs1]
  exact ⟨hY_meas, hspin, hstat, herg, hint1, hint2, hint_prod, hvec0, hsum0⟩

end SharedWitnessHelpers

end Papers.arxiv_1907_09611
