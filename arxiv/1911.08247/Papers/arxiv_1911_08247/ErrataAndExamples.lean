module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herb Kunze, Davide La Torre, Simone
   Marsiglio, "A Multicriteria Macroeconomic Model with Intertemporal Equity and Spatial
   Spillovers", arXiv:1911.08247 (v1), https://arxiv.org/abs/1911.08247. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_08247.SpatialAggregationAndExperiments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Domain Non-Vacuity Witnesses

This module formalizes:
1. Explicit counterexamples on the 3D unit ball `MeasureTheory.ballGaussGreenBundle3 0 1`
   demonstrating four mathematical discrepancies in the compiled source of Kunze, La Torre, and
   Marsiglio (`arXiv:1911.08247v1`):
   * Proposition 2 costate PDE damping sign ($-\delta_K \lambda$ instead of $+\delta_K \lambda$,
     L352), including a $\rho = 0$ witness isolating the sign discrepancy independently of the
     terminal transversality discount factor.
   * Proposition 2 terminal transversality missing the discount factor $e^{\rho T}$
     ($\lambda(x, T) = \Theta$ instead of $\lambda(x, T) = e^{\rho T}\Theta$, L356).
   * Proposition 2 sufficiency failing when $\alpha > 1$ (increasing returns to scale, omitted
     concavity hypothesis $\alpha \le 1$, L346--361).
   * Directional derivative production linearization writing $A h^\alpha$ instead of
     $\alpha A K^{\alpha - 1} h$ (L382 and L390).
2. Joint intended-domain non-vacuity witnesses on `MeasureTheory.ballGaussGreenBundle3 0 1`
   verifying that the hypotheses of the main optimality, ascent, aggregation, and goal
   programming theorems hold jointly on non-degenerate spatial economies.

## Main declarations

* `Papers.arxiv_1911_08247.IsPaperProposition2System`: literal compiled Proposition 2 system
  (L348--360) with $-\delta_K\lambda$ and $\lambda(x, T) = \Theta$.
* `Papers.arxiv_1911_08247.erratum_prop2_costate_sign_counterexample`: counterexample to
  Proposition 2 caused by the $-\delta_K\lambda$ sign discrepancy (L352).
* `Papers.arxiv_1911_08247.erratum_prop2_costate_sign_isolated_counterexample`: $\rho = 0$
  counterexample isolating the $-\delta_K\lambda$ sign discrepancy (L352) with exact terminal
  transversality $\lambda(x, T) = e^{0 \cdot T}\Theta = \Theta$.
* `Papers.arxiv_1911_08247.erratum_prop2_transversality_counterexample`: counterexample to
  Proposition 2 caused by the missing $e^{\rho T}$ factor in $\lambda(x, T) = \Theta$ (L356).
* `Papers.arxiv_1911_08247.erratum_prop2_nonconcave_alpha_counterexample`: counterexample to
  Proposition 2 for $\alpha = 2 > 1$ (L346--361).
* `Papers.arxiv_1911_08247.erratum_gateaux_derivative_production_term`: counterexample to the
  Gateaux derivative term $A h^\alpha$ vs $\alpha A K^{\alpha - 1} h$ (L382, L390).
* `Papers.arxiv_1911_08247.joint_witness_hamiltonian_and_modelI`,
  `Papers.arxiv_1911_08247.joint_witness_ascent_direction`,
  `Papers.arxiv_1911_08247.joint_witness_experimentII_and_III`: joint non-vacuity witnesses on
  `MeasureTheory.ballGaussGreenBundle3 0 1`.
-/

open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1911_08247

public section

section BallHelpers

private lemma ball3_interior_eq :
    (ballGaussGreenBundle3 0 1).interiorSet = ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [ballGaussGreenBundle3_interiorSet]

private lemma ball3_measurableSet :
    MeasurableSet (ballGaussGreenBundle3 0 1).interiorSet := by
  rw [ball3_interior_eq]
  exact measurableSet_ball

private lemma ball3_measure_lt_top :
    volume (ballGaussGreenBundle3 0 1).interiorSet < ⊤ := by
  rw [ball3_interior_eq]
  exact measure_ball_lt_top

private lemma ball3_volume_pos :
    0 < volume.real (ballGaussGreenBundle3 0 1).interiorSet := by
  rw [ball3_interior_eq, Measure.real]
  refine ENNReal.toReal_pos ?_ ?_
  · exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).ne'
  · exact measure_ball_lt_top.ne

private lemma spatialDiffusion_const {n : ℕ} (d : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialDiffusion d (fun _ s ↦ c s) x t = 0 := by
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin n), spatialGradient (fun _ s ↦ c s) y t = 0 := by
    intro y
    simp only [spatialGradient_def]
    simp
  have hflux : spatialDiffusionFlux d (fun _ s ↦ c s) t = 0 := by
    ext y
    simp [spatialDiffusionFlux_apply, hgrad y]
  simp [spatialDiffusion_apply, fderivDivergence_apply, hflux]

private lemma spatialDiffusionFlux_const_inner {n : ℕ} (d : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → ℝ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪spatialDiffusionFlux d (fun _ s ↦ c s) t x, v⟫_ℝ = 0 := by
  have hgrad : spatialGradient (fun _ s ↦ c s) x t = 0 := by
    simp only [spatialGradient_def]
    simp
  simp [spatialDiffusionFlux_apply, hgrad]

end BallHelpers

section CompiledSourceErrata

variable {n : ℕ}

/-- Literal compiled Proposition 2 Hamiltonian system (`arXiv:1911.08247v1`, L348–360) with
the paper's $-\delta_K\lambda$ costate damping sign (L352) and $\lambda(x, T) = \Theta$
terminal transversality condition (L356). -/
def IsPaperProposition2System (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α Θ : ℝ) (K₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (K C lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ lam x t)) ∧
  (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ lam x t) (Icc 0 T)) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s ↦ lam x s)
      (ρ * lam x t - spatialDiffusion d lam x t -
        lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t) t) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, HasDerivAt U (lam x t) (C x t)) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
    ⟪spatialDiffusionFlux d lam t x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ x ∈ D.interiorSet, lam x T = Θ)

/-- **Erratum 1 Counterexample (`arXiv:1911.08247v1`, Proposition 2, L352)**:
On `D = ballGaussGreenBundle3 0 1` with $T = 1, \rho = 2, A = 1, \delta_K = 1, \alpha = 1,
\Theta = 1, U(C) = C, K_0(x) = 2$, the triple $(K(x, t) = 2 - t, C \equiv 1, \lambda \equiv 1)$
satisfies every equation of `IsPaperProposition2System` (because $\rho - A - \delta_K =
2 - 1 - 1 = 0$), yet the feasible competitor $(C' \equiv 0, K' \equiv 2)$ attains a strictly
higher scalarized objective $J_1 + \Theta J_2$. -/
theorem erratum_prop2_costate_sign_counterexample :
    let D := ballGaussGreenBundle3 0 1
    let C : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ 2 - t
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    let C' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 0
    let K' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 2
    IsPaperProposition2System D 1 2 (fun _ ↦ 1) id 1 1 1 1 (fun _ ↦ 2) K C lam ∧
      IsParabolicNeumannSolution D 1 (fun _ ↦ 1) (ramseyNetProduction 1 1 1) (fun _ ↦ 2) K' C' ∧
      modelIScalarizedObjective D 1 2 id 1 (C, K) <
        modelIScalarizedObjective D 1 2 id 1 (C', K') := by
  intro D C K lam C' K'
  have hV_pos : 0 < volume.real D.interiorSet := ball3_volume_pos
  refine ⟨⟨isParabolicNeumannSolution_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩,
      isParabolicNeumannSolution_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _; exact contDiff_const
  · intro _ _; exact (continuous_const.sub continuous_id).continuousOn
  · intro x _ t _
    have hd : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      convert (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t) using 1
      · ext s; simp
      · norm_num
    convert hd using 1
    rw [spatialDiffusion_const]
    simp [C, K]
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun s ↦ 2 - s) t x _
  · intro _ _; simp [K]
  · intro _ _; exact contDiff_const
  · intro _ _; exact continuousOn_const
  · intro x _ t _
    convert hasDerivAt_const t (1 : ℝ) using 1
    rw [spatialDiffusion_const]
    simp [lam, K]
    norm_num
  · intro _ _ _ _; simpa [lam] using hasDerivAt_id (1 : ℝ)
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun _ ↦ 1) t x _
  · intro _ _; simp [lam]
  · intro _ _; exact contDiff_const
  · intro _ _; exact continuousOn_const
  · intro x _ t _
    convert hasDerivAt_const t (2 : ℝ) using 1
    rw [spatialDiffusion_const]
    simp [C', K']
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun _ ↦ 2) t x _
  · intro _ _; simp [K']
  · simp only [modelIScalarizedObjective_def, discountedUtilityCriterion_def,
      terminalCapitalCriterion_def, C, K, C', K', id_eq, setIntegral_const,
      smul_eq_mul, Measure.real, mul_zero, zero_mul, intervalIntegral.integral_zero,
      zero_add, one_mul]
    have hJ1 : (∫ t in (0 : ℝ)..1, (volume D.interiorSet).toReal * 1 * Real.exp (-2 * t)) =
        (volume D.interiorSet).toReal * ∫ t in (0 : ℝ)..1, Real.exp (-2 * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hint_lt : (∫ t in (0 : ℝ)..1, Real.exp (-2 * t)) < 1 := by
      have hcont : Continuous (fun t : ℝ ↦ Real.exp (-2 * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hsplit :
          (∫ t in (0 : ℝ)..1, Real.exp (-2 * t)) =
            (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-2 * t)) +
              (∫ t in (1 / 2 : ℝ)..1, Real.exp (-2 * t)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 (1 / 2))
          (hcont.intervalIntegrable (1 / 2) 1)).symm
      have h1 : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-2 * t)) ≤ (1 / 2 : ℝ) := by
        have hle : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-2 * t)) ≤
            ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 (1 / 2))
            intervalIntegrable_const fun t ht ↦ Real.exp_le_one_iff.mpr (by linarith [ht.1])
        simpa using hle
      have h2 : (∫ t in (1 / 2 : ℝ)..1, Real.exp (-2 * t)) ≤
          (1 / 2 : ℝ) * Real.exp (-1) := by
        have hle : (∫ t in (1 / 2 : ℝ)..1, Real.exp (-2 * t)) ≤
            ∫ _ in (1 / 2 : ℝ)..1, Real.exp (-1) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable (1 / 2) 1)
            intervalIntegrable_const fun t ht ↦ Real.exp_le_exp.mpr (by linarith [ht.1])
        have hc : (∫ _ in (1 / 2 : ℝ)..1, Real.exp (-1)) = (1 / 2 : ℝ) * Real.exp (-1) := by
          simp [smul_eq_mul]; norm_num
        linarith
      have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    rw [hJ1]
    have hV_real : 0 < (volume D.interiorSet).toReal := hV_pos
    have h1 : (volume D.interiorSet).toReal * ∫ t in (0 : ℝ)..1, Real.exp (-2 * t) <
        (volume D.interiorSet).toReal * 1 :=
      mul_lt_mul_of_pos_left hint_lt hV_real
    linarith

/-- **Isolated Costate-Sign Counterexample (`arXiv:1911.08247v1`, Prop. 2, L352, $\rho = 0$)**:
At discount rate $\rho = 0$, the terminal transversality condition $\lambda(x, T) = \Theta$ agrees
with the corrected condition $e^{\rho T}\Theta = \Theta$, isolating the $-\delta_K \lambda$ sign
discrepancy in L352 independently of L356. On `D = ballGaussGreenBundle3 0 1` with $T = 1$,
$\rho = 0$, $A = 0$, $\delta_K = 1$, $\alpha = 1$, $\Theta = 1$, $U(C) = 4C - \frac{1}{2}C^2$,
$K_0(x) = 10$, the positive triple $(C(x, t) = 4 - e^{1 - t}, K(x, t) = (14 + e t)e^{-t} - 4,
\lambda(x, t) = e^{1 - t})$ solves `IsPaperProposition2System` with $\lambda(x, 1) = e^{0 \cdot 1}
\cdot 1 = 1$, yet $(C' \equiv 3, K'(x, t) = 13 e^{-t} - 3)$ attains a strictly larger objective. -/
theorem erratum_prop2_costate_sign_isolated_counterexample :
    let D := ballGaussGreenBundle3 0 1
    let U : ℝ → ℝ := fun c ↦ 4 * c - (1 / 2 : ℝ) * c ^ 2
    let C : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ 4 - Real.exp (1 - t)
    let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ t ↦ (14 + Real.exp 1 * t) * Real.exp (-t) - 4
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ Real.exp (1 - t)
    let C' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 3
    let K' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ 13 * Real.exp (-t) - 3
    (∀ x ∈ D.interiorSet, lam x 1 = Real.exp (0 * 1) * 1) ∧
      IsPaperProposition2System D 1 0 (fun _ ↦ 1) U 0 1 1 1 (fun _ ↦ 10) K C lam ∧
      IsParabolicNeumannSolution D 1 (fun _ ↦ 1) (ramseyNetProduction 0 1 1) (fun _ ↦ 10) K' C' ∧
      modelIScalarizedObjective D 1 0 U 1 (C, K) <
        modelIScalarizedObjective D 1 0 U 1 (C', K') := by
  intro D U C K lam C' K'
  have hvol_pos : 0 < volume.real D.interiorSet := ball3_volume_pos
  refine ⟨fun _ _ ↦ by simp [lam], ?_, ?_, ?_⟩
  · refine ⟨isParabolicNeumannSolution_iff.mpr ⟨fun _ _ ↦ contDiff_const,
      fun _ _ ↦ (by fun_prop :
        Continuous fun t : ℝ ↦ (14 + Real.exp 1 * t) * Real.exp (-t) - 4).continuousOn,
      fun x _ t _ ↦ ?_,
      fun t _ x _ ↦ spatialDiffusionFlux_const_inner _
        (fun s ↦ (14 + Real.exp 1 * s) * Real.exp (-s) - 4) t x _,
      fun _ _ ↦ by simp [K]; norm_num⟩,
      fun _ _ ↦ contDiff_const,
      fun _ _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1 - t)).continuousOn,
      fun x _ t _ ↦ ?_, fun x _ t _ ↦ ?_,
      fun t _ x _ ↦ spatialDiffusionFlux_const_inner _ (fun s ↦ Real.exp (1 - s)) t x _,
      fun _ _ ↦ by simp [lam]⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ 14 + Real.exp 1 * s) (0 + Real.exp 1 * 1) t :=
        (hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul (Real.exp 1))
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      convert (h1.mul h2).sub (hasDerivAt_const t (4 : ℝ)) using 1
      rw [spatialDiffusion_const, ramseyNetProduction_apply]
      have hexp : Real.exp 1 * Real.exp (-t) = Real.exp (1 - t) := by
        rw [← Real.exp_add]; ring_nf
      simp only [K, C]; linarith
    · have hlam : HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s)) (Real.exp (1 - t) * (0 - 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp
      convert hlam using 1
      rw [spatialDiffusion_const]; simp only [lam]; ring
    · have hU' : HasDerivAt (fun c : ℝ ↦ 4 * c - (1 / 2 : ℝ) * c ^ 2)
          (4 * 1 - (1 / 2 : ℝ) * (2 * (C x t) ^ (2 - 1))) (C x t) :=
        ((hasDerivAt_id (C x t)).const_mul 4).sub
          ((hasDerivAt_pow 2 (C x t)).const_mul (1 / 2 : ℝ))
      convert hU' using 1; simp only [C, lam]; ring
  · rw [isParabolicNeumannSolution_iff]
    refine ⟨fun _ _ ↦ contDiff_const,
      fun _ _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ 13 * Real.exp (-t) - 3).continuousOn,
      fun x _ t _ ↦ ?_,
      fun t _ x _ ↦ spatialDiffusionFlux_const_inner _ (fun s ↦ 13 * Real.exp (-s) - 3) t x _,
      fun _ _ ↦ by simp [K']; norm_num⟩
    have hK' : HasDerivAt (fun s : ℝ ↦ 13 * Real.exp (-s) - 3)
        (13 * (Real.exp (-t) * (-1)) - 0) t :=
      (((hasDerivAt_id t).neg.exp).const_mul 13).sub (hasDerivAt_const t 3)
    convert hK' using 1
    rw [spatialDiffusion_const, ramseyNetProduction_apply]; simp only [K', C']; ring
  · simp only [modelIScalarizedObjective_def, discountedUtilityCriterion_def,
      terminalCapitalCriterion_def, neg_zero, zero_mul, Real.exp_zero, mul_one, one_mul,
      setIntegral_const, smul_eq_mul, K, K', C, C', U]
    have hU : ∀ t : ℝ, 4 * (4 - Real.exp (1 - t)) - (1 / 2 : ℝ) * (4 - Real.exp (1 - t)) ^ 2 =
        8 - (1 / 2 : ℝ) * Real.exp (2 - 2 * t) := fun t ↦ by
      have hsq : Real.exp (1 - t) ^ 2 = Real.exp (2 - 2 * t) := by
        rw [sq, ← Real.exp_add]; ring_nf
      nlinarith
    simp_rw [hU, intervalIntegral.integral_const_mul]
    have hI1 : (∫ t in (0 : ℝ)..1, (8 - (1 / 2 : ℝ) * Real.exp (2 - 2 * t))) =
        (33 / 4 : ℝ) - (1 / 4 : ℝ) * Real.exp 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ 8 * s + (1 / 4 : ℝ) * Real.exp (2 - 2 * s))
            (8 - (1 / 2 : ℝ) * Real.exp (2 - 2 * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (8 : ℝ) * s) (8 * 1) t := (hasDerivAt_id t).const_mul 8
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (2 - 2 * s))
            ((1 / 4 : ℝ) * (Real.exp (2 - 2 * t) * (0 - 2 * 1))) t :=
          (((hasDerivAt_const t (2 : ℝ)).sub
            ((hasDerivAt_id t).const_mul 2)).exp).const_mul (1 / 4 : ℝ)
        convert h1.add h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop :
          Continuous fun t : ℝ ↦ 8 - (1 / 2 : ℝ) * Real.exp (2 - 2 * t)).intervalIntegrable 0 1)]
      norm_num
    have hI2 : (∫ _ in (0 : ℝ)..1, (4 * (3 : ℝ) - (1 / 2 : ℝ) * 3 ^ 2)) = (15 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const]; norm_num
    rw [hI1, hI2]
    have hexp1_mul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have hlo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (729 / 100 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have hinv : Real.exp (-1) < (10 / 27 : ℝ) := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith
    have hdiff :
        ((33 / 4 : ℝ) - (1 / 4 : ℝ) * Real.exp 2) + ((14 + Real.exp 1 * 1) * Real.exp (-1) - 4) <
        (15 / 2 : ℝ) + (13 * Real.exp (-1) - 3) := by nlinarith
    nlinarith

/-- **Erratum 2 Counterexample (`arXiv:1911.08247v1`, Proposition 2, L356)**:
On `D = ballGaussGreenBundle3 0 1` with $T = 1, \rho = 2, A = 0, \delta_K = 0, \alpha = 1,
\Theta = 1, U(C) = C - \frac{1}{4}C^2, K_0(x) = 2$, the triple
$K(x, t) = 2 - 2t + e^{2(t - 1)} - e^{-2}$, $C(x, t) = 2(1 - e^{2(t - 1)})$,
$\lambda(x, t) = e^{2(t - 1)}$ satisfies every equation of Proposition 2 including the
compiled terminal condition $\lambda(x, 1) = \Theta = 1$ (missing the $e^{\rho T} = e^2$
discount factor), yet $(C' \equiv 0, K' \equiv 2)$ attains a strictly higher objective. -/
theorem erratum_prop2_transversality_counterexample :
    let D := ballGaussGreenBundle3 0 1
    let U : ℝ → ℝ := fun c ↦ c - (1 / 4 : ℝ) * c ^ 2
    let C : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ 2 * (1 - Real.exp (2 * (t - 1)))
    let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ t ↦ 2 - 2 * t + Real.exp (2 * (t - 1)) - Real.exp (-2)
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ Real.exp (2 * (t - 1))
    let C' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 0
    let K' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 2
    IsPaperProposition2System D 1 2 (fun _ ↦ 1) U 0 0 1 1 (fun _ ↦ 2) K C lam ∧
      IsParabolicNeumannSolution D 1 (fun _ ↦ 1) (ramseyNetProduction 0 0 1) (fun _ ↦ 2) K' C' ∧
      modelIScalarizedObjective D 1 2 U 1 (C, K) <
        modelIScalarizedObjective D 1 2 U 1 (C', K') := by
  intro D U C K lam C' K'
  have hV_pos : 0 < volume.real D.interiorSet := ball3_volume_pos
  have hexp_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (2 * (s - 1))) (2 * Real.exp (2 * (t - 1))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t := by
      convert ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).const_mul (2 : ℝ) using 1
      · ext s; simp
      · ring
    convert h1.exp using 1
    ring
  refine ⟨⟨isParabolicNeumannSolution_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩,
      isParabolicNeumannSolution_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _; exact contDiff_const
  · intro _ _
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).add
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).sub continuous_const).continuousOn
  · intro x _ t _
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (-2) t := by
      convert (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 : ℝ)) using 1
      · ext s; simp
      · ring
    have hd := (hlin.add (hexp_deriv t)).sub (hasDerivAt_const t (Real.exp (-2)))
    convert hd using 1
    rw [spatialDiffusion_const]
    simp only [ramseyNetProduction_apply, C, K]
    ring
  · intro t _ x _
    exact spatialDiffusionFlux_const_inner _
      (fun s ↦ 2 - 2 * s + Real.exp (2 * (s - 1)) - Real.exp (-2)) t x _
  · intro _ _; simp [K]
  · intro _ _; exact contDiff_const
  · intro _ _
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  · intro x _ t _
    convert hexp_deriv t using 1
    rw [spatialDiffusion_const]
    simp only [lam]
    ring
  · intro x _ t _
    have hU_deriv : HasDerivAt U (1 - (1 / 2 : ℝ) * C x t) (C x t) := by
      have hsq : HasDerivAt (fun c : ℝ ↦ c ^ 2) (2 * C x t) (C x t) := by
        simpa using hasDerivAt_pow 2 (C x t)
      have h1 : HasDerivAt (fun c : ℝ ↦ c - (1 / 4 : ℝ) * c ^ 2)
          (1 - (1 / 4 : ℝ) * (2 * C x t)) (C x t) :=
        (hasDerivAt_id (C x t)).sub (hsq.const_mul (1 / 4 : ℝ))
      convert h1 using 1
      ring
    convert hU_deriv using 1
    simp only [C, lam]
    ring
  · intro t _ x _
    exact spatialDiffusionFlux_const_inner _ (fun s ↦ Real.exp (2 * (s - 1))) t x _
  · intro _ _; simp [lam]
  · intro _ _; exact contDiff_const
  · intro _ _; exact continuousOn_const
  · intro x _ t _
    convert hasDerivAt_const t (2 : ℝ) using 1
    rw [spatialDiffusion_const]
    simp [C', K']
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun _ ↦ 2) t x _
  · intro _ _; simp [K']
  · simp only [modelIScalarizedObjective_def, discountedUtilityCriterion_def,
      terminalCapitalCriterion_def, C, K, C', K', setIntegral_const,
      smul_eq_mul, Measure.real]
    have hU0 : U 0 = 0 := by simp [U]
    simp only [hU0, mul_zero, zero_mul, intervalIntegral.integral_zero, zero_add, one_mul]
    have hJ1 :
        (∫ t in (0 : ℝ)..1,
          (volume D.interiorSet).toReal * U (2 * (1 - Real.exp (2 * (t - 1)))) *
            Real.exp (-2 * t)) =
        (volume D.interiorSet).toReal *
          ∫ t in (0 : ℝ)..1, U (2 * (1 - Real.exp (2 * (t - 1)))) * Real.exp (-2 * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hint_le :
        (∫ t in (0 : ℝ)..1, U (2 * (1 - Real.exp (2 * (t - 1)))) * Real.exp (-2 * t)) ≤ 1 := by
      have hcont : Continuous
          (fun t : ℝ ↦ U (2 * (1 - Real.exp (2 * (t - 1)))) * Real.exp (-2 * t)) := by
        unfold U
        fun_prop
      have hle1 : ∀ t ∈ Icc (0 : ℝ) 1,
          U (2 * (1 - Real.exp (2 * (t - 1)))) * Real.exp (-2 * t) ≤ 1 := by
        intro t ht
        have hU_le : U (2 * (1 - Real.exp (2 * (t - 1)))) ≤ 1 := by
          simp only [U]
          nlinarith [sq_nonneg (1 - (2 * (1 - Real.exp (2 * (t - 1)))) / 2)]
        have hdisc_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
        have hdisc_pos : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
        nlinarith
      have h1 :
          (∫ t in (0 : ℝ)..1, U (2 * (1 - Real.exp (2 * (t - 1)))) * Real.exp (-2 * t)) ≤
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
          intervalIntegrable_const hle1
      have hconst : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
      linarith
    rw [hJ1]
    have hKT_lt : 2 - 2 * (1 : ℝ) + Real.exp (2 * ((1 : ℝ) - 1)) - Real.exp (-2) < 1 := by
      have hpos : 0 < Real.exp (-2) := Real.exp_pos _
      norm_num
      linarith
    have hV_real : 0 < (volume D.interiorSet).toReal := hV_pos
    have h1 : (volume D.interiorSet).toReal *
        (∫ t in (0 : ℝ)..1, U (2 * (1 - Real.exp (2 * (t - 1)))) * Real.exp (-2 * t)) ≤
        (volume D.interiorSet).toReal * 1 :=
      mul_le_mul_of_nonneg_left hint_le hV_real.le
    have h2 : (volume D.interiorSet).toReal *
        (2 - 2 * (1 : ℝ) + Real.exp (2 * ((1 : ℝ) - 1)) - Real.exp (-2)) <
        (volume D.interiorSet).toReal * 1 :=
      mul_lt_mul_of_pos_left hKT_lt hV_real
    linarith

/-- **Erratum 3 Counterexample (`arXiv:1911.08247v1`, Proposition 2, L346–361)**:
When $\alpha = 2 > 1$ (increasing returns to scale), $K \mapsto A K^2$ is convex rather than
concave, so a solution of the **corrected** Pontryagin Hamiltonian system
(`IsCurrentHamiltonianSystem`) need not maximize the scalarized objective. On
`D = ballGaussGreenBundle3 0 1` with $T = 16/17, \rho = 2, A = 1, \delta_K = 0, \alpha = 2,
\Theta = 1, U(C) = e^{32/17} C, K_0(x) = 1$, the steady state $(K \equiv 1, C \equiv 1,
\lambda \equiv e^{32/17})$ solves `IsCurrentHamiltonianSystem`, yet $(C' \equiv 0,
K'(x, t) = (1 - t)^{-1})$ attains a strictly higher objective. -/
theorem erratum_prop2_nonconcave_alpha_counterexample :
    let D := ballGaussGreenBundle3 0 1
    let U : ℝ → ℝ := fun c ↦ Real.exp (32 / 17) * c
    let C : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ Real.exp (32 / 17)
    let C' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 0
    let K' : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ (1 - t)⁻¹
    IsCurrentHamiltonianSystem D (16 / 17) 2 (fun _ ↦ 1) U 1 0 2 1 (fun _ ↦ 1) K C lam ∧
      IsParabolicNeumannSolution D (16 / 17) (fun _ ↦ 1) (ramseyNetProduction 1 0 2) (fun _ ↦ 1)
        K' C' ∧
      modelIScalarizedObjective D (16 / 17) 2 U 1 (C, K) <
        modelIScalarizedObjective D (16 / 17) 2 U 1 (C', K') := by
  intro D U C K lam C' K'
  have hV_pos : 0 < volume.real D.interiorSet := ball3_volume_pos
  rw [isCurrentHamiltonianSystem_def, isParabolicNeumannSolution_iff,
    isParabolicNeumannSolution_iff]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _; exact contDiff_const
  · intro _ _; exact continuousOn_const
  · intro x _ t _
    convert hasDerivAt_const t (1 : ℝ) using 1
    rw [spatialDiffusion_const]
    simp [C, K]
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun _ ↦ 1) t x _
  · intro _ _; simp [K]
  · intro _ _; exact contDiff_const
  · intro _ _; exact continuousOn_const
  · intro x _ t _
    convert hasDerivAt_const t (Real.exp (32 / 17)) using 1
    rw [spatialDiffusion_const]
    simp only [lam, K]
    ring
  · intro x _ t _
    simpa [U, lam] using (hasDerivAt_id (C x t)).const_mul (Real.exp (32 / 17))
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun _ ↦ Real.exp (32 / 17)) t x _
  · intro _ _
    simp only [lam]
    norm_num
  · intro _ _; exact contDiff_const
  · intro _ _
    refine ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_
    linarith [ht.2]
  · intro x _ t ht
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · ext s; simp
      · norm_num
    have hd := hsub.inv hne
    convert hd using 1
    rw [spatialDiffusion_const]
    simp only [ramseyNetProduction_apply, C', K', Real.rpow_two]
    field_simp [hne]
    ring
  · intro t _ x _; exact spatialDiffusionFlux_const_inner _ (fun s ↦ (1 - s)⁻¹) t x _
  · intro _ _; simp [K']
  · simp only [modelIScalarizedObjective_def, discountedUtilityCriterion_def,
      terminalCapitalCriterion_def, U, C, K, C', K', setIntegral_const,
      smul_eq_mul, Measure.real, mul_zero, zero_mul, intervalIntegral.integral_zero, zero_add,
      one_mul]
    have hJ1 :
        (∫ t in (0 : ℝ)..(16 / 17 : ℝ),
          (volume D.interiorSet).toReal * (Real.exp (32 / 17) * 1) * Real.exp (-2 * t)) =
        (volume D.interiorSet).toReal * Real.exp (32 / 17) *
          ∫ t in (0 : ℝ)..(16 / 17 : ℝ), Real.exp (-2 * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hint_le : (∫ t in (0 : ℝ)..(16 / 17 : ℝ), Real.exp (-2 * t)) ≤ (16 / 17 : ℝ) := by
      have h1 : (∫ t in (0 : ℝ)..(16 / 17 : ℝ), Real.exp (-2 * t)) ≤
          ∫ _ in (0 : ℝ)..(16 / 17 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).intervalIntegrable 0 (16 / 17))
          intervalIntegrable_const fun t ht ↦ Real.exp_le_one_iff.mpr (by linarith [ht.1])
      simpa using h1
    have hexp_lt16 : Real.exp (32 / 17) < 16 := by
      have h1 : Real.exp (32 / 17) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      have hhalf : Real.exp (1 / 2) < 2 := by
        have hlin : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
          linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
        have hneg : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
          rw [← Real.exp_neg]; norm_num
        rw [hneg] at hlin
        have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
        have hmul := mul_lt_mul_of_pos_left hlin hpos
        rw [mul_inv_cancel₀ hpos.ne'] at hmul
        linarith
      have h2 : Real.exp 2 = (Real.exp (1 / 2)) ^ 4 := by
        have heq2 : (2 : ℝ) = (4 : ℕ) * (1 / 2 : ℝ) := by norm_num
        conv_lhs => rw [heq2, Real.exp_nat_mul]
      have hpow : (Real.exp (1 / 2)) ^ 4 < (2 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hhalf (Real.exp_pos _).le (by norm_num)
      linarith
    rw [hJ1]
    have hKT' : (1 - (16 / 17 : ℝ))⁻¹ = (17 : ℝ) := by norm_num
    rw [hKT']
    have hV_real : 0 < (volume D.interiorSet).toReal := hV_pos
    have hexp_pos : 0 < Real.exp (32 / 17) := Real.exp_pos _
    have h1 : (volume D.interiorSet).toReal * Real.exp (32 / 17) *
        ∫ t in (0 : ℝ)..(16 / 17 : ℝ), Real.exp (-2 * t) ≤
        (volume D.interiorSet).toReal * Real.exp (32 / 17) * (16 / 17 : ℝ) :=
      mul_le_mul_of_nonneg_left hint_le (mul_nonneg hV_real.le hexp_pos.le)
    nlinarith

/-- **Erratum 4 Verification (`arXiv:1911.08247v1`, L382)**:
In the directional derivative $J'(K; h)$ (L382), the compiled source writes the nonlinear term
$A h^\alpha$ instead of the Gateaux derivative $\alpha A K^{\alpha - 1} h$. For $A = 1, \alpha = 2,
K = 1, h = 1$, $A h^\alpha = 1 \ne 2 = \alpha A K^{\alpha - 1} h$. -/
theorem erratum_gateaux_derivative_production_term :
    let A : ℝ := 1
    let α : ℝ := 2
    let K : ℝ := 1
    let h : ℝ := 1
    A * h ^ α ≠ α * A * K ^ (α - 1) * h := by
  norm_num

end CompiledSourceErrata

section IntendedDomainWitnesses

/-- **Joint Non-Vacuity Witness 1 (Pontryagin Hamiltonian Sufficiency & Models I–III)**:
On `D = ballGaussGreenBundle3 0 1` with $T = 1, \rho = 0.99, A = 1, \delta_K = 0.01, \alpha = 1,
\Theta = e^{-0.99}, U(C) = C, K_0(x) = 2$, the trajectory
$K(x, t) = \frac{100}{99} + \frac{98}{99} e^{0.99 t}$, $C(x, t) \equiv 1$, $\lambda(x, t) \equiv 1$
jointly satisfies `IsCurrentHamiltonianSystem`, Model I scalarized optimality
(`isMaxOn_modelIScalarizedObjective_of_isCurrentHamiltonianSystem`), Model II $\epsilon$-constraint
feasibility, and Model III goal programming feasibility with zero deviations. -/
theorem joint_witness_hamiltonian_and_modelI :
    let D := ballGaussGreenBundle3 0 1
    let C : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ t ↦ (100 / 99 : ℝ) + (98 / 99 : ℝ) * Real.exp ((99 / 100 : ℝ) * t)
    let lam : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
    IsCurrentHamiltonianSystem D 1 (99 / 100) (fun _ ↦ 1) id 1 (1 / 100) 1
        (Real.exp (-(99 / 100))) (fun _ ↦ 2) K C lam ∧
      (C, K) ∈ modelIIUtilityFeasible D 1 (fun _ ↦ 1) (ramseyNetProduction 1 (1 / 100) 1)
        (fun _ ↦ 2) 0 ∧
      isModelIIIGoalFeasible D 1 (99 / 100) (fun _ ↦ 1) id (ramseyNetProduction 1 (1 / 100) 1)
        (fun _ ↦ 2) (terminalCapitalCriterion D 1 C K)
        (discountedUtilityCriterion D 1 (99 / 100) id C K) C K ⟨fun _ ↦ 0, fun _ ↦ 0⟩ := by
  intro D C K lam
  have hsol : IsParabolicNeumannSolution D 1 (fun _ ↦ 1) (ramseyNetProduction 1 (1 / 100) 1)
      (fun _ ↦ 2) K C := by
    rw [isParabolicNeumannSolution_iff]
    refine ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ ?_, fun x _ t _ ↦ ?_, fun t _ x _ ↦ ?_,
      fun _ _ ↦ ?_⟩
    · exact (continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((99 / 100 : ℝ) * s))
          (Real.exp ((99 / 100 : ℝ) * t) * (99 / 100 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (99 / 100 : ℝ)).exp
      have hd := (hasDerivAt_const t (100 / 99 : ℝ)).add (hexp.const_mul (98 / 99 : ℝ))
      convert hd using 1
      rw [spatialDiffusion_const]
      simp only [ramseyNetProduction_apply, Real.rpow_one, C, K]
      ring
    · exact spatialDiffusionFlux_const_inner _
        (fun s ↦ (100 / 99 : ℝ) + (98 / 99 : ℝ) * Real.exp ((99 / 100 : ℝ) * s)) t x _
    · simp [K]; norm_num
  have hham : IsCurrentHamiltonianSystem D 1 (99 / 100) (fun _ ↦ 1) id 1 (1 / 100) 1
      (Real.exp (-(99 / 100))) (fun _ ↦ 2) K C lam := by
    rw [isCurrentHamiltonianSystem_def]
    refine ⟨hsol, fun _ _ ↦ contDiff_const, fun _ _ ↦ continuousOn_const,
      fun x _ t _ ↦ ?_, fun _ _ _ _ ↦ by simpa [lam] using hasDerivAt_id (1 : ℝ),
      fun t _ x _ ↦ spatialDiffusionFlux_const_inner _ (fun _ ↦ 1) t x _, fun _ _ ↦ ?_⟩
    · convert hasDerivAt_const t (1 : ℝ) using 1
      rw [spatialDiffusion_const]
      simp [lam, K]
      ring
    · simp only [lam]
      rw [← Real.exp_add]
      norm_num
  have hKT_nonneg : 0 ≤ terminalCapitalCriterion D 1 C K := by
    rw [terminalCapitalCriterion_def]
    refine setIntegral_nonneg ball3_measurableSet fun x _ ↦ ?_
    simp only [K]
    have hexp_pos : 0 < Real.exp ((99 / 100 : ℝ) * 1) := Real.exp_pos _
    linarith
  have hgp : isModelIIIGoalFeasible D 1 (99 / 100) (fun _ ↦ 1) id
      (ramseyNetProduction 1 (1 / 100) 1) (fun _ ↦ 2) (terminalCapitalCriterion D 1 C K)
      (discountedUtilityCriterion D 1 (99 / 100) id C K) C K ⟨fun _ ↦ 0, fun _ ↦ 0⟩ := by
    rw [isModelIIIGoalFeasible_def, isGoalProgramFeasible_def]
    exact ⟨mem_parabolicFeasibleSet_iff.mpr hsol, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i <;> simp⟩
  exact ⟨hham, mem_modelIIUtilityFeasible_iff.mpr ⟨hsol, hKT_nonneg⟩, hgp⟩

/-- **Joint Non-Vacuity Witness 2 (Proposition 3 Ascent Direction on `ballGaussGreenBundle3 0 1`)**:
On `D = ballGaussGreenBundle3 0 1` with $T = 1, \rho = 0, A = 1, \delta_K = 1, \alpha = 1,
\Theta = 2, U'(C) = 1 + C$, and $K_n(x, t) \equiv 2$, the perturbation $h(x, t) = t$ satisfies
`IsAscentDirection` jointly on `D` and achieves strictly positive directional derivative
$J'(K_n; h) = \mathrm{vol}(B_1(0)) > 0$. -/
theorem joint_witness_ascent_direction :
    let D := ballGaussGreenBundle3 0 1
    let U' : ℝ → ℝ := fun c ↦ 1 + c
    let K_n : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 2
    let h : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ t
    IsAscentDirection D 1 0 (fun _ ↦ 1) U' 1 1 1 2 K_n h ∧
      0 < reducedGateauxDeriv D 1 0 (fun _ ↦ 1) U' 1 1 1 2 K_n h := by
  intro D U' K_n h
  have hV_pos : 0 < volume.real D.interiorSet := ball3_volume_pos
  have hC_val : ∀ x t, eliminatedConsumption (fun _ ↦ 1) 1 1 1 K_n x t = 0 := by
    intro x t
    simp only [eliminatedConsumption_apply, K_n]
    have h0 : deriv (fun _ : ℝ ↦ (2 : ℝ)) t = 0 := deriv_const t (2 : ℝ)
    rw [h0, spatialDiffusion_const]
    norm_num
  have hasc : IsAscentDirection D 1 0 (fun _ ↦ 1) U' 1 1 1 2 K_n h := by
    rw [isAscentDirection_def]
    refine ⟨fun x _ t _ ↦ ?_, fun _ _ ↦ continuous_id.continuousOn,
      fun _ _ t _ ↦ (hasDerivAt_id t).differentiableAt,
      fun x _ ↦
        ((continuous_const (y := (1 : ℝ))).congr fun t ↦
          (by simp [h, deriv_id''] : (1 : ℝ) = deriv (fun s : ℝ ↦ h x s) t)).intervalIntegrable
          0 1,
      fun _ _ ↦ rfl⟩
    have h_deriv : deriv (fun s : ℝ ↦ h x s) t = 1 := by
      simp [h, deriv_id'']
    rw [h_deriv, spatialDiffusion_const, hC_val x t]
    simp only [U', K_n, h]
    norm_num
  have hint_lhs : IntervalIntegrable
      (fun t ↦
        (∫ x in D.interiorSet,
          U' (eliminatedConsumption (fun _ ↦ 1) 1 1 1 K_n x t) *
            (-deriv (fun s ↦ h x s) t + spatialDiffusion (fun _ ↦ 1) h x t +
              1 * 1 * (K_n x t) ^ ((1 : ℝ) - 1) * h x t - 1 * h x t)) *
          Real.exp (-0 * t))
      volume 0 1 := by
    have hcongr :
        (fun t : ℝ ↦
          (∫ x in D.interiorSet,
            U' (eliminatedConsumption (fun _ ↦ 1) 1 1 1 K_n x t) *
              (-deriv (fun s ↦ h x s) t + spatialDiffusion (fun _ ↦ 1) h x t +
                1 * 1 * (K_n x t) ^ ((1 : ℝ) - 1) * h x t - 1 * h x t)) *
            Real.exp (-0 * t)) =
        fun t : ℝ ↦
          (∫ _ in D.interiorSet,
            U' 0 * (-1 + 0 + 1 * 1 * (2 : ℝ) ^ ((1 : ℝ) - 1) * t - 1 * t)) *
            Real.exp (-0 * t) := by
      ext t
      simp only [h, deriv_id'', hC_val, spatialDiffusion_const, K_n]
    rw [hcongr]
    simp only [setIntegral_const, smul_eq_mul]
    have hcont : Continuous
        (fun t : ℝ ↦
          volume.real D.interiorSet *
            (U' 0 * (-1 + 0 + 1 * 1 * (2 : ℝ) ^ ((1 : ℝ) - 1) * t - 1 * t)) *
            Real.exp (-0 * t)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun t ↦ ∫ x in D.interiorSet, (-(2 : ℝ) * deriv (fun s ↦ h x s) t + 1))
      volume 0 1 := by
    have hcongr :
        (fun t : ℝ ↦ ∫ x in D.interiorSet, (-(2 : ℝ) * deriv (fun s ↦ h x s) t + 1)) =
        fun _ : ℝ ↦ ∫ _ in D.interiorSet, (-(2 : ℝ) * 1 + 1) := by
      ext t
      simp only [h, deriv_id'']
    rw [hcongr]
    exact intervalIntegrable_const
  have hint_prod : Integrable
      (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
        -(2 : ℝ) * deriv (fun s ↦ h x s) t + 1)
      ((volume.restrict (uIoc 0 1)).prod (volume.restrict D.interiorSet)) := by
    have hcongr :
        (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
          -(2 : ℝ) * deriv (fun s ↦ h x s) t + 1) =
        fun _ : ℝ × EuclideanSpace ℝ (Fin 3) ↦ -(2 : ℝ) * 1 + 1 := by
      ext ⟨t, x⟩
      simp only [Function.uncurry_apply_pair, h, deriv_id'']
    rw [hcongr]
    have hfin_prod :
        ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict D.interiorSet)) univ < ⊤ := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (by simp) ball3_measure_lt_top
    exact integrableOn_univ.mp (integrableOn_const (hs := hfin_prod.ne))
  have hD_lt : volume D.interiorSet < ⊤ := ball3_measure_lt_top
  have hint_hT : IntegrableOn (fun x ↦ h x 1) D.interiorSet :=
    integrableOn_const (hs := hD_lt.ne)
  refine ⟨hasc, ?_⟩
  have heq := reducedGateauxDeriv_eq_mul_volume ball3_measurableSet zero_lt_one hasc
    hint_lhs hint_rhs hint_prod hint_hT hD_lt
  rw [heq]
  exact mul_pos zero_lt_one hV_pos

/-- **Joint Non-Vacuity Witness 3 (Experiments II & III Bang-Bang and Discrete GP)**:
Concrete non-degenerate parameter witnesses verifying `bangBangImpatient_feasible` for
Experiment II and `exists_zero_deviation_discreteGP` for Experiment III. -/
theorem joint_witness_experimentII_and_III :
    IsAggregatedODEFeasible 1 1 (1 / 100) 2 2
      (bangBangImpatientCapital 1 1 (1 / 100) 2 2)
      (bangBangImpatientControl (bangBangImpatientSwitchTime 1 1 (1 / 100) 2 2)) ∧
      ∃ K_M C_M : ℕ → ℝ,
        IsDiscreteGPFeasible 3 1 (1 / 100) (1 / 20) 2 (5 / 2) 1 K_M C_M 0 0 0 0 := by
  have hlo : (2 : ℝ) * Real.exp ((1 - (1 / 100 : ℝ) - 1) * 1) ≤ 2 := by
    have hexp : Real.exp ((1 - (1 / 100 : ℝ) - 1) * 1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hhi : (2 : ℝ) ≤ 2 * Real.exp ((1 - (1 / 100 : ℝ)) * 1) := by
    have hexp : (1 : ℝ) ≤ Real.exp ((1 - (1 / 100 : ℝ)) * 1) :=
      Real.one_le_exp (by norm_num)
    linarith
  refine ⟨bangBangImpatient_feasible zero_lt_two (by norm_num) hlo hhi, ?_⟩
  rcases exists_zero_deviation_discreteGP (by norm_num : 1 ≤ 3) 1 (1 / 100) (1 / 20) 2 (5 / 2) 1
    with ⟨K_M, C_M, hfeas, _⟩
  exact ⟨K_M, C_M, hfeas⟩

end IntendedDomainWitnesses

end

end Papers.arxiv_1911_08247
