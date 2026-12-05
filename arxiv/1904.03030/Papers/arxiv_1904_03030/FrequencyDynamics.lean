module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Paturet, Uros Markovic, Stefanos
   Delikaraoglou, Evangelos Vrettos, Petros Aristidou, Gabriela Hug, "Stochastic Unit Commitment
   in Low-Inertia Grids", arXiv:1904.03030 (v1), https://arxiv.org/abs/1904.03030. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.LaplaceTransform

/-!
# Low-Inertia System Frequency Dynamics and Analytic Frequency Metrics

This module formalizes the multi-machine and grid-forming converter frequency response model, its
exact algebraic reduction under uniform synchronous turbine time constants and fast converter
dynamics, the time-domain step-disturbance differential equation and one-sided complex Laplace
transform, and the closed-form post-contingency frequency metrics (frequency nadir, maximum rate of
change of frequency, and quasi-steady-state frequency deviation) together with global extremality
guarantees over `[0, ∞)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_03030.generalInvTransferFun`,
  `Papers.arxiv_1904_03030.generalTransferFun`: multi-machine synchronous generator and
  droop/virtual-synchronous-machine converter frequency response transfer function `G(s)`.
* `Papers.arxiv_1904_03030.aggInertia`, `Papers.arxiv_1904_03030.aggDamping`,
  `Papers.arxiv_1904_03030.aggDroopGain`, `Papers.arxiv_1904_03030.aggTurbineFraction`:
  aggregate Center-of-Inertia, damping, governor droop, and turbine power fraction parameters,
  with `aggTurbineFraction_lt_aggDroopGain`.
* `Papers.arxiv_1904_03030.naturalFreq`, `Papers.arxiv_1904_03030.dampingRatio`,
  `Papers.arxiv_1904_03030.dampedFreq`, `Papers.arxiv_1904_03030.secondOrderTransferFun`:
  reduced second-order system parameters `(ω_n, ζ, ω_d)` and transfer function, linked to the
  multi-machine model by `generalTransferFun_eq_secondOrderTransferFun`.
* `Papers.arxiv_1904_03030.IsUnderdampedSys`: physical underdamped operating regime predicate and
  its algebraic invariants (`IsUnderdampedSys.one_sub_two_zeta_add_sq`,
  `IsUnderdampedSys.sq_sub_one_add_sq_dampedFreq`).
* `Papers.arxiv_1904_03030.freqDeviation`, `Papers.arxiv_1904_03030.nadirTime`,
  `Papers.arxiv_1904_03030.freqNadir`, `Papers.arxiv_1904_03030.maxRocof`,
  `Papers.arxiv_1904_03030.steadyStateFreqDev`: time-domain step response and post-contingency
  frequency metrics.
* `Papers.arxiv_1904_03030.freqDeviation_ode`,
  `Papers.arxiv_1904_03030.freqDeviation_physical_ode`,
  `Papers.arxiv_1904_03030.integrableOn_laplace_freqDeviation`,
  `Papers.arxiv_1904_03030.laplace_freqDeviation_eq`: time-domain differential equations and
  exact one-sided complex Laplace transform identity `ℒ{Δf}(s) = G(s) (-ΔP / s)` for `0 < s.re`.
* `Papers.arxiv_1904_03030.freqDeviation_nadirTime`,
  `Papers.arxiv_1904_03030.abs_freqDeviation_le_abs_freqNadir`,
  `Papers.arxiv_1904_03030.abs_deriv_freqDeviation_le_abs_maxRocof`,
  `Papers.arxiv_1904_03030.tendsto_freqDeviation_atTop`: exact nadir attainment, global
  extremality of frequency nadir and initial RoCoF across all `t ≥ 0`, and asymptotic convergence
  to the quasi-steady-state frequency deviation.

## Source correspondence

* `\label{sec:FrequencyDynamics}`, `\label{eq:G1}` —
  `generalInvTransferFun`, `generalTransferFun`, `aggInertia`, `aggDamping`, `aggDroopGain`,
  `aggTurbineFraction`.
* `\label{subsec:2.2}`, `\label{eq:wn}` —
  `naturalFreq`, `dampingRatio`, `dampedFreq`, `secondOrderTransferFun`,
  `generalTransferFun_eq_secondOrderTransferFun`, `laplace_freqDeviation_eq`.
* `\label{eq:puConst}`, `\label{eq:nadir}` —
  `IsUnderdampedSys`, `freqDeviation`, `nadirTime`, `freqNadir`, `maxRocof`, `steadyStateFreqDev`,
  `freqDeviation_nadirTime`, `abs_freqDeviation_le_abs_freqNadir`,
  `abs_deriv_freqDeviation_le_abs_maxRocof`, `tendsto_freqDeviation_atTop`.

## Formalization Notes

* In `\label{eq:G1}`, the synchronous Center-of-Inertia swing term outside the summation over
  `i ∈ ℐ` is written `s M_i + D_i` with subscript `i`, whereas the preceding paragraph defines
  `M_g` and `D_g` as the synchronous Center-of-Inertia inertia and damping constants (`i` is bound
  only inside the governor summation). `generalInvTransferFun` uses `Mg` and `Dg` accordingly.
* In the prose preceding `\label{eq:puConst}`, both the frequency nadir and RoCoF symbols are
  typeset as `\dot{f}_\mathrm{max}`, whereas `\label{eq:nadir}` correctly writes
  `\Delta f_\mathrm{max}` for the frequency nadir and `\dot{f}_\mathrm{max}` for RoCoF.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1904_03030

/-! ### Part 1: Multi-Machine and Grid-Forming Converter Transfer Function -/

section MultiMachine

/-- Inverse transfer function `G(s)⁻¹ = ΔP_e(s) / Δf(s)` of a multi-machine power grid combining
the synchronous Center-of-Inertia swing response `(s M_g + D_g)`, governor-turbine primary control
over synchronous units `I`, droop-controlled grid-forming converters `Jd`, and virtual synchronous
machine (VSM) converters `Jv` at complex Laplace frequency `s`. -/
noncomputable def generalInvTransferFun {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    (Mg Dg : ℝ) (Ti Ri Ki Fi : I → ℝ) (Td Rd Kd : Jd → ℝ) (Tv Mv Dv : Jv → ℝ) (s : ℂ) : ℂ :=
  (s * Mg + Dg) +
    (∑ i : I, ((Ki i : ℂ) * (1 + s * Fi i * Ti i)) / (Ri i * (1 + s * Ti i))) +
    (∑ d : Jd, (Kd d : ℂ) / (Rd d * (1 + s * Td d))) +
    (∑ v : Jv, (s * Mv v + Dv v) / (1 + s * Tv v))

theorem generalInvTransferFun_def {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    (Mg Dg : ℝ) (Ti Ri Ki Fi : I → ℝ) (Td Rd Kd : Jd → ℝ) (Tv Mv Dv : Jv → ℝ) (s : ℂ) :
    generalInvTransferFun Mg Dg Ti Ri Ki Fi Td Rd Kd Tv Mv Dv s =
      (s * Mg + Dg) +
        (∑ i : I, ((Ki i : ℂ) * (1 + s * Fi i * Ti i)) / (Ri i * (1 + s * Ti i))) +
        (∑ d : Jd, (Kd d : ℂ) / (Rd d * (1 + s * Td d))) +
        (∑ v : Jv, (s * Mv v + Dv v) / (1 + s * Tv v)) := rfl

/-- Multi-machine and grid-forming converter frequency response transfer function
`G(s) = Δf(s) / ΔP_e(s)` at complex Laplace frequency `s`. -/
noncomputable def generalTransferFun {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    (Mg Dg : ℝ) (Ti Ri Ki Fi : I → ℝ) (Td Rd Kd : Jd → ℝ) (Tv Mv Dv : Jv → ℝ) (s : ℂ) : ℂ :=
  (generalInvTransferFun Mg Dg Ti Ri Ki Fi Td Rd Kd Tv Mv Dv s)⁻¹

theorem generalTransferFun_def {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    (Mg Dg : ℝ) (Ti Ri Ki Fi : I → ℝ) (Td Rd Kd : Jd → ℝ) (Tv Mv Dv : Jv → ℝ) (s : ℂ) :
    generalTransferFun Mg Dg Ti Ri Ki Fi Td Rd Kd Tv Mv Dv s =
      (generalInvTransferFun Mg Dg Ti Ri Ki Fi Td Rd Kd Tv Mv Dv s)⁻¹ := rfl

/-- Aggregate system inertia `M = M_g + ∑ v, M_v` combining synchronous Center-of-Inertia
rotational inertia `Mg` and VSM virtual inertia constants `Mv`. -/
def aggInertia {Jv : Type*} [Fintype Jv] (Mg : ℝ) (Mv : Jv → ℝ) : ℝ :=
  Mg + ∑ v : Jv, Mv v

theorem aggInertia_def {Jv : Type*} [Fintype Jv] (Mg : ℝ) (Mv : Jv → ℝ) :
    aggInertia Mg Mv = Mg + ∑ v : Jv, Mv v := rfl

/-- Aggregate system damping `D = D_g + ∑ d, K_d / R_d + ∑ v, D_v` combining synchronous
load-generator damping, droop-converter electrical gain-to-droop ratios, and VSM virtual damping. -/
noncomputable def aggDamping {Jd Jv : Type*} [Fintype Jd] [Fintype Jv]
    (Dg : ℝ) (Rd Kd : Jd → ℝ) (Dv : Jv → ℝ) : ℝ :=
  Dg + (∑ d : Jd, Kd d / Rd d) + ∑ v : Jv, Dv v

theorem aggDamping_def {Jd Jv : Type*} [Fintype Jd] [Fintype Jv]
    (Dg : ℝ) (Rd Kd : Jd → ℝ) (Dv : Jv → ℝ) :
    aggDamping Dg Rd Kd Dv = Dg + (∑ d : Jd, Kd d / Rd d) + ∑ v : Jv, Dv v := rfl

/-- Aggregate synchronous governor droop gain `R_g = ∑ i, K_i / R_i`. -/
noncomputable def aggDroopGain {I : Type*} [Fintype I] (Ri Ki : I → ℝ) : ℝ :=
  ∑ i : I, Ki i / Ri i

theorem aggDroopGain_def {I : Type*} [Fintype I] (Ri Ki : I → ℝ) :
    aggDroopGain Ri Ki = ∑ i : I, Ki i / Ri i := rfl

/-- Aggregate synchronous high-pressure turbine power fraction gain
`F_g = ∑ i, (K_i F_i) / R_i`. -/
noncomputable def aggTurbineFraction {I : Type*} [Fintype I] (Ri Ki Fi : I → ℝ) : ℝ :=
  ∑ i : I, (Ki i * Fi i) / Ri i

theorem aggTurbineFraction_def {I : Type*} [Fintype I] (Ri Ki Fi : I → ℝ) :
    aggTurbineFraction Ri Ki Fi = ∑ i : I, (Ki i * Fi i) / Ri i := rfl

/-- Aggregate inertia is nonnegative when synchronous and VSM inertia constants are nonnegative. -/
theorem aggInertia_nonneg {Jv : Type*} [Fintype Jv] {Mg : ℝ} {Mv : Jv → ℝ}
    (hMg : 0 ≤ Mg) (hMv : ∀ v, 0 ≤ Mv v) : 0 ≤ aggInertia Mg Mv :=
  add_nonneg hMg (Finset.sum_nonneg fun v _ ↦ hMv v)

/-- Aggregate inertia is strictly positive when synchronous inertia is positive and VSM virtual
inertias are nonnegative. -/
theorem aggInertia_pos {Jv : Type*} [Fintype Jv] {Mg : ℝ} {Mv : Jv → ℝ}
    (hMg : 0 < Mg) (hMv : ∀ v, 0 ≤ Mv v) : 0 < aggInertia Mg Mv :=
  add_pos_of_pos_of_nonneg hMg (Finset.sum_nonneg fun v _ ↦ hMv v)

/-- Aggregate damping is nonnegative when synchronous damping, converter droop ratios, and VSM
damping constants are nonnegative. -/
theorem aggDamping_nonneg {Jd Jv : Type*} [Fintype Jd] [Fintype Jv]
    {Dg : ℝ} {Rd Kd : Jd → ℝ} {Dv : Jv → ℝ}
    (hDg : 0 ≤ Dg) (hRd : ∀ d, 0 ≤ Rd d) (hKd : ∀ d, 0 ≤ Kd d) (hDv : ∀ v, 0 ≤ Dv v) :
    0 ≤ aggDamping Dg Rd Kd Dv :=
  add_nonneg (add_nonneg hDg (Finset.sum_nonneg fun d _ ↦ div_nonneg (hKd d) (hRd d)))
    (Finset.sum_nonneg fun v _ ↦ hDv v)

/-- Aggregate damping is strictly positive when synchronous damping is strictly positive and all
converter damping contributions are nonnegative. -/
theorem aggDamping_pos {Jd Jv : Type*} [Fintype Jd] [Fintype Jv]
    {Dg : ℝ} {Rd Kd : Jd → ℝ} {Dv : Jv → ℝ}
    (hDg : 0 < Dg) (hRd : ∀ d, 0 ≤ Rd d) (hKd : ∀ d, 0 ≤ Kd d) (hDv : ∀ v, 0 ≤ Dv v) :
    0 < aggDamping Dg Rd Kd Dv :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hDg (Finset.sum_nonneg fun d _ ↦ div_nonneg (hKd d) (hRd d)))
    (Finset.sum_nonneg fun v _ ↦ hDv v)

/-- Aggregate governor droop gain is nonnegative when gains and droop constants are nonnegative. -/
theorem aggDroopGain_nonneg {I : Type*} [Fintype I] {Ri Ki : I → ℝ}
    (hK : ∀ i, 0 ≤ Ki i) (hR : ∀ i, 0 ≤ Ri i) : 0 ≤ aggDroopGain Ri Ki :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (hK i) (hR i)

/-- Aggregate governor droop gain is strictly positive when droop constants are positive, mechanical
gains are nonnegative, and at least one unit has positive mechanical gain. -/
theorem aggDroopGain_pos {I : Type*} [Fintype I] {Ri Ki : I → ℝ}
    (hK : ∀ i, 0 ≤ Ki i) (hR : ∀ i, 0 < Ri i) (hK_pos : ∃ i, 0 < Ki i) :
    0 < aggDroopGain Ri Ki := by
  obtain ⟨i₀, hi₀⟩ := hK_pos
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (hK i) (hR i).le)
    ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (hR i₀)⟩

/-- Aggregate turbine fraction gain is nonnegative when gains, turbine fractions, and droop
constants are nonnegative. -/
theorem aggTurbineFraction_nonneg {I : Type*} [Fintype I] {Ri Ki Fi : I → ℝ}
    (hK : ∀ i, 0 ≤ Ki i) (hR : ∀ i, 0 ≤ Ri i) (hF : ∀ i, 0 ≤ Fi i) :
    0 ≤ aggTurbineFraction Ri Ki Fi :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (hK i) (hF i)) (hR i)

/-- Aggregate turbine fraction gain does not exceed aggregate droop gain when `F_i ≤ 1` for every
synchronous unit. -/
theorem aggTurbineFraction_le_aggDroopGain {I : Type*} [Fintype I] {Ri Ki Fi : I → ℝ}
    (hK : ∀ i, 0 ≤ Ki i) (hR : ∀ i, 0 ≤ Ri i) (hF : ∀ i, Fi i ≤ 1) :
    aggTurbineFraction Ri Ki Fi ≤ aggDroopGain Ri Ki := by
  refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ (hR i)
  calc Ki i * Fi i ≤ Ki i * 1 := mul_le_mul_of_nonneg_left (hF i) (hK i)
    _ = Ki i := mul_one (Ki i)

/-- Strict inequality `F_g < R_g` between aggregate turbine fraction gain and aggregate governor
droop gain whenever `0 ≤ K_i`, `0 < R_i`, `F_i < 1` for all `i`, and at least one synchronous unit
has strictly positive mechanical power gain `0 < K_i`. -/
theorem aggTurbineFraction_lt_aggDroopGain {I : Type*} [Fintype I] {Ri Ki Fi : I → ℝ}
    (hK : ∀ i, 0 ≤ Ki i) (hR : ∀ i, 0 < Ri i) (hF : ∀ i, Fi i < 1) (hK_pos : ∃ i, 0 < Ki i) :
    aggTurbineFraction Ri Ki Fi < aggDroopGain Ri Ki := by
  obtain ⟨i₀, hi₀⟩ := hK_pos
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (hR i).le
    calc Ki i * Fi i ≤ Ki i * 1 := mul_le_mul_of_nonneg_left (hF i).le (hK i)
      _ = Ki i := mul_one (Ki i)
  · refine div_lt_div_of_pos_right ?_ (hR i₀)
    calc Ki i₀ * Fi i₀ < Ki i₀ * 1 := mul_lt_mul_of_pos_left (hF i₀) hi₀
      _ = Ki i₀ := mul_one (Ki i₀)

@[simp, grind =]
theorem generalInvTransferFun_zero {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    (Mg Dg : ℝ) (Ti Ri Ki Fi : I → ℝ) (Td Rd Kd : Jd → ℝ) (Tv Mv Dv : Jv → ℝ) :
    generalInvTransferFun Mg Dg Ti Ri Ki Fi Td Rd Kd Tv Mv Dv 0 =
      ((aggDamping Dg Rd Kd Dv + aggDroopGain Ri Ki : ℝ) : ℂ) := by
  simp only [generalInvTransferFun, aggDamping, aggDroopGain, zero_mul, zero_add, add_zero,
    mul_one, div_one, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_div]
  ring

@[simp, grind =]
theorem generalTransferFun_zero {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    (Mg Dg : ℝ) (Ti Ri Ki Fi : I → ℝ) (Td Rd Kd : Jd → ℝ) (Tv Mv Dv : Jv → ℝ) :
    generalTransferFun Mg Dg Ti Ri Ki Fi Td Rd Kd Tv Mv Dv 0 =
      (((aggDamping Dg Rd Kd Dv + aggDroopGain Ri Ki : ℝ) : ℂ))⁻¹ := by
  rw [generalTransferFun, generalInvTransferFun_zero]

end MultiMachine

/-! ### Part 2: Second-Order Uniform System Reduction -/

section SecondOrder

/-- Undamped natural frequency `ω_n = √((D + R_g) / (M T))` of the uniform second-order frequency
response model. -/
noncomputable def naturalFreq (M T D Rg : ℝ) : ℝ := Real.sqrt ((D + Rg) / (M * T))

theorem naturalFreq_def (M T D Rg : ℝ) :
    naturalFreq M T D Rg = Real.sqrt ((D + Rg) / (M * T)) := rfl

/-- Damping ratio `ζ = (M + T (D + F_g)) / (2 √(M T (D + R_g)))` of the uniform second-order
frequency response model. -/
noncomputable def dampingRatio (M T D Rg Fg : ℝ) : ℝ :=
  (M + T * (D + Fg)) / (2 * Real.sqrt (M * T * (D + Rg)))

theorem dampingRatio_def (M T D Rg Fg : ℝ) :
    dampingRatio M T D Rg Fg = (M + T * (D + Fg)) / (2 * Real.sqrt (M * T * (D + Rg))) := rfl

/-- Damped natural frequency `ω_d = ω_n √(1 - ζ²)` of the uniform second-order frequency response
model. -/
noncomputable def dampedFreq (M T D Rg Fg : ℝ) : ℝ :=
  naturalFreq M T D Rg * Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)

theorem dampedFreq_def (M T D Rg Fg : ℝ) :
    dampedFreq M T D Rg Fg =
      naturalFreq M T D Rg * Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2) := rfl

/-- Second-order reduced system transfer function
`G(s) = (1 / (M T)) * ((1 + s T) / (s² + 2 ζ ω_n s + ω_n²))`. -/
noncomputable def secondOrderTransferFun (M T D Rg Fg : ℝ) (s : ℂ) : ℂ :=
  (1 / ((M : ℂ) * T)) * ((1 + s * T) /
    (s ^ 2 + 2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg * s + naturalFreq M T D Rg ^ 2))

theorem secondOrderTransferFun_def (M T D Rg Fg : ℝ) (s : ℂ) :
    secondOrderTransferFun M T D Rg Fg s =
      (1 / ((M : ℂ) * T)) * ((1 + s * T) /
        (s ^ 2 + 2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg * s +
          naturalFreq M T D Rg ^ 2)) := rfl

/-- Natural frequency is always nonnegative. -/
theorem naturalFreq_nonneg (M T D Rg : ℝ) : 0 ≤ naturalFreq M T D Rg := Real.sqrt_nonneg _

/-- Natural frequency is strictly positive when `0 < M`, `0 < T`, and `0 < D + R_g`. -/
theorem naturalFreq_pos {M T D Rg : ℝ} (hM : 0 < M) (hT : 0 < T) (hDR : 0 < D + Rg) :
    0 < naturalFreq M T D Rg :=
  Real.sqrt_pos.mpr (div_pos hDR (mul_pos hM hT))

/-- Square of the natural frequency equals `(D + R_g) / (M T)` under positive inertia and time
constant and nonnegative net damping-droop stiffness `0 ≤ D + R_g`. -/
theorem naturalFreq_sq {M T D Rg : ℝ} (hM : 0 < M) (hT : 0 < T) (hDR : 0 ≤ D + Rg) :
    naturalFreq M T D Rg ^ 2 = (D + Rg) / (M * T) :=
  Real.sq_sqrt (div_nonneg hDR (mul_pos hM hT).le)

/-- Product `2 ζ ω_n` simplifies algebraically to `(M + T (D + F_g)) / (M T)` whenever `0 < M`,
`0 < T`, and `0 < D + R_g`. -/
theorem two_mul_dampingRatio_mul_naturalFreq {M T D Rg Fg : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hDR : 0 < D + Rg) :
    2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg = (M + T * (D + Fg)) / (M * T) := by
  have hMT : 0 < M * T := mul_pos hM hT
  have hsqrtMT : Real.sqrt (M * T) ≠ 0 := (Real.sqrt_pos.mpr hMT).ne'
  have hsqrtDR : Real.sqrt (D + Rg) ≠ 0 := (Real.sqrt_pos.mpr hDR).ne'
  rw [dampingRatio, naturalFreq, Real.sqrt_mul hMT.le, Real.sqrt_div hDR.le]
  calc 2 * ((M + T * (D + Fg)) / (2 * (Real.sqrt (M * T) * Real.sqrt (D + Rg)))) *
        (Real.sqrt (D + Rg) / Real.sqrt (M * T))
      = (M + T * (D + Fg)) / (Real.sqrt (M * T) * Real.sqrt (M * T)) := by field_simp
    _ = (M + T * (D + Fg)) / (M * T) := by rw [Real.mul_self_sqrt hMT.le]

/-- Pythagorean decomposition `ω_d² + (ζ ω_n)² = ω_n²` whenever `-1 ≤ ζ ≤ 1`. -/
theorem dampedFreq_sq_add_sq {M T D Rg Fg : ℝ}
    (h_le : dampingRatio M T D Rg Fg ≤ 1) (h_ge : -1 ≤ dampingRatio M T D Rg Fg) :
    dampedFreq M T D Rg Fg ^ 2 + (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) ^ 2 =
      naturalFreq M T D Rg ^ 2 := by
  have hsq : dampingRatio M T D Rg Fg ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact abs_le.mpr ⟨h_ge, h_le⟩
  rw [dampedFreq, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  ring

/-- Exact DC gain `G(0) = (D + R_g)⁻¹` of the reduced second-order transfer function. -/
theorem secondOrderTransferFun_zero {M T D Rg Fg : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hDR : 0 < D + Rg) :
    secondOrderTransferFun M T D Rg Fg 0 = (((D + Rg : ℝ) : ℂ))⁻¹ := by
  have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hDR0 : ((D + Rg : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDR.ne'
  rw [secondOrderTransferFun]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
  rw [← Complex.ofReal_pow, naturalFreq_sq hM hT hDR.le, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp; ring

/-- Exact algebraic reduction of the multi-machine and grid-forming converter transfer function to
the uniform second-order transfer function when all synchronous turbine time constants equal `T`
and all converter time constants vanish (`Td = 0`, `Tv = 0`), away from the canceled pole-zero
factor `1 + s T = 0`. -/
theorem generalTransferFun_eq_secondOrderTransferFun
    {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    {Mg Dg T : ℝ} {Ri Ki Fi : I → ℝ} {Rd Kd : Jd → ℝ} {Mv Dv : Jv → ℝ} {s : ℂ}
    (hM : 0 < aggInertia Mg Mv) (hT : 0 < T)
    (hDR : 0 < aggDamping Dg Rd Kd Dv + aggDroopGain Ri Ki)
    (hRi : ∀ i, Ri i ≠ 0) (hRd : ∀ d, Rd d ≠ 0) (hs : 1 + s * (T : ℂ) ≠ 0) :
    generalTransferFun Mg Dg (fun _ ↦ T) Ri Ki Fi 0 Rd Kd 0 Mv Dv s =
      secondOrderTransferFun (aggInertia Mg Mv) T (aggDamping Dg Rd Kd Dv)
        (aggDroopGain Ri Ki) (aggTurbineFraction Ri Ki Fi) s := by
  set M := aggInertia Mg Mv
  set D := aggDamping Dg Rd Kd Dv
  set Rg := aggDroopGain Ri Ki
  set Fg := aggTurbineFraction Ri Ki Fi
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have h_sg : (∑ i : I, ((Ki i : ℂ) * (1 + s * Fi i * T)) / (Ri i * (1 + s * T))) =
      ((Rg : ℂ) + s * T * (Fg : ℂ)) / (1 + s * T) := by
    have h_term : ∀ i : I, ((Ki i : ℂ) * (1 + s * Fi i * T)) / (Ri i * (1 + s * T)) =
        (((Ki i / Ri i : ℝ) : ℂ) + s * T * (((Ki i * Fi i) / Ri i : ℝ) : ℂ)) / (1 + s * T) := by
      intro i
      have hRi_c : (Ri i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hRi i)
      simp only [Complex.ofReal_div, Complex.ofReal_mul]
      field_simp
    simp_rw [h_term, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Rg, Fg, aggDroopGain, aggTurbineFraction, Complex.ofReal_sum]
  have h_droop : (∑ d : Jd, (Kd d : ℂ) / (Rd d * (1 + s * ↑((0 : Jd → ℝ) d)))) =
      ∑ d : Jd, ((Kd d / Rd d : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hRd_c : (Rd d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hRd d)
    rw [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, mul_one, Complex.ofReal_div,
      div_eq_iff hRd_c, div_mul_cancel₀ _ hRd_c]
  have h_vsm : (∑ v : Jv, (s * Mv v + Dv v) / (1 + s * ↑((0 : Jv → ℝ) v))) =
      s * (∑ v : Jv, (Mv v : ℂ)) + ∑ v : Jv, (Dv v : ℂ) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have h_inv : generalInvTransferFun Mg Dg (fun _ ↦ T) Ri Ki Fi 0 Rd Kd 0 Mv Dv s =
      ((M : ℂ) * T) * (s ^ 2 + 2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg * s +
        naturalFreq M T D Rg ^ 2) / (1 + s * T) := by
    rw [generalInvTransferFun, h_sg, h_droop, h_vsm]
    have h2 : (2 : ℂ) * dampingRatio M T D Rg Fg * naturalFreq M T D Rg =
        (((M + T * (D + Fg)) / (M * T) : ℝ) : ℂ) := by
      exact_mod_cast two_mul_dampingRatio_mul_naturalFreq (Fg := Fg) hM hT hDR
    have hwn : (naturalFreq M T D Rg : ℂ) ^ 2 = (((D + Rg) / (M * T) : ℝ) : ℂ) := by
      exact_mod_cast naturalFreq_sq hM hT hDR.le
    rw [h2, hwn]
    have hM_def : (Mg : ℂ) + ∑ v : Jv, (Mv v : ℂ) = (M : ℂ) := by
      simp [M, aggInertia, Complex.ofReal_add, Complex.ofReal_sum]
    have hD_def : (Dg : ℂ) + (∑ d : Jd, ((Kd d / Rd d : ℝ) : ℂ)) + ∑ v : Jv, (Dv v : ℂ) =
        (D : ℂ) := by
      simp [D, aggDamping, Complex.ofReal_add, Complex.ofReal_sum]
    rw [Complex.ofReal_div, Complex.ofReal_div]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    field_simp
    linear_combination (s * (1 + s * (T : ℂ))) * hM_def + (1 + s * (T : ℂ)) * hD_def
  rw [generalTransferFun, h_inv, inv_div, secondOrderTransferFun, one_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

end SecondOrder

/-! ### Part 3: Underdamped Operating Regime and Algebraic Invariants -/

section Underdamped

/-- Physical underdamped operating regime of the uniform second-order power grid model:
positive aggregate inertia `0 < M`, positive synchronous turbine time constant `0 < T`, positive
steady-state stiffness `0 < D + R_g`, nonnegative high-pressure damping-turbine term `0 ≤ D + F_g`,
strict primary droop margin `F_g < R_g`, and subcritical damping `ζ < 1`. -/
def IsUnderdampedSys (M T D Rg Fg : ℝ) : Prop :=
  0 < M ∧ 0 < T ∧ 0 < D + Rg ∧ 0 ≤ D + Fg ∧ Fg < Rg ∧ dampingRatio M T D Rg Fg < 1

@[simp, grind =]
theorem isUnderdampedSys_iff {M T D Rg Fg : ℝ} :
    IsUnderdampedSys M T D Rg Fg ↔
      0 < M ∧ 0 < T ∧ 0 < D + Rg ∧ 0 ≤ D + Fg ∧ Fg < Rg ∧ dampingRatio M T D Rg Fg < 1 := Iff.rfl

namespace IsUnderdampedSys

/-- Positive aggregate inertia under `IsUnderdampedSys`. -/
theorem M_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) : 0 < M := h.1

/-- Positive turbine time constant under `IsUnderdampedSys`. -/
theorem T_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) : 0 < T := h.2.1

/-- Positive net damping-droop stiffness `0 < D + R_g` under `IsUnderdampedSys`. -/
theorem add_droop_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) : 0 < D + Rg := h.2.2.1

/-- Nonnegative damping-turbine sum `0 ≤ D + F_g` under `IsUnderdampedSys`. -/
theorem add_turbine_nonneg {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) : 0 ≤ D + Fg :=
  h.2.2.2.1

/-- Strict droop-turbine margin `F_g < R_g` under `IsUnderdampedSys`. -/
theorem turbine_lt_droop {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) : Fg < Rg :=
  h.2.2.2.2.1

/-- Subcritical damping `ζ < 1` under `IsUnderdampedSys`. -/
theorem dampingRatio_lt_one {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    dampingRatio M T D Rg Fg < 1 := h.2.2.2.2.2

/-- Strict positivity of the undamped natural frequency `ω_n` in the underdamped regime. -/
theorem naturalFreq_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < naturalFreq M T D Rg :=
  Papers.arxiv_1904_03030.naturalFreq_pos h.M_pos h.T_pos h.add_droop_pos

/-- Strict positivity of the damping ratio `ζ` in the underdamped regime. -/
theorem dampingRatio_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < dampingRatio M T D Rg Fg :=
  div_pos (add_pos_of_pos_of_nonneg h.M_pos (mul_nonneg h.T_pos.le h.add_turbine_nonneg))
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos h.M_pos h.T_pos) h.add_droop_pos)))

/-- Strict positivity of `1 - ζ²` in the underdamped regime. -/
theorem one_sub_dampingRatio_sq_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < 1 - dampingRatio M T D Rg Fg ^ 2 := by
  have hsq : dampingRatio M T D Rg Fg ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact abs_lt.mpr ⟨by linarith [h.dampingRatio_pos], h.dampingRatio_lt_one⟩
  linarith

/-- Strict positivity of the damped natural frequency `ω_d` in the underdamped regime. -/
theorem dampedFreq_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < dampedFreq M T D Rg Fg :=
  mul_pos h.naturalFreq_pos (Real.sqrt_pos.mpr h.one_sub_dampingRatio_sq_pos)

/-- Strict positivity of `T (R_g - F_g) / M` in the underdamped regime. -/
theorem mul_sub_div_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < T * (Rg - Fg) / M :=
  div_pos (mul_pos h.T_pos (sub_pos.mpr h.turbine_lt_droop)) h.M_pos

/-- Key quadratic invariant `1 - 2 ζ T ω_n + T² ω_n² = T (R_g - F_g) / M` governing the transient
overshoot amplitude of the underdamped system. -/
theorem one_sub_two_zeta_add_sq {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    1 - 2 * dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg +
      T ^ 2 * naturalFreq M T D Rg ^ 2 = T * (Rg - Fg) / M := by
  have hM : M ≠ 0 := h.M_pos.ne'
  have hT : T ≠ 0 := h.T_pos.ne'
  have h1 : 2 * dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg =
      T * (2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg) := by ring
  rw [h1, two_mul_dampingRatio_mul_naturalFreq h.M_pos h.T_pos h.add_droop_pos,
    naturalFreq_sq h.M_pos h.T_pos h.add_droop_pos.le]
  field_simp
  ring

/-- Sum-of-squares decomposition `(ζ T ω_n - 1)² + (T ω_d)² = T (R_g - F_g) / M` underlying the
nadir phase angle `arccos((ζ T ω_n - 1) / √(T (R_g - F_g) / M))`. -/
theorem sq_sub_one_add_sq_dampedFreq {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    (dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) ^ 2 +
      (T * dampedFreq M T D Rg Fg) ^ 2 = T * (Rg - Fg) / M := by
  have hd := dampedFreq_sq_add_sq h.dampingRatio_lt_one.le (by linarith [h.dampingRatio_pos])
  calc (dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) ^ 2 +
        (T * dampedFreq M T D Rg Fg) ^ 2
      = 1 - 2 * dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg +
          T ^ 2 * (dampedFreq M T D Rg Fg ^ 2 +
            (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) ^ 2) := by ring
    _ = 1 - 2 * dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg +
          T ^ 2 * naturalFreq M T D Rg ^ 2 := by rw [hd]
    _ = T * (Rg - Fg) / M := h.one_sub_two_zeta_add_sq

/-- Construct `IsUnderdampedSys` for aggregate multi-machine and converter parameters from
component-level physical positivity hypotheses and subcritical damping. -/
theorem of_aggregate {I Jd Jv : Type*} [Fintype I] [Fintype Jd] [Fintype Jv]
    {Mg Dg T : ℝ} {Ri Ki Fi : I → ℝ} {Rd Kd : Jd → ℝ} {Mv Dv : Jv → ℝ}
    (hM : 0 < aggInertia Mg Mv) (hT : 0 < T) (hD : 0 ≤ aggDamping Dg Rd Kd Dv)
    (hK : ∀ i, 0 ≤ Ki i) (hR : ∀ i, 0 < Ri i) (hF_nonneg : ∀ i, 0 ≤ Fi i)
    (hF_lt : ∀ i, Fi i < 1) (hK_pos : ∃ i, 0 < Ki i)
    (hzeta : dampingRatio (aggInertia Mg Mv) T (aggDamping Dg Rd Kd Dv)
      (aggDroopGain Ri Ki) (aggTurbineFraction Ri Ki Fi) < 1) :
    IsUnderdampedSys (aggInertia Mg Mv) T (aggDamping Dg Rd Kd Dv)
      (aggDroopGain Ri Ki) (aggTurbineFraction Ri Ki Fi) :=
  ⟨hM, hT, add_pos_of_nonneg_of_pos hD (aggDroopGain_pos hK hR hK_pos),
    add_nonneg hD (aggTurbineFraction_nonneg hK (fun i ↦ (hR i).le) hF_nonneg),
    aggTurbineFraction_lt_aggDroopGain hK hR hF_lt hK_pos, hzeta⟩

end IsUnderdampedSys

end Underdamped

/-! ### Part 4: Private Damped Harmonic Oscillator Infrastructure -/

section OscillatorHelpers

private noncomputable def osc (σ ω c₁ c₂ t : ℝ) : ℝ :=
  Real.exp (-σ * t) * (c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t))

private lemma contDiff_osc (σ ω c₁ c₂ : ℝ) : ContDiff ℝ ⊤ (osc σ ω c₁ c₂) := by
  unfold osc; fun_prop

private lemma osc_zero (σ ω c₁ c₂ : ℝ) : osc σ ω c₁ c₂ 0 = c₁ := by simp [osc]

private lemma hasDerivAt_osc (σ ω c₁ c₂ t : ℝ) :
    HasDerivAt (osc σ ω c₁ c₂) (osc σ ω (-σ * c₁ + ω * c₂) (-ω * c₁ - σ * c₂) t) t := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ * x)) (Real.exp (-σ * t) * (-σ * 1)) t :=
    ((hasDerivAt_id t).const_mul (-σ)).exp
  have hcos : HasDerivAt (fun x : ℝ ↦ c₁ * Real.cos (ω * x))
      (c₁ * (-Real.sin (ω * t) * (ω * 1))) t :=
    (((hasDerivAt_id t).const_mul ω).cos).const_mul c₁
  have hsin : HasDerivAt (fun x : ℝ ↦ c₂ * Real.sin (ω * x))
      (c₂ * (Real.cos (ω * t) * (ω * 1))) t :=
    (((hasDerivAt_id t).const_mul ω).sin).const_mul c₂
  have htrig : HasDerivAt (fun x : ℝ ↦ c₁ * Real.cos (ω * x) + c₂ * Real.sin (ω * x))
      (c₁ * (-Real.sin (ω * t) * (ω * 1)) + c₂ * (Real.cos (ω * t) * (ω * 1))) t :=
    hcos.add hsin
  exact (hexp.mul htrig).congr_deriv (by unfold osc; ring)

private lemma deriv_osc (σ ω c₁ c₂ : ℝ) :
    deriv (osc σ ω c₁ c₂) = osc σ ω (-σ * c₁ + ω * c₂) (-ω * c₁ - σ * c₂) :=
  funext fun t ↦ (hasDerivAt_osc σ ω c₁ c₂ t).deriv

private lemma osc_ode (σ ω c₁ c₂ t : ℝ) :
    deriv (deriv (osc σ ω c₁ c₂)) t + 2 * σ * deriv (osc σ ω c₁ c₂) t +
      (σ ^ 2 + ω ^ 2) * osc σ ω c₁ c₂ t = 0 := by
  rw [deriv_osc, deriv_osc]; unfold osc; ring

private lemma hasDerivAt_sq_fn {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u ↦ f u ^ 2) (2 * f x * deriv f x) x :=
  ((hasDerivAt_pow 2 (f x)).comp x hf.hasDerivAt).congr_deriv (by ring)

private lemma abs_osc_le_exp (σ ω c₁ c₂ t : ℝ) :
    |osc σ ω c₁ c₂ t| ≤ (|c₁| + |c₂|) * Real.exp (-σ * t) := by
  rw [osc, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc |c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t)|
      ≤ |c₁ * Real.cos (ω * t)| + |c₂ * Real.sin (ω * t)| := abs_add_le _ _
    _ = |c₁| * |Real.cos (ω * t)| + |c₂| * |Real.sin (ω * t)| := by rw [abs_mul, abs_mul]
    _ ≤ |c₁| * 1 + |c₂| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = |c₁| + |c₂| := by ring

private lemma abs_osc_le_of_nonneg {σ ω c₁ c₂ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) :
    |osc σ ω c₁ c₂ t| ≤ |c₁| + |c₂| := by
  have hexp : Real.exp (-σ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hσ ht
  calc |osc σ ω c₁ c₂ t| ≤ (|c₁| + |c₂|) * Real.exp (-σ * t) := abs_osc_le_exp σ ω c₁ c₂ t
    _ ≤ (|c₁| + |c₂|) * 1 :=
        mul_le_mul_of_nonneg_left hexp (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |c₁| + |c₂| := mul_one _

private lemma tendsto_osc_atTop {σ : ℝ} (ω c₁ c₂ : ℝ) (hσ : 0 < σ) :
    Tendsto (osc σ ω c₁ c₂) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (|c₁| + |c₂|) * Real.exp (-σ * t)) atTop (𝓝 0) := by
    have h1 := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (|c₁| + |c₂|)
  exact squeeze_zero_norm (abs_osc_le_exp σ ω c₁ c₂) hlim

end OscillatorHelpers

/-! ### Part 5: Time-Domain Step Response, ODEs, and One-Sided Laplace Transform -/

section TimeDomain

/-- Post-contingency time-domain frequency deviation `Δf(t)` under an electrical active power step
disturbance `-ΔP / s` in Laplace domain. -/
noncomputable def freqDeviation (M T D Rg Fg dP t : ℝ) : ℝ :=
  -(dP / (D + Rg)) *
    (1 - Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
      (Real.cos (dampedFreq M T D Rg Fg * t) +
        ((dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
          Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)) *
        Real.sin (dampedFreq M T D Rg Fg * t)))

theorem freqDeviation_def (M T D Rg Fg dP t : ℝ) :
    freqDeviation M T D Rg Fg dP t =
      -(dP / (D + Rg)) *
        (1 - Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
          (Real.cos (dampedFreq M T D Rg Fg * t) +
            ((dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
              Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)) *
            Real.sin (dampedFreq M T D Rg Fg * t))) := rfl

/-- Time `t_m` at which the post-contingency frequency deviation attains its global extremum
(frequency nadir). -/
noncomputable def nadirTime (M T D Rg Fg : ℝ) : ℝ :=
  Real.arccos ((dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) /
    Real.sqrt (T * (Rg - Fg) / M)) / dampedFreq M T D Rg Fg

theorem nadirTime_def (M T D Rg Fg : ℝ) :
    nadirTime M T D Rg Fg =
      Real.arccos ((dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) /
        Real.sqrt (T * (Rg - Fg) / M)) / dampedFreq M T D Rg Fg := rfl

/-- Analytic post-contingency frequency nadir `Δf_max = Δf(t_m)`. -/
noncomputable def freqNadir (M T D Rg Fg dP : ℝ) : ℝ :=
  -(dP / (D + Rg)) *
    (1 + Real.sqrt (T * (Rg - Fg) / M) *
      Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * nadirTime M T D Rg Fg))

theorem freqNadir_def (M T D Rg Fg dP : ℝ) :
    freqNadir M T D Rg Fg dP =
      -(dP / (D + Rg)) *
        (1 + Real.sqrt (T * (Rg - Fg) / M) *
          Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
            nadirTime M T D Rg Fg)) := rfl

/-- Maximum post-contingency Rate of Change of Frequency `ḟ_max = -ΔP / M`, attained immediately
at `t = 0⁺`. -/
noncomputable def maxRocof (M dP : ℝ) : ℝ := -(dP / M)

theorem maxRocof_def (M dP : ℝ) : maxRocof M dP = -(dP / M) := rfl

/-- Post-contingency quasi-steady-state frequency deviation `Δf_ss = -ΔP / (D + R_g)`. -/
noncomputable def steadyStateFreqDev (D Rg dP : ℝ) : ℝ := -(dP / (D + Rg))

theorem steadyStateFreqDev_def (D Rg dP : ℝ) : steadyStateFreqDev D Rg dP = -(dP / (D + Rg)) := rfl

private noncomputable def stepEnvelope (M T D Rg Fg : ℝ) : ℝ → ℝ :=
  osc (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) (dampedFreq M T D Rg Fg) 1
    ((dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
      Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2))

private lemma freqDeviation_eq_stepEnvelope (M T D Rg Fg dP t : ℝ) :
    freqDeviation M T D Rg Fg dP t = -(dP / (D + Rg)) * (1 - stepEnvelope M T D Rg Fg t) := by
  simp only [freqDeviation, stepEnvelope, osc, one_mul, neg_mul]

/-- Smoothness (`C^∞`) of the post-contingency frequency deviation trajectory on `ℝ`. -/
theorem contDiff_freqDeviation (M T D Rg Fg dP : ℝ) :
    ContDiff ℝ ⊤ (freqDeviation M T D Rg Fg dP) := by
  rw [funext (freqDeviation_eq_stepEnvelope M T D Rg Fg dP)]
  exact contDiff_const.mul (contDiff_const.sub (contDiff_osc _ _ _ _))

/-- Zero initial frequency deviation `Δf(0) = 0` at the instant of disturbance. -/
@[simp, grind =]
theorem freqDeviation_zero (M T D Rg Fg dP : ℝ) : freqDeviation M T D Rg Fg dP 0 = 0 := by
  simp [freqDeviation_eq_stepEnvelope, stepEnvelope, osc_zero]

@[simp, grind =]
theorem freqDeviation_zero_disturbance (M T D Rg Fg t : ℝ) :
    freqDeviation M T D Rg Fg 0 t = 0 := by simp [freqDeviation]

private lemma deriv_stepEnvelope {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) (t : ℝ) :
    deriv (stepEnvelope M T D Rg Fg) t =
      -((D + Rg) / M) *
        osc (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) (dampedFreq M T D Rg Fg) 1
          ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
            (T * dampedFreq M T D Rg Fg)) t := by
  set ζ := dampingRatio M T D Rg Fg
  set ωn := naturalFreq M T D Rg
  set ωd := dampedFreq M T D Rg Fg
  set s := Real.sqrt (1 - ζ ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr h.one_sub_dampingRatio_sq_pos).ne'
  have hT_ne : T ≠ 0 := h.T_pos.ne'
  have hM_ne : M ≠ 0 := h.M_pos.ne'
  have hωd_ne : ωd ≠ 0 := h.dampedFreq_pos.ne'
  have hωd_def : ωd = ωn * s := rfl
  have hωn_sq : ωn ^ 2 = (D + Rg) / (M * T) :=
    naturalFreq_sq h.M_pos h.T_pos h.add_droop_pos.le
  have hc1 : -(ζ * ωn) * 1 + ωd * ((ζ - T * ωn) / s) = -((D + Rg) / M) := by
    rw [hωd_def]
    calc -(ζ * ωn) * 1 + ωn * s * ((ζ - T * ωn) / s)
        = -T * ωn ^ 2 := by field_simp; ring
      _ = -((D + Rg) / M) := by rw [hωn_sq]; field_simp
  have hc2 : -ωd * 1 - ζ * ωn * ((ζ - T * ωn) / s) =
      -((D + Rg) / M) * ((1 - ζ * T * ωn) / (T * ωd)) := by
    have hs_sq : s ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt h.one_sub_dampingRatio_sq_pos.le
    calc -ωd * 1 - ζ * ωn * ((ζ - T * ωn) / s)
        = (-(ωn * s ^ 2) - ζ * ωn * (ζ - T * ωn)) / s := by rw [hωd_def]; field_simp
      _ = -ωn * (1 - ζ * T * ωn) / s := by rw [hs_sq]; ring
      _ = -(T * ωn ^ 2) * ((1 - ζ * T * ωn) / (T * (ωn * s))) := by field_simp
      _ = -((D + Rg) / M) * ((1 - ζ * T * ωn) / (T * ωd)) := by rw [← hωd_def, hωn_sq]; field_simp
  change deriv (osc (ζ * ωn) ωd 1 ((ζ - T * ωn) / s)) t = _
  rw [deriv_osc, hc1, hc2]; unfold osc; ring

/-- Pointwise derivative `HasDerivAt` of `freqDeviation` in the underdamped regime. -/
theorem hasDerivAt_freqDeviation {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP t : ℝ) :
    HasDerivAt (freqDeviation M T D Rg Fg dP)
      (-(dP / M) * Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
        (Real.cos (dampedFreq M T D Rg Fg * t) +
          ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
            (T * dampedFreq M T D Rg Fg)) *
          Real.sin (dampedFreq M T D Rg Fg * t))) t := by
  refine ((contDiff_freqDeviation M T D Rg Fg dP).differentiable (by decide) t).hasDerivAt
    |>.congr_deriv ?_
  have h_eq : freqDeviation M T D Rg Fg dP =
      fun x ↦ -(dP / (D + Rg)) + (dP / (D + Rg)) * stepEnvelope M T D Rg Fg x := by
    ext x; rw [freqDeviation_eq_stepEnvelope]; ring
  have hDR : D + Rg ≠ 0 := h.add_droop_pos.ne'
  have hd_step : DifferentiableAt ℝ (stepEnvelope M T D Rg Fg) t :=
    (contDiff_osc _ _ _ _).differentiable (by decide) t
  rw [h_eq, deriv_const_add, deriv_const_mul _ hd_step, deriv_stepEnvelope h t]
  unfold osc; simp only [neg_mul]; field_simp

/-- Explicit time derivative of the post-contingency frequency deviation `Δf'(t)` (instantaneous
RoCoF trajectory) in the underdamped regime. -/
theorem deriv_freqDeviation {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) (dP t : ℝ) :
    deriv (freqDeviation M T D Rg Fg dP) t =
      -(dP / M) * Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
        (Real.cos (dampedFreq M T D Rg Fg * t) +
          ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
            (T * dampedFreq M T D Rg Fg)) *
          Real.sin (dampedFreq M T D Rg Fg * t)) :=
  (hasDerivAt_freqDeviation h dP t).deriv

/-- Initial Rate of Change of Frequency at `t = 0` equals `maxRocof M dP = -ΔP / M`. -/
theorem deriv_freqDeviation_zero {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) (dP : ℝ) :
    deriv (freqDeviation M T D Rg Fg dP) 0 = maxRocof M dP := by
  rw [deriv_freqDeviation h dP 0, maxRocof]; simp

/-- Normalized second-order differential equation
`Δf''(t) + 2 ζ ω_n Δf'(t) + ω_n² Δf(t) = -ΔP / (M T)` satisfied by `freqDeviation`. -/
theorem freqDeviation_ode {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) (dP t : ℝ) :
    deriv (deriv (freqDeviation M T D Rg Fg dP)) t +
      2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
        deriv (freqDeviation M T D Rg Fg dP) t +
      naturalFreq M T D Rg ^ 2 * freqDeviation M T D Rg Fg dP t = -(dP / (M * T)) := by
  set ψ := stepEnvelope M T D Rg Fg
  set a := dP / (D + Rg)
  have hy : freqDeviation M T D Rg Fg dP = fun x ↦ -a + a * ψ x := by
    ext x; rw [freqDeviation_eq_stepEnvelope]; ring
  have hψ_diff : ContDiff ℝ ⊤ ψ := contDiff_osc _ _ _ _
  have hy1 : deriv (freqDeviation M T D Rg Fg dP) = fun x ↦ a * deriv ψ x := by
    ext x; rw [hy, deriv_const_add, deriv_const_mul _ (hψ_diff.differentiable (by decide) x)]
  have hy2 : deriv (deriv (freqDeviation M T D Rg Fg dP)) t = a * deriv (deriv ψ) t := by
    have hdψ : DifferentiableAt ℝ (deriv ψ) t :=
      (deriv_osc _ _ _ _ ▸ (contDiff_osc _ _ _ _).differentiable (by decide) t)
    rw [hy1, deriv_const_mul _ hdψ]
  have hsq : (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) ^ 2 +
      dampedFreq M T D Rg Fg ^ 2 = naturalFreq M T D Rg ^ 2 := by
    rw [add_comm]
    exact dampedFreq_sq_add_sq h.dampingRatio_lt_one.le (by linarith [h.dampingRatio_pos])
  have hψ_ode : deriv (deriv ψ) t +
      2 * (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) * deriv ψ t +
      naturalFreq M T D Rg ^ 2 * ψ t = 0 := by rw [← hsq]; exact osc_ode _ _ _ _ t
  have hDR : D + Rg ≠ 0 := h.add_droop_pos.ne'
  rw [hy2, hy1, hy]; dsimp only
  calc a * deriv (deriv ψ) t +
        2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg * (a * deriv ψ t) +
        naturalFreq M T D Rg ^ 2 * (-a + a * ψ t)
      = a * (deriv (deriv ψ) t +
          2 * (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) * deriv ψ t +
          naturalFreq M T D Rg ^ 2 * ψ t) - naturalFreq M T D Rg ^ 2 * a := by ring
    _ = -(((D + Rg) / (M * T)) * (dP / (D + Rg))) := by
          rw [hψ_ode, mul_zero, zero_sub, naturalFreq_sq h.M_pos h.T_pos h.add_droop_pos.le]
    _ = -(dP / (M * T)) := by field_simp

/-- Physical Center-of-Inertia and governor-turbine differential equation
`M T Δf''(t) + (M + T (D + F_g)) Δf'(t) + (D + R_g) Δf(t) = -ΔP` satisfied by `freqDeviation`. -/
theorem freqDeviation_physical_ode {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP t : ℝ) :
    M * T * deriv (deriv (freqDeviation M T D Rg Fg dP)) t +
      (M + T * (D + Fg)) * deriv (freqDeviation M T D Rg Fg dP) t +
      (D + Rg) * freqDeviation M T D Rg Fg dP t = -dP := by
  have hode := congrArg ((M * T) * ·) (freqDeviation_ode h dP t)
  have hM : M ≠ 0 := h.M_pos.ne'
  have hT : T ≠ 0 := h.T_pos.ne'
  have h2' : M * T * (2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg) = M + T * (D + Fg) := by
    rw [two_mul_dampingRatio_mul_naturalFreq (Fg := Fg) h.M_pos h.T_pos h.add_droop_pos]
    field_simp
  have hwn' : M * T * naturalFreq M T D Rg ^ 2 = D + Rg := by
    rw [naturalFreq_sq h.M_pos h.T_pos h.add_droop_pos.le]; field_simp
  calc M * T * deriv (deriv (freqDeviation M T D Rg Fg dP)) t +
        (M + T * (D + Fg)) * deriv (freqDeviation M T D Rg Fg dP) t +
        (D + Rg) * freqDeviation M T D Rg Fg dP t
      = M * T * (deriv (deriv (freqDeviation M T D Rg Fg dP)) t +
          2 * dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
            deriv (freqDeviation M T D Rg Fg dP) t +
          naturalFreq M T D Rg ^ 2 * freqDeviation M T D Rg Fg dP t) := by
            rw [← h2', ← hwn']; ring
    _ = M * T * -(dP / (M * T)) := hode
    _ = -dP := by field_simp

private lemma abs_freqDeviation_le_const {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |freqDeviation M T D Rg Fg dP t| ≤ |dP / (D + Rg)| *
      (2 + |(dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
        Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)|) := by
  rw [freqDeviation_eq_stepEnvelope, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hosc := abs_osc_le_of_nonneg (mul_pos h.dampingRatio_pos h.naturalFreq_pos).le ht
    (ω := dampedFreq M T D Rg Fg) (c₁ := 1)
    (c₂ := (dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
      Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2))
  calc |1 - stepEnvelope M T D Rg Fg t| ≤ |1| + |stepEnvelope M T D Rg Fg t| := abs_sub _ _
    _ ≤ 1 + (|1| + |(dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
          Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)|) := add_le_add (by norm_num) hosc
    _ = 2 + |(dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
          Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)| := by norm_num; ring

private lemma abs_deriv_freqDeviation_le_const {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (freqDeviation M T D Rg Fg dP) t| ≤ |dP / M| *
      (1 + |(1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
        (T * dampedFreq M T D Rg Fg)|) := by
  have heq : deriv (freqDeviation M T D Rg Fg dP) t = -(dP / M) *
      osc (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) (dampedFreq M T D Rg Fg) 1
        ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
          (T * dampedFreq M T D Rg Fg)) t := by
    rw [deriv_freqDeviation h dP t]; unfold osc; simp only [neg_mul]; ring
  rw [heq, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa using abs_osc_le_of_nonneg (mul_pos h.dampingRatio_pos h.naturalFreq_pos).le ht
    (ω := dampedFreq M T D Rg Fg) (c₁ := 1)
    (c₂ := (1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
      (T * dampedFreq M T D Rg Fg))

/-- Integrability of the one-sided Laplace integrand `t ↦ Δf(t) e^{-s t}` on `[0, ∞)` across the
open right half-plane `0 < s.re`. -/
theorem integrableOn_laplace_freqDeviation {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (freqDeviation M T D Rg Fg dP t : ℂ) * Complex.exp (-s * t))
      (Ici 0) volume := by
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (freqDeviation M T D Rg Fg dP t : ℂ))
      (volume.restrict (Ici 0)) :=
    (Complex.continuous_ofReal.comp
      (contDiff_freqDeviation M T D Rg Fg dP).continuous).aestronglyMeasurable
  refine TauCeti.integrableOn_mul_cexp_neg_mul
    (M := |dP / (D + Rg)| *
      (2 + |(dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
        Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)|))
    hf_meas (fun t ht ↦ ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_freqDeviation_le_const h dP ht

private lemma charPoly_ne_zero_of_re_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    {s : ℂ} (hs : 0 < s.re) :
    s ^ 2 + 2 * (dampingRatio M T D Rg Fg : ℂ) * naturalFreq M T D Rg * s +
      (naturalFreq M T D Rg : ℂ) ^ 2 ≠ 0 := by
  set σ : ℝ := dampingRatio M T D Rg Fg * naturalFreq M T D Rg
  set ωd : ℝ := dampedFreq M T D Rg Fg
  have hd : ((ωd ^ 2 : ℝ) : ℂ) + (σ : ℂ) ^ 2 = (naturalFreq M T D Rg : ℂ) ^ 2 := by
    exact_mod_cast dampedFreq_sq_add_sq h.dampingRatio_lt_one.le (by linarith [h.dampingRatio_pos])
  intro hzero
  have h2σ : 2 * (dampingRatio M T D Rg Fg : ℂ) * naturalFreq M T D Rg = 2 * (σ : ℂ) := by
    simp [σ, mul_assoc]
  have hsq : (s + (σ : ℂ)) * (s + (σ : ℂ)) = -((ωd ^ 2 : ℝ) : ℂ) := by
    have h0 : s ^ 2 + 2 * (σ : ℂ) * s + (naturalFreq M T D Rg : ℂ) ^ 2 = 0 := by
      rwa [← h2σ]
    linear_combination h0 + hd
  have hpos_re : 0 < s.re + σ := add_pos hs (mul_pos h.dampingRatio_pos h.naturalFreq_pos)
  have him := congrArg Complex.im hsq
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero, Complex.neg_im, neg_zero] at him
  have hs_im : s.im = 0 := by nlinarith
  have hre := congrArg Complex.re hsq
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero, hs_im, mul_zero, sub_zero, Complex.neg_re] at hre
  nlinarith [sq_pos_of_pos h.dampedFreq_pos]

/-- Exact one-sided complex Laplace transform identity
`∫_{0}^{∞} Δf(t) e^{-s t} dt = G(s) (-ΔP / s)` for every `s : ℂ` in the open right half-plane
`0 < s.re`. -/
theorem laplace_freqDeviation_eq {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ici (0 : ℝ), (freqDeviation M T D Rg Fg dP t : ℂ) * Complex.exp (-s * t)) =
      secondOrderTransferFun M T D Rg Fg s * (-(dP : ℂ) / s) := by
  set y : ℝ → ℝ := freqDeviation M T D Rg Fg dP
  set ζ := dampingRatio M T D Rg Fg
  set ωn := naturalFreq M T D Rg
  set c₀ : ℝ := -(dP / (M * T))
  set P : ℂ := s ^ 2 + 2 * (ζ : ℂ) * ωn * s + (ωn : ℂ) ^ 2
  have hs0 : s ≠ 0 := fun h0 ↦ lt_irrefl 0 (h0 ▸ hs)
  have hP : P ≠ 0 := charPoly_ne_zero_of_re_pos h hs
  set Ψ : ℝ → ℂ := fun t ↦
    -(((s + 2 * (ζ : ℂ) * ωn) * ((y t : ℝ) : ℂ) + ((deriv y t : ℝ) : ℂ) + (c₀ : ℂ) / s) *
      Complex.exp (-s * t))
  have hy_smooth : ContDiff ℝ ⊤ y := contDiff_freqDeviation M T D Rg Fg dP
  have hdy_smooth : ContDiff ℝ ⊤ (deriv y) := by
    have heq : deriv y = fun t ↦ -(dP / M) *
        osc (ζ * ωn) (dampedFreq M T D Rg Fg) 1
          ((1 - ζ * T * ωn) / (T * dampedFreq M T D Rg Fg)) t := by
      ext t; rw [deriv_freqDeviation h dP t]; unfold osc; simp only [neg_mul]; ring
    rw [heq]; exact contDiff_const.mul (contDiff_osc _ _ _ _)
  have hΨ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt Ψ (P * (((y t : ℝ) : ℂ) * Complex.exp (-s * t))) t := by
    intro t _
    have hy_d : HasDerivAt (fun x : ℝ ↦ ((y x : ℝ) : ℂ)) ((deriv y t : ℝ) : ℂ) t :=
      (hy_smooth.differentiable (by decide) t).hasDerivAt.ofReal_comp
    have hdy_d : HasDerivAt (fun x : ℝ ↦ ((deriv y x : ℝ) : ℂ)) ((deriv (deriv y) t : ℝ) : ℂ) t :=
      (hdy_smooth.differentiable (by decide) t).hasDerivAt.ofReal_comp
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (t : ℂ)) * (-s * 1)) t :=
      (((hasDerivAt_id t).ofReal_comp).const_mul (-s)).cexp
    have hA_d : HasDerivAt
        (fun x : ℝ ↦ (s + 2 * (ζ : ℂ) * ωn) * ((y x : ℝ) : ℂ) +
          ((deriv y x : ℝ) : ℂ) + (c₀ : ℂ) / s)
        ((s + 2 * (ζ : ℂ) * ωn) * ((deriv y t : ℝ) : ℂ) +
          ((deriv (deriv y) t : ℝ) : ℂ) + 0) t :=
      ((hy_d.const_mul (s + 2 * (ζ : ℂ) * ωn)).add hdy_d).add (hasDerivAt_const t ((c₀ : ℂ) / s))
    have hode_c : ((deriv (deriv y) t : ℝ) : ℂ) + 2 * (ζ : ℂ) * ωn * ((deriv y t : ℝ) : ℂ) +
        (ωn : ℂ) ^ 2 * ((y t : ℝ) : ℂ) = (c₀ : ℂ) := by exact_mod_cast freqDeviation_ode h dP t
    refine (hA_d.mul hexp_d).neg.congr_deriv ?_
    have hdd : ((deriv (deriv y) t : ℝ) : ℂ) =
        (c₀ : ℂ) - 2 * (ζ : ℂ) * ωn * ((deriv y t : ℝ) : ℂ) - (ωn : ℂ) ^ 2 * ((y t : ℝ) : ℂ) := by
      linear_combination hode_c
    rw [hdd]; dsimp only [P]; field_simp [hs0]; ring
  have hΨ_tendsto : Tendsto Ψ atTop (𝓝 0) := by
    set Cy := |dP / (D + Rg)| * (2 + |(ζ - T * ωn) / Real.sqrt (1 - ζ ^ 2)|)
    set Cdy := |dP / M| * (1 + |(1 - ζ * T * ωn) / (T * dampedFreq M T D Rg Fg)|)
    set B₀ := ‖s + 2 * (ζ : ℂ) * ωn‖ * Cy + Cdy + ‖(c₀ : ℂ) / s‖
    have hlim : Tendsto (fun t : ℝ ↦ B₀ * Real.exp (-s.re * t)) atTop (𝓝 0) := by
      have h1 := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul B₀
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have hy_b : ‖((y t : ℝ) : ℂ)‖ ≤ Cy := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_freqDeviation_le_const h dP ht
    have hdy_b : ‖((deriv y t : ℝ) : ℂ)‖ ≤ Cdy := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_deriv_freqDeviation_le_const h dP ht
    have hcoeff : ‖(s + 2 * (ζ : ℂ) * ωn) * ((y t : ℝ) : ℂ) +
        ((deriv y t : ℝ) : ℂ) + (c₀ : ℂ) / s‖ ≤ B₀ :=
      calc ‖(s + 2 * (ζ : ℂ) * ωn) * ((y t : ℝ) : ℂ) +
            ((deriv y t : ℝ) : ℂ) + (c₀ : ℂ) / s‖
          ≤ ‖(s + 2 * (ζ : ℂ) * ωn) * ((y t : ℝ) : ℂ) + ((deriv y t : ℝ) : ℂ)‖ +
            ‖(c₀ : ℂ) / s‖ := norm_add_le _ _
        _ ≤ ‖(s + 2 * (ζ : ℂ) * ωn) * ((y t : ℝ) : ℂ)‖ + ‖((deriv y t : ℝ) : ℂ)‖ +
            ‖(c₀ : ℂ) / s‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖s + 2 * (ζ : ℂ) * ωn‖ * ‖((y t : ℝ) : ℂ)‖ + ‖((deriv y t : ℝ) : ℂ)‖ +
            ‖(c₀ : ℂ) / s‖ := by rw [norm_mul]
        _ ≤ B₀ := add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hy_b (norm_nonneg _)) hdy_b) le_rfl
    rw [norm_neg]
    exact TauCeti.norm_mul_cexp_neg_mul_le hcoeff
  have hint_Ioi : IntegrableOn
      (fun t : ℝ ↦ P * (((y t : ℝ) : ℂ) * Complex.exp (-s * t))) (Ioi 0) volume :=
    ((integrableOn_laplace_freqDeviation h dP hs).mono_set Ioi_subset_Ici_self).const_mul P
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hΨ_deriv hint_Ioi hΨ_tendsto
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi, zero_sub] at hftc
  have hΨ0 : -Ψ 0 = P * (secondOrderTransferFun M T D Rg Fg s * (-(dP : ℂ) / s)) := by
    have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.M_pos.ne'
    have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.T_pos.ne'
    have hP_cancel : P * secondOrderTransferFun M T D Rg Fg s =
        (1 + s * (T : ℂ)) / ((M : ℂ) * T) := by
      rw [secondOrderTransferFun]
      change P * ((1 / ((M : ℂ) * T)) * ((1 + s * T) / P)) = (1 + s * T) / ((M : ℂ) * T)
      rw [← mul_assoc, mul_comm P, mul_assoc, mul_div_cancel₀ _ hP, one_div, inv_mul_eq_div]
    rw [← mul_assoc, hP_cancel]
    dsimp only [Ψ, y]
    rw [neg_neg, freqDeviation_zero, deriv_freqDeviation_zero h dP, maxRocof]
    simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.exp_zero, mul_one,
      c₀, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hs0, hM_c, hT_c]
    ring
  exact mul_left_cancel₀ hP (hftc.trans hΨ0)

end TimeDomain

/-! ### Part 6: Exact Frequency Nadir, Global Extremality, and Steady-State Convergence -/

section FrequencyMetrics

private lemma nadirArg_abs_lt_one {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    |(dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) /
      Real.sqrt (T * (Rg - Fg) / M)| < 1 := by
  set A := Real.sqrt (T * (Rg - Fg) / M)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr h.mul_sub_div_pos
  have hA_sq : A ^ 2 = T * (Rg - Fg) / M := Real.sq_sqrt h.mul_sub_div_pos.le
  have hTd_pos : 0 < (T * dampedFreq M T D Rg Fg) ^ 2 :=
    sq_pos_of_pos (mul_pos h.T_pos h.dampedFreq_pos)
  have hsq_lt : (dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) ^ 2 < A ^ 2 := by
    linarith [h.sq_sub_one_add_sq_dampedFreq, hA_sq]
  rw [abs_div, abs_of_pos hA_pos, div_lt_one hA_pos]
  exact (sq_lt_sq.mp hsq_lt).trans_eq (abs_of_pos hA_pos)

/-- Strict positivity `0 < t_m` of the post-contingency nadir time in the underdamped regime. -/
theorem nadirTime_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < nadirTime M T D Rg Fg :=
  div_pos (Real.arccos_pos.mpr (abs_lt.mp (nadirArg_abs_lt_one h)).2) h.dampedFreq_pos

/-- Upper bound `t_m < π / ω_d` placing the nadir time strictly within the first half-period of
the damped oscillation. -/
theorem nadirTime_lt_pi_div {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    nadirTime M T D Rg Fg < Real.pi / dampedFreq M T D Rg Fg :=
  div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr (abs_lt.mp (nadirArg_abs_lt_one h)).1)
    h.dampedFreq_pos

private lemma cos_dampedFreq_mul_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    Real.cos (dampedFreq M T D Rg Fg * nadirTime M T D Rg Fg) =
      (dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) /
        Real.sqrt (T * (Rg - Fg) / M) := by
  have hx := abs_lt.mp (nadirArg_abs_lt_one h)
  rw [nadirTime, mul_div_cancel₀ _ h.dampedFreq_pos.ne']
  exact Real.cos_arccos hx.1.le hx.2.le

private lemma sin_dampedFreq_mul_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    Real.sin (dampedFreq M T D Rg Fg * nadirTime M T D Rg Fg) =
      (T * dampedFreq M T D Rg Fg) / Real.sqrt (T * (Rg - Fg) / M) := by
  set A := Real.sqrt (T * (Rg - Fg) / M)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr h.mul_sub_div_pos
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hA_sq : A ^ 2 = T * (Rg - Fg) / M := Real.sq_sqrt h.mul_sub_div_pos.le
  rw [nadirTime, mul_div_cancel₀ _ h.dampedFreq_pos.ne', Real.sin_arccos]
  have h1 : 1 - ((dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg - 1) / A) ^ 2 =
      ((T * dampedFreq M T D Rg Fg) / A) ^ 2 := by
    have hsq := h.sq_sub_one_add_sq_dampedFreq
    rw [← hA_sq] at hsq; field_simp; linarith
  rw [h1, Real.sqrt_sq (div_pos (mul_pos h.T_pos h.dampedFreq_pos) hA_pos).le]

/-- Sine-shifted representation of the frequency derivative `Δf'(t)`, making its sign change at
`t_m = nadirTime M T D Rg Fg` manifest. -/
theorem deriv_freqDeviation_eq_sin_sub {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP t : ℝ) :
    deriv (freqDeviation M T D Rg Fg dP) t =
      -(dP / M) * (Real.sqrt (T * (Rg - Fg) / M) / (T * dampedFreq M T D Rg Fg)) *
        Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
        Real.sin (dampedFreq M T D Rg Fg * (nadirTime M T D Rg Fg - t)) := by
  have hA_ne : Real.sqrt (T * (Rg - Fg) / M) ≠ 0 := (Real.sqrt_pos.mpr h.mul_sub_div_pos).ne'
  have hT_ne : T ≠ 0 := h.T_pos.ne'
  have hωd_ne : dampedFreq M T D Rg Fg ≠ 0 := h.dampedFreq_pos.ne'
  have hsin_sub : Real.sin (dampedFreq M T D Rg Fg * (nadirTime M T D Rg Fg - t)) =
      (T * dampedFreq M T D Rg Fg / Real.sqrt (T * (Rg - Fg) / M)) *
        (Real.cos (dampedFreq M T D Rg Fg * t) +
          ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
            (T * dampedFreq M T D Rg Fg)) * Real.sin (dampedFreq M T D Rg Fg * t)) := by
    rw [mul_sub, Real.sin_sub, sin_dampedFreq_mul_nadirTime h, cos_dampedFreq_mul_nadirTime h]
    set A := Real.sqrt (T * (Rg - Fg) / M)
    set ωd := dampedFreq M T D Rg Fg
    field_simp; ring
  rw [deriv_freqDeviation h dP t, hsin_sub]
  set A := Real.sqrt (T * (Rg - Fg) / M)
  set ωd := dampedFreq M T D Rg Fg
  field_simp

/-- Stationarity `Δf'(t_m) = 0` of the post-contingency frequency trajectory at the nadir time. -/
theorem deriv_freqDeviation_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) :
    deriv (freqDeviation M T D Rg Fg dP) (nadirTime M T D Rg Fg) = 0 := by
  rw [deriv_freqDeviation_eq_sin_sub h dP (nadirTime M T D Rg Fg)]; simp

private lemma stepEnvelope_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    stepEnvelope M T D Rg Fg (nadirTime M T D Rg Fg) =
      -Real.sqrt (T * (Rg - Fg) / M) *
        Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * nadirTime M T D Rg Fg) := by
  have hA_ne : Real.sqrt (T * (Rg - Fg) / M) ≠ 0 := (Real.sqrt_pos.mpr h.mul_sub_div_pos).ne'
  have hA_sq : Real.sqrt (T * (Rg - Fg) / M) ^ 2 = T * (Rg - Fg) / M :=
    Real.sq_sqrt h.mul_sub_div_pos.le
  have hs_ne : Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr h.one_sub_dampingRatio_sq_pos).ne'
  have hquad := h.one_sub_two_zeta_add_sq
  have htrig : 1 * Real.cos (dampedFreq M T D Rg Fg * nadirTime M T D Rg Fg) +
      ((dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
        Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2)) *
        Real.sin (dampedFreq M T D Rg Fg * nadirTime M T D Rg Fg) =
      -Real.sqrt (T * (Rg - Fg) / M) := by
    rw [cos_dampedFreq_mul_nadirTime h, sin_dampedFreq_mul_nadirTime h, dampedFreq_def]
    set A := Real.sqrt (T * (Rg - Fg) / M)
    set ζ := dampingRatio M T D Rg Fg
    set ωn := naturalFreq M T D Rg
    set s := Real.sqrt (1 - ζ ^ 2)
    calc 1 * ((ζ * T * ωn - 1) / A) + (ζ - T * ωn) / s * (T * (ωn * s) / A)
        = -(1 - 2 * ζ * T * ωn + T ^ 2 * ωn ^ 2) / A := by field_simp; ring
      _ = -(A ^ 2) / A := by rw [hquad, ← hA_sq]
      _ = -A := by field_simp
  simp only [stepEnvelope, osc, neg_mul]
  rw [htrig]; ring

/-- Exact evaluation `Δf(t_m) = freqNadir M T D Rg Fg dP` of the frequency trajectory at the nadir
time. -/
theorem freqDeviation_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) (dP : ℝ) :
    freqDeviation M T D Rg Fg dP (nadirTime M T D Rg Fg) = freqNadir M T D Rg Fg dP := by
  rw [freqDeviation_eq_stepEnvelope, stepEnvelope_nadirTime h, freqNadir]; ring

private lemma deriv_stepEnvelope_eq_sin_sub {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (t : ℝ) :
    deriv (stepEnvelope M T D Rg Fg) t =
      -((D + Rg) / M) * (Real.sqrt (T * (Rg - Fg) / M) / (T * dampedFreq M T D Rg Fg)) *
        Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
        Real.sin (dampedFreq M T D Rg Fg * (nadirTime M T D Rg Fg - t)) := by
  have hDR : D + Rg ≠ 0 := h.add_droop_pos.ne'
  have heq : freqDeviation M T D Rg Fg (D + Rg) =
      fun x ↦ -(1 : ℝ) + stepEnvelope M T D Rg Fg x := by
    ext x; rw [freqDeviation_eq_stepEnvelope, div_self hDR]; ring
  have hd : deriv (freqDeviation M T D Rg Fg (D + Rg)) t = deriv (stepEnvelope M T D Rg Fg) t := by
    rw [heq, deriv_const_add]
  rw [← hd, deriv_freqDeviation_eq_sin_sub h (D + Rg) t]

private lemma stepEnvelope_bounds_of_nonneg {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - stepEnvelope M T D Rg Fg t ≤ 1 - stepEnvelope M T D Rg Fg (nadirTime M T D Rg Fg) ∧
      |1 - stepEnvelope M T D Rg Fg t| ≤ 1 - stepEnvelope M T D Rg Fg (nadirTime M T D Rg Fg) := by
  set ψ := stepEnvelope M T D Rg Fg
  set tm := nadirTime M T D Rg Fg
  set ζ := dampingRatio M T D Rg Fg
  set ωn := naturalFreq M T D Rg
  set ωd := dampedFreq M T D Rg Fg
  have hψ_tm_neg : ψ tm < 0 := by
    dsimp only [ψ, tm]; rw [stepEnvelope_nadirTime h]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr h.mul_sub_div_pos))
      (Real.exp_pos _)
  rcases le_total t tm with h_le | h_ge
  · have hantitone : AntitoneOn ψ (Icc 0 tm) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 tm)
        (contDiff_osc _ _ _ _).continuous.continuousOn
        ((contDiff_osc _ _ _ _).differentiable (by decide)).differentiableOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      dsimp only [ψ]; rw [deriv_stepEnvelope_eq_sin_sub h x]
      have harg_nonneg : 0 ≤ ωd * (tm - x) :=
        mul_nonneg h.dampedFreq_pos.le (sub_nonneg.mpr hx.2.le)
      have harg_le_pi : ωd * (tm - x) ≤ Real.pi := by
        have hlt : tm - x < Real.pi / ωd := by linarith [nadirTime_lt_pi_div h, hx.1]
        rw [mul_comm]
        exact ((lt_div_iff₀ h.dampedFreq_pos).mp hlt).le
      have hsin : 0 ≤ Real.sin (ωd * (tm - x)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg harg_le_pi
      have hpos : 0 ≤ ((D + Rg) / M) * (Real.sqrt (T * (Rg - Fg) / M) / (T * ωd)) *
          Real.exp (-ζ * ωn * x) * Real.sin (ωd * (tm - x)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_pos h.add_droop_pos h.M_pos).le
          (div_pos (Real.sqrt_pos.mpr h.mul_sub_div_pos) (mul_pos h.T_pos h.dampedFreq_pos)).le)
          (Real.exp_pos _).le) hsin
      linarith
    have hψ_ge : ψ tm ≤ ψ t := hantitone ⟨ht, h_le⟩ ⟨(nadirTime_pos h).le, le_rfl⟩ h_le
    have hψ_le_one : ψ t ≤ 1 :=
      (hantitone ⟨le_rfl, (nadirTime_pos h).le⟩ ⟨ht, h_le⟩ ht).trans_eq (osc_zero _ _ _ _)
    exact ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  · set E : ℝ → ℝ := fun x ↦ ψ x ^ 2 + (deriv ψ x / ωn) ^ 2
    have hψ_diff : Differentiable ℝ ψ := (contDiff_osc _ _ _ _).differentiable (by decide)
    have hdψ_diff : Differentiable ℝ (deriv ψ) := by
      change Differentiable ℝ (deriv (osc _ _ _ _))
      rw [deriv_osc]; exact (contDiff_osc _ _ _ _).differentiable (by decide)
    have hωn_ne : ωn ≠ 0 := h.naturalFreq_pos.ne'
    have hE_deriv : ∀ x : ℝ, HasDerivAt E (-(4 * ζ / ωn) * deriv ψ x ^ 2) x := by
      intro x
      have h1 := hasDerivAt_sq_fn (hψ_diff x)
      have h2 : HasDerivAt (fun u ↦ (deriv ψ u / ωn) ^ 2)
          (2 * (deriv ψ x / ωn) * (deriv (deriv ψ) x / ωn)) x := by
        have hd_div : DifferentiableAt ℝ (fun u ↦ deriv ψ u / ωn) x :=
          (hdψ_diff x).div_const ωn
        have hderiv_div : deriv (fun u ↦ deriv ψ u / ωn) x = deriv (deriv ψ) x / ωn :=
          deriv_div_const ωn
        simpa [hderiv_div] using hasDerivAt_sq_fn hd_div
      have hsq : (ζ * ωn) ^ 2 + ωd ^ 2 = ωn ^ 2 := by
        rw [add_comm]
        exact dampedFreq_sq_add_sq h.dampingRatio_lt_one.le (by linarith [h.dampingRatio_pos])
      have hode : deriv (deriv ψ) x + 2 * (ζ * ωn) * deriv ψ x + ωn ^ 2 * ψ x = 0 := by
        rw [← hsq]; exact osc_ode _ _ _ _ x
      refine (h1.add h2).congr_deriv ?_
      have hdd : deriv (deriv ψ) x = -2 * ζ * ωn * deriv ψ x - ωn ^ 2 * ψ x := by linarith
      rw [hdd]; field_simp; ring
    have hE_anti : Antitone E := by
      refine antitone_of_deriv_nonpos (fun x ↦ (hE_deriv x).differentiableAt) fun x ↦ ?_
      rw [(hE_deriv x).deriv]
      have hpos : 0 ≤ (4 * ζ / ωn) * deriv ψ x ^ 2 :=
        mul_nonneg (div_pos (mul_pos (by norm_num) h.dampingRatio_pos) h.naturalFreq_pos).le
          (sq_nonneg _)
      linarith
    have hdψ_tm : deriv ψ tm = 0 := by
      dsimp only [ψ, tm]; rw [deriv_stepEnvelope_eq_sin_sub h]; simp
    have hsq_le : ψ t ^ 2 ≤ ψ tm ^ 2 :=
      calc ψ t ^ 2 ≤ E t := le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ E tm := hE_anti h_ge
        _ = ψ tm ^ 2 := by simp [E, hdψ_tm]
    have habs : |ψ t| ≤ -ψ tm := by
      have h1 : |ψ t| ≤ |ψ tm| := sq_le_sq.mp hsq_le
      rwa [abs_of_neg hψ_tm_neg] at h1
    have hneg_le : -ψ t ≤ |ψ t| := neg_le_abs _
    refine ⟨by linarith, ?_⟩
    calc |1 - ψ t| = |1 + -ψ t| := by ring_nf
      _ ≤ |1| + |-ψ t| := abs_add_le _ _
      _ = 1 + |ψ t| := by simp
      _ ≤ 1 - ψ tm := by linarith

/-- Global extremality of the frequency nadir across `[0, ∞)`: for every `t ≥ 0`,
`|Δf(t)| ≤ |Δf_max|`. -/
theorem abs_freqDeviation_le_abs_freqNadir {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |freqDeviation M T D Rg Fg dP t| ≤ |freqNadir M T D Rg Fg dP| := by
  have hb := (stepEnvelope_bounds_of_nonneg h ht).2
  have hnadir_pos : 0 < 1 - stepEnvelope M T D Rg Fg (nadirTime M T D Rg Fg) := by
    rw [stepEnvelope_nadirTime h]
    have hpos : 0 < Real.sqrt (T * (Rg - Fg) / M) *
        Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * nadirTime M T D Rg Fg) :=
      mul_pos (Real.sqrt_pos.mpr h.mul_sub_div_pos) (Real.exp_pos _)
    linarith
  rw [← freqDeviation_nadirTime h dP, freqDeviation_eq_stepEnvelope,
    freqDeviation_eq_stepEnvelope, abs_mul, abs_mul, abs_of_pos hnadir_pos]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- Signed global lower bound `Δf_max ≤ Δf(t)` for all `t ≥ 0` under a loss-of-generation or
load-increase disturbance `0 ≤ ΔP`. -/
theorem freqNadir_le_freqDeviation_of_nonneg {M T D Rg Fg dP : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) (hdP : 0 ≤ dP) {t : ℝ} (ht : 0 ≤ t) :
    freqNadir M T D Rg Fg dP ≤ freqDeviation M T D Rg Fg dP t := by
  have hb := (stepEnvelope_bounds_of_nonneg h ht).1
  have hcoef : -(dP / (D + Rg)) ≤ 0 := neg_nonpos.mpr (div_nonneg hdP h.add_droop_pos.le)
  rw [← freqDeviation_nadirTime h dP, freqDeviation_eq_stepEnvelope, freqDeviation_eq_stepEnvelope]
  exact mul_le_mul_of_nonpos_left hb hcoef

/-- Strict dominance `|Δf_ss| < |Δf_max|` of the post-contingency frequency nadir over the
quasi-steady-state frequency deviation for any nonzero step disturbance `ΔP ≠ 0`. -/
theorem abs_steadyStateFreqDev_lt_abs_freqNadir {M T D Rg Fg dP : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) (hdP : dP ≠ 0) :
    |steadyStateFreqDev D Rg dP| < |freqNadir M T D Rg Fg dP| := by
  have hcoef : 0 < |-(dP / (D + Rg))| :=
    abs_pos.mpr (neg_ne_zero.mpr (div_ne_zero hdP h.add_droop_pos.ne'))
  have hov : 0 < Real.sqrt (T * (Rg - Fg) / M) *
      Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * nadirTime M T D Rg Fg) :=
    mul_pos (Real.sqrt_pos.mpr h.mul_sub_div_pos) (Real.exp_pos _)
  have h1_pos : 0 < 1 + Real.sqrt (T * (Rg - Fg) / M) *
      Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * nadirTime M T D Rg Fg) := by
    linarith
  rw [steadyStateFreqDev, freqNadir, abs_mul, abs_of_pos h1_pos]
  exact lt_mul_of_one_lt_right hcoef (by linarith)

/-- Global extremality of the initial Rate of Change of Frequency across `[0, ∞)`: for every
`t ≥ 0`, `|Δf'(t)| ≤ |ḟ_max| = |ΔP / M|`. -/
theorem abs_deriv_freqDeviation_le_abs_maxRocof {M T D Rg Fg : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) (dP : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (freqDeviation M T D Rg Fg dP) t| ≤ |maxRocof M dP| := by
  set ζ := dampingRatio M T D Rg Fg
  set ωn := naturalFreq M T D Rg
  set ωd := dampedFreq M T D Rg Fg
  set β := (1 - ζ * T * ωn) / (T * ωd)
  set g : ℝ → ℝ := osc (ζ * ωn) ωd 1 β
  suffices hg_le : |g t| ≤ 1 by
    have hderiv : deriv (freqDeviation M T D Rg Fg dP) t = maxRocof M dP * g t := by
      rw [deriv_freqDeviation h dP t, maxRocof]
      dsimp only [g, osc, ζ, ωn, ωd, β]; simp only [neg_mul]; ring
    rw [hderiv, abs_mul]
    exact (mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)).trans_eq (mul_one _)
  have hσ_pos : 0 < ζ * ωn := mul_pos h.dampingRatio_pos h.naturalFreq_pos
  have hg0 : g 0 = 1 := osc_zero _ _ _ _
  have hdg0 : deriv g 0 = -((D + Fg) / M) := by
    have hT_ne : T ≠ 0 := h.T_pos.ne'
    have hωd_ne : ωd ≠ 0 := h.dampedFreq_pos.ne'
    have hM_ne : M ≠ 0 := h.M_pos.ne'
    have h2 := two_mul_dampingRatio_mul_naturalFreq (Fg := Fg) h.M_pos h.T_pos h.add_droop_pos
    change deriv (osc (ζ * ωn) ωd 1 β) 0 = _
    rw [deriv_osc, osc_zero]
    have hβ : -(ζ * ωn) * 1 + ωd * β = 1 / T - 2 * ζ * ωn := by
      dsimp only [β]; field_simp; ring
    rw [hβ, h2]; field_simp; ring
  have h1_4z : 0 < 1 + 4 * ζ ^ 2 := by linarith [sq_nonneg ζ]
  have hden_pos : 0 < ωn ^ 2 * (1 + 4 * ζ ^ 2) := mul_pos (sq_pos_of_pos h.naturalFreq_pos) h1_4z
  set d := 1 / (ωn ^ 2 * (1 + 4 * ζ ^ 2))
  set c := 2 * d * ζ * ωn
  have hd_pos : 0 < d := div_pos one_pos hden_pos
  have hc_pos : 0 < c := mul_pos (mul_pos (mul_pos two_pos hd_pos) h.dampingRatio_pos)
    h.naturalFreq_pos
  set V : ℝ → ℝ := fun x ↦ g x ^ 2 + 2 * c * g x * deriv g x + d * deriv g x ^ 2
  have hg_diff : Differentiable ℝ g := (contDiff_osc _ _ _ _).differentiable (by decide)
  have hdg_diff : Differentiable ℝ (deriv g) := by
    change Differentiable ℝ (deriv (osc _ _ _ _))
    rw [deriv_osc]; exact (contDiff_osc _ _ _ _).differentiable (by decide)
  have hV_deriv : ∀ x : ℝ, HasDerivAt V (-2 * c * ωn ^ 2 * g x ^ 2) x := by
    intro x
    have h1 := hasDerivAt_sq_fn (hg_diff x)
    have h2 : HasDerivAt (fun u ↦ 2 * c * g u * deriv g u)
        ((2 * c * deriv g x) * deriv g x + (2 * c * g x) * deriv (deriv g) x) x :=
      ((hg_diff x).hasDerivAt.const_mul (2 * c)).mul (hdg_diff x).hasDerivAt
    have h3 : HasDerivAt (fun u ↦ d * deriv g u ^ 2)
        (d * (2 * deriv g x * deriv (deriv g) x)) x :=
      (hasDerivAt_sq_fn (hdg_diff x)).const_mul d
    have hsq : (ζ * ωn) ^ 2 + ωd ^ 2 = ωn ^ 2 := by
      rw [add_comm]
      exact dampedFreq_sq_add_sq h.dampingRatio_lt_one.le (by linarith [h.dampingRatio_pos])
    have hode : deriv (deriv g) x + 2 * (ζ * ωn) * deriv g x + ωn ^ 2 * g x = 0 := by
      rw [← hsq]; exact osc_ode _ _ _ _ x
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hdd : deriv (deriv g) x = -2 * ζ * ωn * deriv g x - ωn ^ 2 * g x := by linarith
    have hωn_ne : ωn ≠ 0 := h.naturalFreq_pos.ne'
    have h1_4z_ne : 1 + 4 * ζ ^ 2 ≠ 0 := h1_4z.ne'
    rw [hdd]; dsimp only [c, d]; field_simp; ring
  have hV_anti : Antitone V := by
    refine antitone_of_deriv_nonpos (fun x ↦ (hV_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hV_deriv x).deriv]
    have hpos : 0 ≤ 2 * c * ωn ^ 2 * g x ^ 2 :=
      mul_nonneg (mul_nonneg (mul_pos two_pos hc_pos).le (sq_nonneg ωn)) (sq_nonneg (g x))
    linarith
  have hV0_le : V 0 ≤ 1 := by
    set γ := (D + Fg) / M
    have hγ_nonneg : 0 ≤ γ := div_nonneg h.add_turbine_nonneg h.M_pos.le
    have hγ_lt : γ < 4 * ζ * ωn := by
      have h2 := two_mul_dampingRatio_mul_naturalFreq (Fg := Fg) h.M_pos h.T_pos h.add_droop_pos
      have hM_ne : M ≠ 0 := h.M_pos.ne'
      have hT_ne : T ≠ 0 := h.T_pos.ne'
      have hrel : 2 * ζ * ωn = 1 / T + γ := by rw [h2]; dsimp only [γ]; field_simp
      linarith [div_pos one_pos h.T_pos]
    have hV0_eq : V 0 = 1 + d * γ * (γ - 4 * ζ * ωn) := by
      dsimp only [V, c]; rw [hg0, hdg0]; ring
    rw [hV0_eq]
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd_pos.le hγ_nonneg)
      (sub_nonpos.mpr hγ_lt.le)]
  have h1_pos : 0 < 1 + |β| := by linarith [abs_nonneg β]
  set B := max t ((Real.log (1 + |β|) + 1) / (ζ * ωn))
  have hlog_pos : 0 < (Real.log (1 + |β|) + 1) / (ζ * ωn) := by
    refine div_pos ?_ hσ_pos
    linarith [Real.log_nonneg (show 1 ≤ 1 + |β| by linarith [abs_nonneg β])]
  have hB_pos : 0 < B := lt_of_lt_of_le hlog_pos (le_max_right _ _)
  have hgB_lt : g B ^ 2 < 1 := by
    have hB_ge : (Real.log (1 + |β|) + 1) / (ζ * ωn) ≤ B := le_max_right _ _
    have hexp_lt : -(ζ * ωn) * B < -Real.log (1 + |β|) := by
      have hmul : Real.log (1 + |β|) + 1 ≤ B * (ζ * ωn) := (div_le_iff₀ hσ_pos).mp hB_ge
      linarith [show -(ζ * ωn) * B = -(B * (ζ * ωn)) by ring]
    have habsB : |g B| < 1 :=
      calc |g B| ≤ (|1| + |β|) * Real.exp (-(ζ * ωn) * B) := abs_osc_le_exp _ _ _ _ B
        _ = (1 + |β|) * Real.exp (-(ζ * ωn) * B) := by norm_num
        _ < (1 + |β|) * Real.exp (-Real.log (1 + |β|)) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt) h1_pos
        _ = 1 := by rw [Real.exp_neg, Real.exp_log h1_pos, mul_inv_cancel₀ h1_pos.ne']
    rwa [sq_lt_one_iff_abs_lt_one]
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hB_pos.le⟩ (hg_diff.continuous.pow 2).continuousOn
  have hg_t_le : g t ^ 2 ≤ g t₁ ^ 2 := ht₁_max ⟨ht, le_max_left _ _⟩
  have hg_t1_le : g t₁ ^ 2 ≤ 1 := by
    rcases eq_or_lt_of_le ht₁_mem.1 with rfl | ht₁_pos
    · rw [hg0]; norm_num
    · rcases eq_or_lt_of_le ht₁_mem.2 with rfl | ht₁_lt_B
      · exact hgB_lt.le
      · have hloc : IsLocalMax (fun x ↦ g x ^ 2) t₁ :=
          ht₁_max.isLocalMax (Icc_mem_nhds ht₁_pos ht₁_lt_B)
        have hzero : 2 * g t₁ * deriv g t₁ = 0 := by
          rw [← (hasDerivAt_sq_fn (hg_diff t₁)).deriv]
          exact hloc.deriv_eq_zero
        rcases mul_eq_zero.mp hzero with h2g | hdg1
        · have hg1 : g t₁ = 0 := by linarith
          rw [hg1]; norm_num
        · calc g t₁ ^ 2 = V t₁ := by simp [V, hdg1]
            _ ≤ V 0 := hV_anti ht₁_pos.le
            _ ≤ 1 := hV0_le
  have hg_sq_le : g t ^ 2 ≤ 1 := hg_t_le.trans hg_t1_le
  rwa [← sq_le_one_iff_abs_le_one]

/-- Asymptotic convergence `Δf(t) → Δf_ss = -ΔP / (D + R_g)` of the post-contingency frequency
deviation to its quasi-steady-state value as `t → ∞`. -/
theorem tendsto_freqDeviation_atTop {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) :
    Tendsto (freqDeviation M T D Rg Fg dP) atTop (𝓝 (steadyStateFreqDev D Rg dP)) := by
  rw [funext (freqDeviation_eq_stepEnvelope M T D Rg Fg dP), steadyStateFreqDev]
  have hlim : Tendsto (stepEnvelope M T D Rg Fg) atTop (𝓝 0) :=
    tendsto_osc_atTop (dampedFreq M T D Rg Fg) 1
      ((dampingRatio M T D Rg Fg - T * naturalFreq M T D Rg) /
        Real.sqrt (1 - dampingRatio M T D Rg Fg ^ 2))
      (mul_pos h.dampingRatio_pos h.naturalFreq_pos)
  have h1 : Tendsto (fun t ↦ -(dP / (D + Rg)) * (1 - stepEnvelope M T D Rg Fg t))
      atTop (𝓝 (-(dP / (D + Rg)) * (1 - 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).const_mul (-(dP / (D + Rg)))
  simpa using h1

/-- Asymptotic decay `Δf'(t) → 0` of the post-contingency Rate of Change of Frequency as `t → ∞`. -/
theorem tendsto_deriv_freqDeviation_atTop {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    (dP : ℝ) :
    Tendsto (deriv (freqDeviation M T D Rg Fg dP)) atTop (𝓝 0) := by
  have heq : deriv (freqDeviation M T D Rg Fg dP) = fun t ↦
      -(dP / M) *
        osc (dampingRatio M T D Rg Fg * naturalFreq M T D Rg) (dampedFreq M T D Rg Fg) 1
          ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
            (T * dampedFreq M T D Rg Fg)) t := by
    ext t; rw [deriv_freqDeviation h dP t]; unfold osc; simp only [neg_mul]; ring
  rw [heq]
  simpa using (tendsto_osc_atTop (dampedFreq M T D Rg Fg) 1
    ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
      (T * dampedFreq M T D Rg Fg))
    (mul_pos h.dampingRatio_pos h.naturalFreq_pos)).const_mul (-(dP / M))

end FrequencyMetrics

end Papers.arxiv_1904_03030
