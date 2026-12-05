module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Matthias Kawski, "Weak
   Measure-Valued Solutions of a Nonlinear Hyperbolic Conservation Law", arXiv:1903.00797
   (2019-12-26 revision; journal version SIAM J. Math. Anal., 2021,
   DOI: https://doi.org/10.1137/19m1309109), https://arxiv.org/abs/1903.00797. Original preprint
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Definitions and Preliminary Spaces for Measure-Valued Hyperbolic Conservation Laws

This module develops the canonical Borel measure carriers, nonlocal velocity law, refined
Lebesgue–atomic decomposition interfaces, bi-Lipschitz characteristic curve space, characteristic
integral operator, semiflow, Lagrangian solution, weak test space, and measure-valued weak solution
for a scalar hyperbolic conservation law on `[0, 1)` with nonlocal load-dependent velocity and
finite Borel measure initial and boundary influx data (`arXiv:1903.00797`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Velocity laws**: `IsVelocityLaw`, `canonicalVelocity`, `isVelocityLaw_canonicalVelocity`.
- **Measure carriers, total load, and decomposition interfaces**: `stateMass`, `influxMass`,
  `vmin`, `remainingMass`, `cumulativeInflux`, `HasZeroSingularContinuousPart`,
  `hasZeroSingularContinuousPart_iff`, `hasZeroSingularContinuousPart_iff_forall_null_disjoint`,
  `exists_finset_atomicPart_compl_lt`, `exists_pos_measureReal_Icc_lt`,
  `exists_stepBound_diffusePart`.
- **Bi-Lipschitz curve space and characteristic integral operator**: `omegaCurveSet`,
  `sup_mem_omegaCurveSet`, `inf_mem_omegaCurveSet`, `isClosed_omegaCurveSet`,
  `completeSpace_omegaCurveSet`, `omegaCurveSet_nonempty`, `charIntegralOp`,
  `charIntegralOp_mem_omegaCurveSet`, `mapsTo_charIntegralOp_omegaCurveSet`.
- **Semiflows, pushforward states, and Lagrangian solutions**: `IsSemiflowOf`,
  `eq_add_intervalIntegral_of_isSemiflowOf`, `isSemiflowOf_eq_on`, `pushforwardState`,
  `pushforwardState_apply_real`, `pushforwardState_integral`, `extendMeasureCurve`,
  `totalLoadCurve`, `IsLagrangianSolution`.
- **Weak test functions and measure-valued weak solutions**: `IsWeakTestFunction`,
  `IsLiteralWeakTestFunction`, `IsWeakTestFunction.isLiteralWeakTestFunction`, `IsWeakSolution`.

## Source correspondence

`JGMK-Dec24.tex`:
- Section 2.2 (lines 455–466) and Section 3.2 (lines 691–693):
  `IsVelocityLaw`, `canonicalVelocity`, `isVelocityLaw_canonicalVelocity`.
- Section 2.3 (system (2.2), lines 529–583) and Section 3.2 (equations (3.2), (3.5), (3.6),
  lines 695–741): `stateMass`, `influxMass`, `vmin`, `remainingMass`, `cumulativeInflux`,
  `HasZeroSingularContinuousPart`, `exists_finset_atomicPart_compl_lt`,
  `exists_pos_measureReal_Icc_lt`, `exists_stepBound_diffusePart`.
- Section 3.2 (equation (3.7), Lemmas 3.1–3.3, equation (3.8), lines 742–799):
  `omegaCurveSet`, `sup_mem_omegaCurveSet`, `inf_mem_omegaCurveSet`,
  `isClosed_omegaCurveSet`, `completeSpace_omegaCurveSet`, `charIntegralOp`,
  `charIntegralOp_mem_omegaCurveSet`.
- Section 3.4 (Definition 3.6, equations (3.38a)–(3.38b), Definition 3.7, equation (3.39),
  Remark 3.8, lines 1488–1591):
  `IsSemiflowOf`, `eq_add_intervalIntegral_of_isSemiflowOf`, `isSemiflowOf_eq_on`,
  `pushforwardState`, `pushforwardState_apply_real`, `pushforwardState_integral`,
  `extendMeasureCurve`, `totalLoadCurve`, `IsLagrangianSolution`.
- Section 4.1 (equation (4.1), Definition 4.1, equation (4.2), lines 1674–1705):
  `IsWeakTestFunction`, `IsLiteralWeakTestFunction`,
  `IsWeakTestFunction.isLiteralWeakTestFunction`, `IsWeakSolution`.

## Implementation notes

See `README.md` (`## Formalization Notes`, Note 2) for the closed-domain `[0, 1]` regularity and
uniform time-Lipschitz refinement of the weak test space `IsWeakTestFunction` relative to the
literal half-open definition `IsLiteralWeakTestFunction` in Section 4.1 (equation (4.1),
lines 1674–1685).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Nonlocal velocity laws and canonical benchmark -/

section VelocityLaw

/-- Admissible nonlocal velocity law `α : ℝ → ℝ` with Lipschitz constant `L`: normalized by
`α 0 = 1`, strictly decreasing and strictly positive on `[0, ∞)`, and `L`-Lipschitz on `[0, ∞)`. -/
def IsVelocityLaw (α : ℝ → ℝ) (L : ℝ) : Prop :=
  α 0 = 1 ∧ StrictAntiOn α (Ici 0) ∧ (∀ W ≥ 0, 0 < α W) ∧
    ∀ W₁ ≥ 0, ∀ W₂ ≥ 0, |α W₁ - α W₂| ≤ L * |W₁ - W₂|

@[simp, grind =]
theorem isVelocityLaw_iff (α : ℝ → ℝ) (L : ℝ) :
    IsVelocityLaw α L ↔
      α 0 = 1 ∧ StrictAntiOn α (Ici 0) ∧ (∀ W ≥ 0, 0 < α W) ∧
        ∀ W₁ ≥ 0, ∀ W₂ ≥ 0, |α W₁ - α W₂| ≤ L * |W₁ - W₂| :=
  Iff.rfl

theorem isVelocityLaw_def (α : ℝ → ℝ) (L : ℝ) :
    IsVelocityLaw α L = (α 0 = 1 ∧ StrictAntiOn α (Ici 0) ∧ (∀ W ≥ 0, 0 < α W) ∧
      ∀ W₁ ≥ 0, ∀ W₂ ≥ 0, |α W₁ - α W₂| ≤ L * |W₁ - W₂|) := rfl

/-- An admissible velocity law takes value `1` at zero load. -/
theorem IsVelocityLaw.apply_zero {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) : α 0 = 1 := hα.1

/-- An admissible velocity law is strictly decreasing on `[0, ∞)`. -/
theorem IsVelocityLaw.strictAntiOn {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) :
    StrictAntiOn α (Ici 0) := hα.2.1

/-- An admissible velocity law is antitone on `[0, ∞)`. -/
theorem IsVelocityLaw.antitoneOn {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) :
    AntitoneOn α (Ici 0) := hα.strictAntiOn.antitoneOn

/-- An admissible velocity law is strictly positive on `[0, ∞)`. -/
theorem IsVelocityLaw.pos {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) {W : ℝ} (hW : 0 ≤ W) :
    0 < α W := hα.2.2.1 W hW

/-- An admissible velocity law satisfies `|α W₁ - α W₂| ≤ L * |W₁ - W₂|` for `W₁, W₂ ≥ 0`. -/
theorem IsVelocityLaw.abs_sub_le {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) {W₁ W₂ : ℝ}
    (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) :
    |α W₁ - α W₂| ≤ L * |W₁ - W₂| := hα.2.2.2 W₁ hW₁ W₂ hW₂

/-- Every Lipschitz constant of an admissible velocity law is strictly positive. -/
theorem IsVelocityLaw.pos_lip {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) : 0 < L := by
  have hlt : α 1 < α 0 :=
    hα.strictAntiOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  have hlip := hα.abs_sub_le le_rfl zero_le_one
  rw [hα.apply_zero, zero_sub, abs_neg, abs_one, mul_one] at hlip
  rw [hα.apply_zero] at hlt
  linarith [le_abs_self (1 - α 1)]

/-- An admissible velocity law is bounded above by `1` on `[0, ∞)`. -/
theorem IsVelocityLaw.le_one {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) {W : ℝ} (hW : 0 ≤ W) :
    α W ≤ 1 :=
  hα.apply_zero ▸ hα.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hW) hW

/-- An admissible velocity law is strictly less than `1` at every positive load. -/
theorem IsVelocityLaw.lt_one {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) {W : ℝ} (hW : 0 < W) :
    α W < 1 :=
  hα.apply_zero ▸ hα.strictAntiOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hW.le) hW

/-- An admissible velocity law maps `[0, ∞)` into `(0, 1]`. -/
theorem IsVelocityLaw.mem_Ioc {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) {W : ℝ} (hW : 0 ≤ W) :
    α W ∈ Ioc 0 1 := ⟨hα.pos hW, hα.le_one hW⟩

/-- Bundled `LipschitzOnWith` witness for an admissible velocity law on `[0, ∞)`. -/
theorem IsVelocityLaw.lipschitzOnWith {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) :
    LipschitzOnWith ⟨L, hα.pos_lip.le⟩ α (Ici 0) :=
  LipschitzOnWith.of_dist_le_mul fun W₁ hW₁ W₂ hW₂ ↦ by
    change |α W₁ - α W₂| ≤ L * |W₁ - W₂|
    exact hα.abs_sub_le hW₁ hW₂

/-- An admissible velocity law is continuous on `[0, ∞)`. -/
theorem IsVelocityLaw.continuousOn {α : ℝ → ℝ} {L : ℝ} (hα : IsVelocityLaw α L) :
    ContinuousOn α (Ici 0) := hα.lipschitzOnWith.continuousOn

/-- Canonical reciprocal velocity profile `W ↦ (1 + max 0 W)⁻¹`. -/
def canonicalVelocity (W : ℝ) : ℝ := (1 + max 0 W)⁻¹

theorem canonicalVelocity_def (W : ℝ) : canonicalVelocity W = (1 + max 0 W)⁻¹ := rfl

@[simp, grind =]
theorem canonicalVelocity_of_nonneg {W : ℝ} (hW : 0 ≤ W) : canonicalVelocity W = (1 + W)⁻¹ := by
  rw [canonicalVelocity_def, max_eq_right hW]

@[simp, grind =]
theorem canonicalVelocity_of_nonpos {W : ℝ} (hW : W ≤ 0) : canonicalVelocity W = 1 := by
  rw [canonicalVelocity_def, max_eq_left hW, add_zero, inv_one]

/-- The canonical profile `W ↦ (1 + max 0 W)⁻¹` is an admissible velocity law with `L = 1`. -/
theorem isVelocityLaw_canonicalVelocity : IsVelocityLaw canonicalVelocity 1 := by
  refine ⟨canonicalVelocity_of_nonpos le_rfl, ?_, fun W hW ↦ ?_, fun W₁ hW₁ W₂ hW₂ ↦ ?_⟩
  · intro W₁ hW₁ W₂ hW₂ hlt
    rw [canonicalVelocity_of_nonneg hW₁, canonicalVelocity_of_nonneg hW₂]
    exact inv_strictAnti₀ (by linarith [mem_Ici.mp hW₁]) (by linarith)
  · rw [canonicalVelocity_of_nonneg hW]; positivity
  · rw [canonicalVelocity_of_nonneg hW₁, canonicalVelocity_of_nonneg hW₂, one_mul]
    have h₁ : 0 < 1 + W₁ := by linarith
    have h₂ : 0 < 1 + W₂ := by linarith
    have hdiff : (1 + W₁)⁻¹ - (1 + W₂)⁻¹ = (W₂ - W₁) / ((1 + W₁) * (1 + W₂)) := by field_simp; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos h₁ h₂), abs_sub_comm]
    exact div_le_self (abs_nonneg _) (by nlinarith)

end VelocityLaw

/-! ### 2. Canonical Borel measure carriers, mass functionals, and decomposition helpers -/

section MeasureCarriers

/-- Total mass `ρ₀([0, 1))` of a finite Borel state measure on `[0, 1)`. -/
def stateMass (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) : ℝ :=
  (ρ₀ : Measure (Ico (0 : ℝ) 1)).real Set.univ

theorem stateMass_def (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) :
    stateMass ρ₀ = (ρ₀ : Measure (Ico (0 : ℝ) 1)).real Set.univ := rfl

/-- Total mass of a state measure is nonnegative. -/
theorem stateMass_nonneg (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) : 0 ≤ stateMass ρ₀ :=
  measureReal_nonneg

@[simp, grind =]
theorem stateMass_zero : stateMass 0 = 0 := by simp [stateMass_def]

@[simp, grind =]
theorem stateMass_add (ρ₀ ρ₁ : FiniteMeasure (Ico (0 : ℝ) 1)) :
    stateMass (ρ₀ + ρ₁) = stateMass ρ₀ + stateMass ρ₁ := by
  rw [stateMass_def, stateMass_def, stateMass_def, FiniteMeasure.toMeasure_add,
    measureReal_add_apply]

/-- Total influx mass `μ((0, T])` of a finite Borel boundary measure on `(0, T]`. -/
def influxMass {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) : ℝ :=
  (μ : Measure (Ioc (0 : ℝ) T)).real Set.univ

theorem influxMass_def {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    influxMass μ = (μ : Measure (Ioc (0 : ℝ) T)).real Set.univ := rfl

/-- Total mass of an influx measure is nonnegative. -/
theorem influxMass_nonneg {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) : 0 ≤ influxMass μ :=
  measureReal_nonneg

@[simp, grind =]
theorem influxMass_zero {T : ℝ} : influxMass (0 : FiniteMeasure (Ioc (0 : ℝ) T)) = 0 := by
  simp [influxMass_def]

@[simp, grind =]
theorem influxMass_add {T : ℝ} (μ₀ μ₁ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    influxMass (μ₀ + μ₁) = influxMass μ₀ + influxMass μ₁ := by
  rw [influxMass_def, influxMass_def, influxMass_def, FiniteMeasure.toMeasure_add,
    measureReal_add_apply]

/-- Uniform strictly positive velocity lower bound `α(1 + ρ₀([0, 1)) + μ((0, T]))`. -/
def vmin {T : ℝ} (α : ℝ → ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) : ℝ :=
  α (1 + stateMass ρ₀ + influxMass μ)

theorem vmin_def {T : ℝ} (α : ℝ → ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    vmin α ρ₀ μ = α (1 + stateMass ρ₀ + influxMass μ) := rfl

/-- Under an admissible velocity law, `vmin α ρ₀ μ` is strictly positive. -/
theorem IsVelocityLaw.vmin_pos {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    0 < vmin α ρ₀ μ :=
  hα.pos (by linarith [stateMass_nonneg ρ₀, influxMass_nonneg μ])

/-- Under an admissible velocity law, `vmin α ρ₀ μ` is strictly less than `1`. -/
theorem IsVelocityLaw.vmin_lt_one {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    vmin α ρ₀ μ < 1 :=
  hα.lt_one (by linarith [stateMass_nonneg ρ₀, influxMass_nonneg μ])

/-- Under an admissible velocity law, `vmin α ρ₀ μ ≤ α W` whenever
`0 ≤ W ≤ 1 + stateMass ρ₀ + influxMass μ`. -/
theorem IsVelocityLaw.vmin_le_apply {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {W : ℝ}
    (hW₀ : 0 ≤ W) (hW₁ : W ≤ 1 + stateMass ρ₀ + influxMass μ) :
    vmin α ρ₀ μ ≤ α W :=
  hα.antitoneOn (mem_Ici.mpr hW₀)
    (mem_Ici.mpr (by linarith [stateMass_nonneg ρ₀, influxMass_nonneg μ])) hW₁

/-- Initial mass `ρ₀([0, b) ∩ [0, 1))` remaining to the left of `b`. -/
def remainingMass (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (b : ℝ) : ℝ :=
  (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x : Ico (0 : ℝ) 1 | (x : ℝ) < b}

theorem remainingMass_def (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (b : ℝ) :
    remainingMass ρ₀ b =
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x : Ico (0 : ℝ) 1 | (x : ℝ) < b} := rfl

/-- Remaining initial mass is nonnegative. -/
theorem remainingMass_nonneg (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (b : ℝ) :
    0 ≤ remainingMass ρ₀ b := measureReal_nonneg

/-- Remaining initial mass never exceeds `stateMass ρ₀`. -/
theorem remainingMass_le_stateMass (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (b : ℝ) :
    remainingMass ρ₀ b ≤ stateMass ρ₀ := measureReal_mono (subset_univ _)

/-- Remaining initial mass is monotone in the cutoff `b`. -/
theorem remainingMass_mono (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) : Monotone (remainingMass ρ₀) :=
  fun _ _ h ↦ measureReal_mono fun _ hx ↦ lt_of_lt_of_le hx h

/-- For `b ≤ 0`, `remainingMass ρ₀ b = 0`. -/
@[simp, grind =]
theorem remainingMass_of_nonpos (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) {b : ℝ} (hb : b ≤ 0) :
    remainingMass ρ₀ b = 0 := by
  rw [remainingMass_def, show {x : Ico (0 : ℝ) 1 | (x : ℝ) < b} = ∅ by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [x.2.1],
    measureReal_empty]

/-- For `1 ≤ b`, `remainingMass ρ₀ b = stateMass ρ₀`. -/
@[simp, grind =]
theorem remainingMass_of_one_le (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) {b : ℝ} (hb : 1 ≤ b) :
    remainingMass ρ₀ b = stateMass ρ₀ := by
  rw [remainingMass_def, stateMass_def, show {x : Ico (0 : ℝ) 1 | (x : ℝ) < b} = Set.univ by
    ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [x.2.2]]

/-- `remainingMass ρ₀` is Borel measurable on `ℝ`. -/
theorem measurable_remainingMass (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) :
    Measurable (remainingMass ρ₀) := (remainingMass_mono ρ₀).measurable

/-- Cumulative boundary influx `μ((0, s] ∩ (0, T])` up to time `s`. -/
def cumulativeInflux {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (s : ℝ) : ℝ :=
  (μ : Measure (Ioc (0 : ℝ) T)).real {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s}

theorem cumulativeInflux_def {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (s : ℝ) :
    cumulativeInflux μ s =
      (μ : Measure (Ioc (0 : ℝ) T)).real {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s} := rfl

/-- Cumulative influx is nonnegative. -/
theorem cumulativeInflux_nonneg {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (s : ℝ) :
    0 ≤ cumulativeInflux μ s := measureReal_nonneg

/-- Cumulative influx never exceeds `influxMass μ`. -/
theorem cumulativeInflux_le_influxMass {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (s : ℝ) :
    cumulativeInflux μ s ≤ influxMass μ := measureReal_mono (subset_univ _)

/-- Cumulative influx is monotone in the cutoff `s`. -/
theorem cumulativeInflux_mono {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    Monotone (cumulativeInflux μ) :=
  fun _ _ h ↦ measureReal_mono fun _ hr ↦ le_trans hr h

/-- For `s ≤ 0`, `cumulativeInflux μ s = 0`. -/
@[simp, grind =]
theorem cumulativeInflux_of_nonpos {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {s : ℝ}
    (hs : s ≤ 0) : cumulativeInflux μ s = 0 := by
  rw [cumulativeInflux_def, show {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s} = ∅ by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [r.2.1],
    measureReal_empty]

/-- For `T ≤ s`, `cumulativeInflux μ s = influxMass μ`. -/
@[simp, grind =]
theorem cumulativeInflux_of_ge {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {s : ℝ}
    (hs : T ≤ s) : cumulativeInflux μ s = influxMass μ := by
  rw [cumulativeInflux_def, influxMass_def, show {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s} = Set.univ by
    ext r; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [r.2.2]]

/-- `cumulativeInflux μ` is Borel measurable on `ℝ`. -/
theorem measurable_cumulativeInflux {T : ℝ} (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    Measurable (cumulativeInflux μ) := (cumulativeInflux_mono μ).measurable

/-- Blanket regularity condition stating that a finite measure `ν` on `X` has zero singular
continuous part with respect to `volume`, i.e., its diffuse part `(ν : Measure X).diffusePart`
is absolutely continuous with respect to `volume`. -/
def HasZeroSingularContinuousPart {X : Type*} [MeasureSpace X] (ν : FiniteMeasure X) : Prop :=
  (ν : Measure X).diffusePart ≪ volume

@[simp, grind =]
theorem hasZeroSingularContinuousPart_iff {X : Type*} [MeasureSpace X] (ν : FiniteMeasure X) :
    HasZeroSingularContinuousPart ν ↔ (ν : Measure X).diffusePart ≪ volume := Iff.rfl

theorem hasZeroSingularContinuousPart_def {X : Type*} [MeasureSpace X] (ν : FiniteMeasure X) :
    HasZeroSingularContinuousPart ν = ((ν : Measure X).diffusePart ≪ volume) := rfl

/-- The zero finite measure has zero singular continuous part. -/
theorem hasZeroSingularContinuousPart_zero {X : Type*} [MeasureSpace X] :
    HasZeroSingularContinuousPart (0 : FiniteMeasure X) := by
  rw [hasZeroSingularContinuousPart_iff]
  simp [Measure.diffusePart_def]

/-- Null-set characterization of `HasZeroSingularContinuousPart`: a finite measure `ν` on a
measurable singleton `MeasureSpace` has zero singular continuous part if and only if `ν` vanishes
on every measurable `volume`-null set disjoint from its positive-mass singletons. -/
theorem hasZeroSingularContinuousPart_iff_forall_null_disjoint {X : Type*}
    [MeasureSpace X] [MeasurableSingletonClass X] (ν : FiniteMeasure X) :
    HasZeroSingularContinuousPart ν ↔
      ∀ E : Set X, MeasurableSet E → volume E = 0 →
        Disjoint E (Measure.positiveSingletons (ν : Measure X)) → (ν : Measure X) E = 0 := by
  rw [hasZeroSingularContinuousPart_iff]
  set m : Measure X := (ν : Measure X)
  refine ⟨fun hac E hE hvol hdisj ↦ ?_, fun h ↦ Measure.AbsolutelyContinuous.mk fun B hB hvol ↦ ?_⟩
  · rw [← inter_eq_left.mpr hdisj.subset_compl_right, ← Measure.diffusePart_apply m E hE]
    exact hac hvol
  · rw [Measure.diffusePart_apply m B hB]
    exact h _ (hB.inter (Measure.measurableSet_positiveSingletons m).compl)
      (measure_mono_null inter_subset_left hvol) (Set.disjoint_left.mpr fun _ hx hp ↦ hx.2 hp)

/-- For any finite measure `m` on a measurable singleton space and any `ε > 0`, finitely many
atoms capture all but `< ε` of the total atomic mass. -/
theorem exists_finset_atomicPart_compl_lt {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : Measure X) [IsFiniteMeasure m] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset X,
      (↑A : Set X) ⊆ Measure.positiveSingletons m ∧ m.atomicPart.real (↑A : Set X)ᶜ < ε := by
  classical
  rcases (Measure.positiveSingletons m).eq_empty_or_nonempty with hP0 | hPne
  · refine ⟨∅, by simp, ?_⟩
    have hc := Measure.atomicPart_apply_compl m
    rw [hP0, compl_empty] at hc
    rw [Finset.coe_empty, compl_empty, (measureReal_eq_zero_iff).mpr hc]
    exact hε
  · obtain ⟨f, hf⟩ := (Measure.countable_positiveSingletons m).exists_eq_range hPne
    let A : ℕ → Finset X := fun n ↦ (Finset.range n).image f
    have hA_sub (n : ℕ) : (↑(A n) : Set X) ⊆ Measure.positiveSingletons m := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [hf]; exact mem_range_self k
    have hanti : Antitone fun n ↦ (↑(A n) : Set X)ᶜ := fun i j hij ↦
      compl_subset_compl.mpr <| Finset.coe_subset.mpr <|
        Finset.image_subset_image (Finset.range_mono hij)
    have hiInter : (⋂ n : ℕ, (↑(A n) : Set X)ᶜ) = (Measure.positiveSingletons m)ᶜ := by
      rw [← compl_iUnion]
      congr 1
      ext x
      rw [hf]
      simp only [A, Finset.coe_image, Finset.coe_range, mem_iUnion, mem_image, mem_Iio, mem_range]
      exact ⟨fun ⟨_, k, _, hfk⟩ ↦ ⟨k, hfk⟩, fun ⟨k, hfk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hfk⟩⟩
    have htend : Tendsto (fun n ↦ m.atomicPart (↑(A n) : Set X)ᶜ) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop
        (fun n ↦ (Finset.measurableSet (A n)).compl.nullMeasurableSet) hanti
        ⟨0, measure_ne_top m.atomicPart _⟩
      rwa [hiInter, Measure.atomicPart_apply_compl m] at ht
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    refine ⟨A n, hA_sub n, ?_⟩
    rw [← ofReal_measureReal (μ := m.atomicPart)] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hn

/-- Every finite diffuse Borel measure on `ℝ` assigns uniformly small mass to short closed
subintervals of `[0, b]`. -/
theorem exists_pos_measureReal_Icc_lt (m : Measure ℝ) [IsFiniteMeasure m] [NullSingletonClass m]
    {b ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ b → v - u < δ → m.real (Icc u v) < ε := by
  have hcont : ContinuousOn (fun x : ℝ ↦ m.real (Iic x)) (Icc 0 b) := by
    have hc := (integrableOn_const (C := (1 : ℝ))
      (hs := (measure_lt_top m (Iic b)).ne)).continuousOn_Iic_primitive_Iic
    exact (hc.mono Icc_subset_Iic_self).congr fun x _ ↦ by simp
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ, hδ, fun u v hu huv hvb hlen ↦ ?_⟩
  have hdist : dist u v < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; exact hlen
  have hlt := hmod u ⟨hu, huv.trans hvb⟩ v ⟨hu.trans huv, hvb⟩ hdist
  have hsplit : Icc u v = {u} ∪ Ioc u v := by ext x; simp [le_iff_eq_or_lt]; grind
  have hsdiff : Ioc u v = Iic v \ Iic u := by ext x; simp [Ioc, Iic, and_comm]
  have hIcc_eq : m.real (Icc u v) = m.real (Iic v) - m.real (Iic u) := by
    rw [hsplit, measureReal_union (by simp) measurableSet_Ioc,
      (measureReal_eq_zero_iff).mpr (measure_singleton u), zero_add, hsdiff,
      measureReal_sdiff (Iic_subset_Iic.mpr huv) measurableSet_Iic]
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr huv)))] at hlt
  linarith

private lemma nullSingletonClass_map_subtype {s : Set ℝ} (m : Measure s) [NullSingletonClass m] :
    NullSingletonClass (m.map (Subtype.val : s → ℝ)) where
  measure_singleton y := by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton y)]
    by_cases hy : y ∈ s
    · have hpre : Subtype.val ⁻¹' ({y} : Set ℝ) = {(⟨y, hy⟩ : s)} := by
        ext z; exact ⟨fun hz ↦ Subtype.ext hz, fun hz ↦ congrArg Subtype.val hz⟩
      rw [hpre, measure_singleton]
    · have hpre : Subtype.val ⁻¹' ({y} : Set ℝ) = (∅ : Set s) := by
        ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hz; exact hy (hz ▸ z.2)
      rw [hpre, measure_empty]

private lemma map_subtype_real_Icc_lt_of_bound {s : Set ℝ} {b ε δ : ℝ} (hs : s ⊆ Icc 0 b)
    (m : Measure s) [IsFiniteMeasure m] (hε : 0 < ε)
    (hmod : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ b → v - u < δ →
      (m.map (Subtype.val : s → ℝ)).real (Icc u v) < ε)
    {u v : ℝ} (hlen : v - u < δ) :
    m.real {x : s | (x : ℝ) ∈ Icc u v} < ε := by
  let u' := max 0 u
  let v' := min b v
  by_cases hle : u' ≤ v'
  · have hset : {x : s | (x : ℝ) ∈ Icc u v} = Subtype.val ⁻¹' Icc u' v' := by
      ext x; have hx := hs x.2; simp [u', v', hx.1, hx.2]
    have hm : IsFiniteMeasure (m.map (Subtype.val : s → ℝ)) := Measure.isFiniteMeasure_map m _
    rw [hset, ← map_measureReal_apply measurable_subtype_coe measurableSet_Icc]
    exact hmod u' v' (le_max_left 0 u) hle (min_le_left b v)
      (by linarith [le_max_right 0 u, min_le_right b v])
  · rw [show {x : s | (x : ℝ) ∈ Icc u v} = ∅ by
      ext x; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hux hxv; have hx := hs x.2
      exact hle ((max_le hx.1 hux).trans (le_min hx.2 hxv)), measureReal_empty]
    exact hε

/-- Simultaneous uniform interval-length step bound `t₀₀ ∈ (0, 1)` with `t₀₀ ≤ T` for the diffuse
parts of `ρ₀` on `[0, 1)` (intervals of length `< t₀₀`) and `μ` on `(0, T]` (intervals of length
`< t₀₀ / vMin`). -/
theorem exists_stepBound_diffusePart {T vMin ε : ℝ} (hT : 0 < T) (hv : 0 < vMin) (hε : 0 < ε)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∃ t₀₀ ∈ Ioo (0 : ℝ) 1, t₀₀ ≤ T ∧
      (∀ u v : ℝ, u ≤ v → v - u < t₀₀ →
        (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | (x : ℝ) ∈ Icc u v} < ε) ∧
      (∀ u v : ℝ, u ≤ v → v - u < t₀₀ / vMin →
        (μ : Measure (Ioc (0 : ℝ) T)).diffusePart.real {r | (r : ℝ) ∈ Icc u v} < ε) := by
  let m₁ : Measure ℝ := ((ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart).map Subtype.val
  let m₂ : Measure ℝ := ((μ : Measure (Ioc (0 : ℝ) T)).diffusePart).map Subtype.val
  have hm₁_fin : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
  have hm₂_fin : IsFiniteMeasure m₂ := Measure.isFiniteMeasure_map _ _
  have hm₁_null : NullSingletonClass m₁ := nullSingletonClass_map_subtype _
  have hm₂_null : NullSingletonClass m₂ := nullSingletonClass_map_subtype _
  obtain ⟨δ₁, hδ₁, hmod₁⟩ := exists_pos_measureReal_Icc_lt (b := 1) m₁ hε
  obtain ⟨δ₂, hδ₂, hmod₂⟩ := exists_pos_measureReal_Icc_lt (b := T) m₂ hε
  let t₀₀ := min (min (1 / 2) T) (min δ₁ (δ₂ * vMin))
  have ht₀₀_pos : 0 < t₀₀ := lt_min (lt_min (by norm_num) hT) (lt_min hδ₁ (mul_pos hδ₂ hv))
  have ht₀₀_lt : t₀₀ < 1 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have ht₀₀_le_T : t₀₀ ≤ T := (min_le_left _ _).trans (min_le_right _ _)
  have ht_le₁ : t₀₀ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le₂ : t₀₀ / vMin ≤ δ₂ :=
    (div_le_iff₀ hv).mpr ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t₀₀, ⟨ht₀₀_pos, ht₀₀_lt⟩, ht₀₀_le_T, fun u v huv hlen ↦ ?_, fun u v huv hlen ↦ ?_⟩
  · exact map_subtype_real_Icc_lt_of_bound Ico_subset_Icc_self _ hε hmod₁
      (lt_of_lt_of_le (by linarith [huv]) ht_le₁)
  · exact map_subtype_real_Icc_lt_of_bound Ioc_subset_Icc_self _ hε hmod₂
      (lt_of_lt_of_le (by linarith [huv]) ht_le₂)

end MeasureCarriers

/-! ### 3. Bi-Lipschitz curve space `omegaCurveSet` and characteristic integral operator -/

section OmegaSpace

/-- Space `Ω` of continuous curves `η : [0, t₀₀] → [0, 1]` vanishing at `0` whose difference
quotients lie in `[vMin, 1]`. -/
def omegaCurveSet (vMin t₀₀ : ℝ) : Set C(Icc (0 : ℝ) t₀₀, ℝ) :=
  {η | (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧
    (∀ h0 : (0 : ℝ) ≤ t₀₀, η ⟨0, left_mem_Icc.mpr h0⟩ = 0) ∧
    ∀ s t : Icc (0 : ℝ) t₀₀, (s : ℝ) < t →
      vMin ≤ (η s - η t) / ((s : ℝ) - t) ∧ (η s - η t) / ((s : ℝ) - t) ≤ 1}

theorem omegaCurveSet_def (vMin t₀₀ : ℝ) :
    omegaCurveSet vMin t₀₀ =
      {η | (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧
        (∀ h0 : (0 : ℝ) ≤ t₀₀, η ⟨0, left_mem_Icc.mpr h0⟩ = 0) ∧
        ∀ s t : Icc (0 : ℝ) t₀₀, (s : ℝ) < t →
          vMin ≤ (η s - η t) / ((s : ℝ) - t) ∧ (η s - η t) / ((s : ℝ) - t) ≤ 1} := rfl

@[simp, grind =]
theorem mem_omegaCurveSet_iff {vMin t₀₀ : ℝ} {η : C(Icc (0 : ℝ) t₀₀, ℝ)} :
    η ∈ omegaCurveSet vMin t₀₀ ↔
      (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧
        (∀ h0 : (0 : ℝ) ≤ t₀₀, η ⟨0, left_mem_Icc.mpr h0⟩ = 0) ∧
        ∀ s t : Icc (0 : ℝ) t₀₀, (s : ℝ) < t →
          vMin ≤ (η s - η t) / ((s : ℝ) - t) ∧ (η s - η t) / ((s : ℝ) - t) ≤ 1 := Iff.rfl

private lemma div_sub_eq_rev_div {a b c d : ℝ} : (a - b) / (c - d) = (b - a) / (d - c) := by
  rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]

private lemma sub_bounds_of_mem_omegaCurveSet {vMin t₀₀ : ℝ} {η : C(Icc (0 : ℝ) t₀₀, ℝ)}
    (hη : η ∈ omegaCurveSet vMin t₀₀) {s t : Icc (0 : ℝ) t₀₀} (hst : (s : ℝ) ≤ t) :
    vMin * ((t : ℝ) - s) ≤ η t - η s ∧ η t - η s ≤ (t : ℝ) - s := by
  rcases hst.eq_or_lt with heq | hlt
  · simp [Subtype.ext heq]
  · obtain ⟨hq₁, hq₂⟩ := hη.2.2 s t hlt
    rw [div_sub_eq_rev_div] at hq₁ hq₂
    have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hlt
    exact ⟨(le_div_iff₀ hpos).mp hq₁, by simpa only [one_mul] using (div_le_iff₀ hpos).mp hq₂⟩

/-- Equivalent division-free increment characterization of `omegaCurveSet` when `0 ≤ vMin` and
`0 ≤ t₀₀ ≤ 1`. -/
theorem mem_omegaCurveSet_iff_sub_bounds {vMin t₀₀ : ℝ} (hv : 0 ≤ vMin) (ht₀ : 0 ≤ t₀₀)
    (ht₁ : t₀₀ ≤ 1) {η : C(Icc (0 : ℝ) t₀₀, ℝ)} :
    η ∈ omegaCurveSet vMin t₀₀ ↔
      η ⟨0, left_mem_Icc.mpr ht₀⟩ = 0 ∧
        ∀ s t : Icc (0 : ℝ) t₀₀, (s : ℝ) ≤ t →
          vMin * ((t : ℝ) - s) ≤ η t - η s ∧ η t - η s ≤ (t : ℝ) - s := by
  refine ⟨fun hη ↦ ⟨hη.2.1 ht₀, fun s t hst ↦ sub_bounds_of_mem_omegaCurveSet hη hst⟩, ?_⟩
  rintro ⟨h0, hsub⟩
  refine ⟨fun t ↦ ?_, fun _ ↦ h0, fun s t hlt ↦ ?_⟩
  · obtain ⟨hb₁, hb₂⟩ := hsub ⟨0, left_mem_Icc.mpr ht₀⟩ t t.2.1
    exact ⟨by nlinarith [t.2.1], by linarith [t.2.2]⟩
  · obtain ⟨hb₁, hb₂⟩ := hsub s t hlt.le
    have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hlt
    rw [div_sub_eq_rev_div]
    exact ⟨(le_div_iff₀ hpos).mpr hb₁, (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Every curve in `omegaCurveSet vMin t₀₀` (with `0 ≤ vMin`) is `1`-Lipschitz. -/
theorem lipschitzWith_of_mem_omegaCurveSet {vMin t₀₀ : ℝ} (hv : 0 ≤ vMin)
    {η : C(Icc (0 : ℝ) t₀₀, ℝ)} (hη : η ∈ omegaCurveSet vMin t₀₀) :
    LipschitzWith 1 η := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul]
  wlog hle : (s : ℝ) ≤ t generalizing s t
  · simpa [dist_comm] using this t s (le_of_not_ge hle)
  obtain ⟨hb₁, hb₂⟩ := sub_bounds_of_mem_omegaCurveSet hη hle
  have hpos : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hle
  have hnn : 0 ≤ η t - η s := (mul_nonneg hv hpos).trans hb₁
  change |η s - η t| ≤ |(s : ℝ) - t|
  rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm (s : ℝ), abs_of_nonneg hpos]
  exact hb₂

/-- Lower bi-Lipschitz distance bound `vMin * dist s t ≤ dist (η s) (η t)` on `omegaCurveSet`. -/
theorem mul_dist_le_dist_of_mem_omegaCurveSet {vMin t₀₀ : ℝ} (hv : 0 ≤ vMin)
    {η : C(Icc (0 : ℝ) t₀₀, ℝ)} (hη : η ∈ omegaCurveSet vMin t₀₀) (s t : Icc (0 : ℝ) t₀₀) :
    vMin * dist s t ≤ dist (η s) (η t) := by
  wlog hle : (s : ℝ) ≤ t generalizing s t
  · simpa [dist_comm] using this t s (le_of_not_ge hle)
  obtain ⟨hb₁, _⟩ := sub_bounds_of_mem_omegaCurveSet hη hle
  have hpos : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hle
  have hnn : 0 ≤ η t - η s := (mul_nonneg hv hpos).trans hb₁
  change vMin * |(s : ℝ) - t| ≤ |η s - η t|
  rw [abs_sub_comm, abs_of_nonneg hpos, abs_sub_comm (η s), abs_of_nonneg hnn]
  exact hb₁

/-- Every curve in `omegaCurveSet vMin t₀₀` is monotone when `0 ≤ vMin`. -/
theorem monotone_of_mem_omegaCurveSet {vMin t₀₀ : ℝ} (hv : 0 ≤ vMin)
    {η : C(Icc (0 : ℝ) t₀₀, ℝ)} (hη : η ∈ omegaCurveSet vMin t₀₀) : Monotone η :=
  fun s t hst ↦ by
    have hb₁ := (sub_bounds_of_mem_omegaCurveSet hη (Subtype.coe_le_coe.mpr hst)).1
    nlinarith [Subtype.coe_le_coe.mpr hst]

/-- Every curve in `omegaCurveSet vMin t₀₀` is strictly increasing when `0 < vMin`. -/
theorem strictMono_of_mem_omegaCurveSet {vMin t₀₀ : ℝ} (hv : 0 < vMin)
    {η : C(Icc (0 : ℝ) t₀₀, ℝ)} (hη : η ∈ omegaCurveSet vMin t₀₀) : StrictMono η :=
  fun s t hlt ↦ by
    have hlt' : (s : ℝ) < t := hlt
    have hb₁ := (sub_bounds_of_mem_omegaCurveSet hη hlt'.le).1
    nlinarith

/-- Pointwise supremum `η₁ ⊔ η₂` preserves `omegaCurveSet vMin t₀₀`. -/
theorem sup_mem_omegaCurveSet {vMin t₀₀ : ℝ} {η₁ η₂ : C(Icc (0 : ℝ) t₀₀, ℝ)}
    (hη₁ : η₁ ∈ omegaCurveSet vMin t₀₀) (hη₂ : η₂ ∈ omegaCurveSet vMin t₀₀) :
    η₁ ⊔ η₂ ∈ omegaCurveSet vMin t₀₀ := by
  refine ⟨fun t ↦ ⟨le_max_of_le_left (hη₁.1 t).1, max_le (hη₁.1 t).2 (hη₂.1 t).2⟩,
    fun h0 ↦ by rw [ContinuousMap.sup_apply, hη₁.2.1 h0, hη₂.2.1 h0, max_self], fun s t hlt ↦ ?_⟩
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hlt
  obtain ⟨hb₁a, hb₁b⟩ := sub_bounds_of_mem_omegaCurveSet hη₁ hlt.le
  obtain ⟨hb₂a, hb₂b⟩ := sub_bounds_of_mem_omegaCurveSet hη₂ hlt.le
  rw [div_sub_eq_rev_div]
  simp only [ContinuousMap.sup_apply]
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · rcases le_total (η₁ s) (η₂ s) with h | h
    · rw [max_eq_right h]; linarith [le_max_right (η₁ t) (η₂ t)]
    · rw [max_eq_left h]; linarith [le_max_left (η₁ t) (η₂ t)]
  · rw [one_mul]
    exact sub_le_iff_le_add.mpr <| max_le
      (by linarith [le_max_left (η₁ s) (η₂ s)]) (by linarith [le_max_right (η₁ s) (η₂ s)])

/-- Pointwise infimum `η₁ ⊓ η₂` preserves `omegaCurveSet vMin t₀₀`. -/
theorem inf_mem_omegaCurveSet {vMin t₀₀ : ℝ} {η₁ η₂ : C(Icc (0 : ℝ) t₀₀, ℝ)}
    (hη₁ : η₁ ∈ omegaCurveSet vMin t₀₀) (hη₂ : η₂ ∈ omegaCurveSet vMin t₀₀) :
    η₁ ⊓ η₂ ∈ omegaCurveSet vMin t₀₀ := by
  refine ⟨fun t ↦ ⟨le_min (hη₁.1 t).1 (hη₂.1 t).1, min_le_of_left_le (hη₁.1 t).2⟩,
    fun h0 ↦ by rw [ContinuousMap.inf_apply, hη₁.2.1 h0, hη₂.2.1 h0, min_self], fun s t hlt ↦ ?_⟩
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hlt
  obtain ⟨hb₁a, hb₁b⟩ := sub_bounds_of_mem_omegaCurveSet hη₁ hlt.le
  obtain ⟨hb₂a, hb₂b⟩ := sub_bounds_of_mem_omegaCurveSet hη₂ hlt.le
  rw [div_sub_eq_rev_div]
  simp only [ContinuousMap.inf_apply]
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · exact le_sub_iff_add_le.mpr <| le_min
      (by linarith [min_le_left (η₁ s) (η₂ s)]) (by linarith [min_le_right (η₁ s) (η₂ s)])
  · rw [one_mul]
    rcases le_total (η₁ s) (η₂ s) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (η₁ t) (η₂ t)]
    · rw [min_eq_right h]; linarith [min_le_right (η₁ t) (η₂ t)]

/-- `omegaCurveSet vMin t₀₀` is closed in `C(Icc 0 t₀₀, ℝ)` with the supremum norm. -/
theorem isClosed_omegaCurveSet (vMin t₀₀ : ℝ) : IsClosed (omegaCurveSet vMin t₀₀) := by
  let E := C(Icc (0 : ℝ) t₀₀, ℝ)
  have hev (t : Icc (0 : ℝ) t₀₀) : Continuous fun η : E ↦ η t := continuous_eval_const t
  have hc₁ : IsClosed {η : E | ∀ t, η t ∈ Icc (0 : ℝ) 1} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (hev t)
  have hc₂ : IsClosed {η : E | ∀ h0 : (0 : ℝ) ≤ t₀₀, η ⟨0, left_mem_Icc.mpr h0⟩ = 0} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun _ ↦ isClosed_eq (hev _) continuous_const
  have hc₃ : IsClosed {η : E | ∀ s t : Icc (0 : ℝ) t₀₀, (s : ℝ) < t →
      vMin ≤ (η s - η t) / ((s : ℝ) - t) ∧ (η s - η t) / ((s : ℝ) - t) ≤ 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
    have hq : Continuous fun η : E ↦ (η s - η t) / ((s : ℝ) - t) :=
      ((hev s).sub (hev t)).div_const _
    exact (isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const)
  change IsClosed ({η : E | ∀ t, η t ∈ Icc (0 : ℝ) 1} ∩
    ({η : E | ∀ h0 : (0 : ℝ) ≤ t₀₀, η ⟨0, left_mem_Icc.mpr h0⟩ = 0} ∩
      {η : E | ∀ s t : Icc (0 : ℝ) t₀₀, (s : ℝ) < t →
        vMin ≤ (η s - η t) / ((s : ℝ) - t) ∧ (η s - η t) / ((s : ℝ) - t) ≤ 1}))
  exact hc₁.inter (hc₂.inter hc₃)

/-- `omegaCurveSet vMin t₀₀` is a complete metric space under the uniform metric inherited from
`C(Icc 0 t₀₀, ℝ)`. -/
theorem completeSpace_omegaCurveSet (vMin t₀₀ : ℝ) : CompleteSpace (omegaCurveSet vMin t₀₀) :=
  (isClosed_omegaCurveSet vMin t₀₀).completeSpace_coe

/-- Typeclass instance equipping `omegaCurveSet vMin t₀₀` with its `CompleteSpace` structure. -/
instance instCompleteSpaceOmegaCurveSet (vMin t₀₀ : ℝ) : CompleteSpace (omegaCurveSet vMin t₀₀) :=
  completeSpace_omegaCurveSet vMin t₀₀

/-- When `vMin ≤ 1` and `t₀₀ ≤ 1`, `omegaCurveSet vMin t₀₀` is nonempty (witnessed by `t ↦ t`). -/
theorem omegaCurveSet_nonempty {vMin t₀₀ : ℝ} (hv₁ : vMin ≤ 1) (ht₁ : t₀₀ ≤ 1) :
    (omegaCurveSet vMin t₀₀).Nonempty := by
  refine ⟨⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩, fun t ↦ ⟨t.2.1, t.2.2.trans ht₁⟩,
    fun _ ↦ rfl, fun s t hlt ↦ ?_⟩
  have hne : (s : ℝ) - t ≠ 0 := sub_ne_zero.mpr hlt.ne
  change vMin ≤ ((s : ℝ) - t) / ((s : ℝ) - t) ∧ ((s : ℝ) - t) / ((s : ℝ) - t) ≤ 1
  rw [div_self hne]
  exact ⟨hv₁, le_rfl⟩

private lemma intervalIntegrable_charIntegrand {T : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0))
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {t₀₀ : ℝ}
    (h0 : 0 ≤ t₀₀) (η : C(Icc (0 : ℝ) t₀₀, ℝ)) (a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s))
      volume a b := by
  set M := stateMass ρ₀ + influxMass μ
  let w : ℝ → ℝ := fun s ↦ remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s
  have hw_mem (s : ℝ) : w s ∈ Icc 0 M :=
    ⟨add_nonneg (remainingMass_nonneg _ _) (cumulativeInflux_nonneg _ _),
      add_le_add (remainingMass_le_stateMass _ _) (cumulativeInflux_le_influxMass _ _)⟩
  have hw_meas : Measurable w :=
    ((measurable_remainingMass ρ₀).comp
      (measurable_const.sub (η.IccExtend h0).continuous.measurable)).add
      (measurable_cumulativeInflux μ)
  have hα_meas : Measurable ((Ici (0 : ℝ)).domRestrict α) :=
    (continuousOn_iff_continuous_domRestrict.mp hα).measurable
  have hcomp_meas : Measurable fun s ↦ α (w s) :=
    hα_meas.comp (hw_meas.subtype_mk (h := fun s ↦ (hw_mem s).1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.mono Icc_subset_Ici_self)
  rw [intervalIntegrable_iff]
  refine Integrable.mono'
    (integrableOn_const (C := C) (hs := by rw [uIoc]; exact measure_Ioc_lt_top.ne))
    hcomp_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ hC (w s) (hw_mem s))

/-- Characteristic integral operator `F(η)(t) = ∫ s in 0..t, α(ρ₀([0, 1 - η(s))) + μ((0, s]))`
on `C(Icc 0 t₀₀, ℝ)`. -/
def charIntegralOp {T : ℝ} (α : ℝ → ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t₀₀ : ℝ) (h0 : 0 ≤ t₀₀)
    (η : C(Icc (0 : ℝ) t₀₀, ℝ)) : C(Icc (0 : ℝ) t₀₀, ℝ) :=
  let g : ℝ → ℝ := fun s ↦ α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s)
  @dite _ (Continuous fun t : Icc (0 : ℝ) t₀₀ ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s) (Classical.dec _)
    (fun hg ↦ ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), g s, hg⟩) (fun _ ↦ 0)

theorem charIntegralOp_def {T : ℝ} (α : ℝ → ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t₀₀ : ℝ) (h0 : 0 ≤ t₀₀)
    (η : C(Icc (0 : ℝ) t₀₀, ℝ)) :
    charIntegralOp α ρ₀ μ t₀₀ h0 η =
      @dite _ (Continuous fun t : Icc (0 : ℝ) t₀₀ ↦
          ∫ s in (0 : ℝ)..(t : ℝ),
            α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s)) (Classical.dec _)
        (fun hg ↦ ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s), hg⟩)
        (fun _ ↦ 0) := rfl

private lemma continuous_charIntegral {T : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0))
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {t₀₀ : ℝ}
    (h0 : 0 ≤ t₀₀) (η : C(Icc (0 : ℝ) t₀₀, ℝ)) :
    Continuous fun t : Icc (0 : ℝ) t₀₀ ↦
      ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s) := by
  have hint := intervalIntegrable_charIntegrand hα ρ₀ μ h0 η 0 t₀₀
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le h0] at hprim
  exact hprim.comp_continuous continuous_subtype_val fun t ↦ t.2

/-- Pointwise evaluation of `charIntegralOp` when `α` is continuous on `[0, ∞)`. -/
@[simp]
theorem charIntegralOp_apply {T : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0))
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t₀₀ : ℝ)
    (h0 : 0 ≤ t₀₀) (η : C(Icc (0 : ℝ) t₀₀, ℝ)) (t : Icc (0 : ℝ) t₀₀) :
    charIntegralOp α ρ₀ μ t₀₀ h0 η t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s) := by
  rw [charIntegralOp_def]
  split_ifs with hg
  · rfl
  · exact absurd (continuous_charIntegral hα ρ₀ μ h0 η) hg

/-- Pointwise evaluation of `charIntegralOp` under `IsVelocityLaw α L`. -/
theorem IsVelocityLaw.charIntegralOp_apply {T L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t₀₀ : ℝ)
    (h0 : 0 ≤ t₀₀) (η : C(Icc (0 : ℝ) t₀₀, ℝ)) (t : Icc (0 : ℝ) t₀₀) :
    charIntegralOp α ρ₀ μ t₀₀ h0 η t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass ρ₀ (1 - IccExtend h0 η s) + cumulativeInflux μ s) :=
  Papers.arxiv_1903_00797.charIntegralOp_apply hα.continuousOn ρ₀ μ t₀₀ h0 η t

/-- Under an admissible velocity law and `0 ≤ t₀₀ ≤ 1`, `charIntegralOp` maps every curve into
`omegaCurveSet (vmin α ρ₀ μ) t₀₀`. -/
theorem charIntegralOp_mem_omegaCurveSet {T L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {t₀₀ : ℝ} (h0 : 0 ≤ t₀₀) (ht₁ : t₀₀ ≤ 1) (η : C(Icc (0 : ℝ) t₀₀, ℝ)) :
    charIntegralOp α ρ₀ μ t₀₀ h0 η ∈ omegaCurveSet (vmin α ρ₀ μ) t₀₀ := by
  rw [mem_omegaCurveSet_iff_sub_bounds (hα.vmin_pos ρ₀ μ).le h0 ht₁]
  refine ⟨by simp [hα.charIntegralOp_apply], fun s t hst ↦ ?_⟩
  rw [hα.charIntegralOp_apply, hα.charIntegralOp_apply,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_charIntegrand hα.continuousOn ρ₀ μ h0 η 0 t)
      (intervalIntegrable_charIntegrand hα.continuousOn ρ₀ μ h0 η 0 s)]
  have hint := intervalIntegrable_charIntegrand hα.continuousOn ρ₀ μ h0 η s t
  have hbd (u : ℝ) :
      vmin α ρ₀ μ ≤ α (remainingMass ρ₀ (1 - IccExtend h0 η u) + cumulativeInflux μ u) ∧
        α (remainingMass ρ₀ (1 - IccExtend h0 η u) + cumulativeInflux μ u) ≤ 1 := by
    have hw₀ : 0 ≤ remainingMass ρ₀ (1 - IccExtend h0 η u) + cumulativeInflux μ u :=
      add_nonneg (remainingMass_nonneg _ _) (cumulativeInflux_nonneg _ _)
    have hw₁ : remainingMass ρ₀ (1 - IccExtend h0 η u) + cumulativeInflux μ u ≤
        1 + stateMass ρ₀ + influxMass μ := by
      linarith [remainingMass_le_stateMass ρ₀ (1 - IccExtend h0 η u),
        cumulativeInflux_le_influxMass μ u]
    exact ⟨hα.vmin_le_apply ρ₀ μ hw₀ hw₁, hα.le_one hw₀⟩
  constructor
  · calc vmin α ρ₀ μ * ((t : ℝ) - s)
        = ∫ _ in (s : ℝ)..(t : ℝ), vmin α ρ₀ μ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in (s : ℝ)..(t : ℝ),
            α (remainingMass ρ₀ (1 - IccExtend h0 η u) + cumulativeInflux μ u) :=
          intervalIntegral.integral_mono_on hst intervalIntegrable_const hint fun u _ ↦ (hbd u).1
  · calc ∫ u in (s : ℝ)..(t : ℝ),
            α (remainingMass ρ₀ (1 - IccExtend h0 η u) + cumulativeInflux μ u)
        ≤ ∫ _ in (s : ℝ)..(t : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on hst hint intervalIntegrable_const fun u _ ↦ (hbd u).2
      _ = (t : ℝ) - s := by simp

/-- Self-mapping formulation of `charIntegralOp_mem_omegaCurveSet` on
`omegaCurveSet (vmin α ρ₀ μ) t₀₀`. -/
theorem mapsTo_charIntegralOp_omegaCurveSet {T L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    {t₀₀ : ℝ} (h0 : 0 ≤ t₀₀) (ht₁ : t₀₀ ≤ 1) :
    MapsTo (charIntegralOp α ρ₀ μ t₀₀ h0)
      (omegaCurveSet (vmin α ρ₀ μ) t₀₀) (omegaCurveSet (vmin α ρ₀ μ) t₀₀) :=
  fun η _ ↦ charIntegralOp_mem_omegaCurveSet hα h0 ht₁ η

end OmegaSpace

/-! ### 4. Semiflows, pushforward states, Lagrangian solutions, and weak solutions -/

section SemiflowAndLagrangian

/-- Semiflow `X(t; r, x₀)` of a time-varying vector field `v` on `[0, T] × [0, ∞)`: nonnegative on
`0 ≤ r ≤ t ≤ T` and `x₀ ≥ 0`, absolutely continuous in `t ∈ [r, T]` with initial condition
`X(r; r, x₀) = x₀`, and satisfying `(d/dt) X(t; r, x₀) = v(t, X(t; r, x₀))` almost everywhere on
`[r, T]`. -/
def IsSemiflowOf (T : ℝ) (v : ℝ → ℝ → ℝ) (X : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc r T, ∀ x₀ ≥ (0 : ℝ), 0 ≤ X t r x₀) ∧
  (∀ r ∈ Icc (0 : ℝ) T, ∀ x₀ ≥ (0 : ℝ),
    AbsolutelyContinuousOnInterval (fun t ↦ X t r x₀) r T ∧
    X r r x₀ = x₀ ∧
    ∀ᵐ t ∂(volume.restrict (Icc r T)),
      HasDerivWithinAt (fun s ↦ X s r x₀) (v t (X t r x₀)) (Icc r T) t)

@[simp, grind =]
theorem isSemiflowOf_iff (T : ℝ) (v : ℝ → ℝ → ℝ) (X : ℝ → ℝ → ℝ → ℝ) :
    IsSemiflowOf T v X ↔
      (∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc r T, ∀ x₀ ≥ (0 : ℝ), 0 ≤ X t r x₀) ∧
      (∀ r ∈ Icc (0 : ℝ) T, ∀ x₀ ≥ (0 : ℝ),
        AbsolutelyContinuousOnInterval (fun t ↦ X t r x₀) r T ∧
        X r r x₀ = x₀ ∧
        ∀ᵐ t ∂(volume.restrict (Icc r T)),
          HasDerivWithinAt (fun s ↦ X s r x₀) (v t (X t r x₀)) (Icc r T) t) := Iff.rfl

theorem isSemiflowOf_def (T : ℝ) (v : ℝ → ℝ → ℝ) (X : ℝ → ℝ → ℝ → ℝ) :
    IsSemiflowOf T v X =
      ((∀ r ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc r T, ∀ x₀ ≥ (0 : ℝ), 0 ≤ X t r x₀) ∧
      (∀ r ∈ Icc (0 : ℝ) T, ∀ x₀ ≥ (0 : ℝ),
        AbsolutelyContinuousOnInterval (fun t ↦ X t r x₀) r T ∧
        X r r x₀ = x₀ ∧
        ∀ᵐ t ∂(volume.restrict (Icc r T)),
          HasDerivWithinAt (fun s ↦ X s r x₀) (v t (X t r x₀)) (Icc r T) t)) := rfl

/-- Nonnegativity of a semiflow `X t r x₀` for `0 ≤ r ≤ t ≤ T` and `0 ≤ x₀`. -/
theorem IsSemiflowOf.nonneg {T : ℝ} {v : ℝ → ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX : IsSemiflowOf T v X) {r t x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc r T)
    (hx₀ : 0 ≤ x₀) : 0 ≤ X t r x₀ := hX.1 r hr t ht x₀ hx₀

/-- Absolute continuity of `t ↦ X t r x₀` on `[r, T]`. -/
theorem IsSemiflowOf.absolutelyContinuousOnInterval {T : ℝ} {v : ℝ → ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX : IsSemiflowOf T v X) {r x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (hx₀ : 0 ≤ x₀) :
    AbsolutelyContinuousOnInterval (fun t ↦ X t r x₀) r T := (hX.2 r hr x₀ hx₀).1

/-- Diagonal initial condition `X r r x₀ = x₀` of a semiflow. -/
theorem IsSemiflowOf.diag {T : ℝ} {v : ℝ → ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX : IsSemiflowOf T v X) {r x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (hx₀ : 0 ≤ x₀) :
    X r r x₀ = x₀ := (hX.2 r hr x₀ hx₀).2.1

/-- Almost-everywhere differential equation of a semiflow on `[r, T]`. -/
theorem IsSemiflowOf.ae_hasDerivWithinAt {T : ℝ} {v : ℝ → ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX : IsSemiflowOf T v X) {r x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (hx₀ : 0 ≤ x₀) :
    ∀ᵐ t ∂(volume.restrict (Icc r T)),
      HasDerivWithinAt (fun s ↦ X s r x₀) (v t (X t r x₀)) (Icc r T) t :=
  (hX.2 r hr x₀ hx₀).2.2

/-- Explicit integral formula `X t r x₀ = x₀ + ∫ s in r..t, v s 0` for any semiflow of a spatially
constant vector field on `[0, T] × [0, ∞)`. -/
theorem eq_add_intervalIntegral_of_isSemiflowOf {T : ℝ} {v : ℝ → ℝ → ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX : IsSemiflowOf T v X) (hv_const : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ≥ (0 : ℝ), v t x = v t 0)
    {r t x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc r T) (hx₀ : 0 ≤ x₀) :
    X t r x₀ = x₀ + ∫ s in r..t, v s 0 := by
  rcases ht.1.eq_or_lt with rfl | hrt
  · simp [hX.diag hr hx₀]
  · have hsub : uIcc r t ⊆ uIcc r T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hr.2]; exact Icc_subset_Icc_right ht.2
    have hAC : AbsolutelyContinuousOnInterval (fun s ↦ X s r x₀) r t :=
      (hX.absolutelyContinuousOnInterval hr hx₀).mono hsub
    have hae_deriv := (ae_restrict_iff' measurableSet_Icc).mp (hX.ae_hasDerivWithinAt hr hx₀)
    have hae_ne : ∀ᵐ s : ℝ, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
    have hV : ∀ᵐ s : ℝ, s ∈ uIoc r t → HasDerivAt (fun u ↦ X u r x₀) (v s 0) s := by
      filter_upwards [hae_deriv, hae_ne] with s hs hne hmem
      rw [uIoc_of_le ht.1] at hmem
      have hs_lt_t : s < t := lt_of_le_of_ne hmem.2 hne
      have hs_Icc : s ∈ Icc r T := ⟨hmem.1.le, hs_lt_t.le.trans ht.2⟩
      have hs_0T : s ∈ Icc (0 : ℝ) T := ⟨hr.1.trans hs_Icc.1, hs_Icc.2⟩
      have hd := (hs hs_Icc).hasDerivAt (Icc_mem_nhds hmem.1 (lt_of_lt_of_le hs_lt_t ht.2))
      rwa [hv_const s hs_0T (X s r x₀) (hX.nonneg hr hs_Icc hx₀)] at hd
    have hint := hAC.integral_eq_sub_of_ae_hasDerivAt hV
    rw [hX.diag hr hx₀] at hint
    linarith

/-- Uniqueness of the semiflow of a spatially constant vector field on
`{(t, r, x₀) | 0 ≤ r ≤ t ≤ T, 0 ≤ x₀}`. -/
theorem isSemiflowOf_eq_on {T : ℝ} {v : ℝ → ℝ → ℝ} {X₁ X₂ : ℝ → ℝ → ℝ → ℝ}
    (hX₁ : IsSemiflowOf T v X₁) (hX₂ : IsSemiflowOf T v X₂)
    (hv_const : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ≥ (0 : ℝ), v t x = v t 0)
    {r t x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc r T) (hx₀ : 0 ≤ x₀) :
    X₁ t r x₀ = X₂ t r x₀ := by
  rw [eq_add_intervalIntegral_of_isSemiflowOf hX₁ hv_const hr ht hx₀,
    eq_add_intervalIntegral_of_isSemiflowOf hX₂ hv_const hr ht hx₀]

/-- Pushforward state measure on `[0, 1)` at time `t` generated by transporting initial state `ρ₀`
along `x₀ ↦ X t 0 x₀` and boundary influx `μ|_{(0, t]}` along `s ↦ X t s 0`, then restricting to
`[0, 1)` via `Measure.comap Subtype.val`. -/
def pushforwardState {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t : ℝ) : FiniteMeasure (Ico (0 : ℝ) 1) :=
  let m₁ : Measure ℝ := Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _)
  let m₂ : Measure ℝ := Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
    ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t})
  have : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure m₂ := Measure.isFiniteMeasure_map _ _
  ⟨Measure.comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ) (m₁ + m₂), inferInstance⟩

theorem pushforwardState_toMeasure {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t : ℝ) :
    (pushforwardState X ρ₀ μ t : Measure (Ico (0 : ℝ) 1)) =
      Measure.comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ)
        (Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _) +
          Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
            ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t})) := rfl

/-- Evaluation of `pushforwardState` on any Borel subset `E ⊆ [0, 1)` as the sum of preimage
masses of `ρ₀` and `μ|_{(0, t]}`. -/
theorem pushforwardState_apply_real {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {t : ℝ}
    (hx : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _))
    (hs : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}))
    {E : Set (Ico (0 : ℝ) 1)} (hE : MeasurableSet E) :
    (pushforwardState X ρ₀ μ t : Measure (Ico (0 : ℝ) 1)).real E =
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).real {x₀ : Ico (0 : ℝ) 1 | X t 0 (x₀ : ℝ) ∈ Subtype.val '' E} +
        (μ : Measure (Ioc (0 : ℝ) T)).real
          {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t ∧ X t (s : ℝ) 0 ∈ Subtype.val '' E} := by
  have hemb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hE' : MeasurableSet (Subtype.val '' E) := hemb.measurableSet_image.mpr hE
  let m₁ : Measure ℝ := Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _)
  let m₂ : Measure ℝ := Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
    ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t})
  have hm₁ : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
  have hm₂ : IsFiniteMeasure m₂ := Measure.isFiniteMeasure_map _ _
  have hcut : MeasurableSet {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t} :=
    measurableSet_Iic.preimage measurable_subtype_coe
  rw [pushforwardState_toMeasure, measureReal_def,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs' ↦ hemb.measurableSet_image.mpr hs') (m₁ + m₂) hE,
    ← measureReal_def, measureReal_add_apply,
    map_measureReal_apply_of_aemeasurable hx hE',
    map_measureReal_apply_of_aemeasurable hs hE',
    measureReal_restrict_apply' hcut]
  congr 2
  ext s
  exact and_comm

/-- Change-of-variables formula for integrating any bounded measurable `g : [0, 1) → ℝ` against
`pushforwardState X ρ₀ μ t`. -/
theorem pushforwardState_integral {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {t : ℝ}
    (hx : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _))
    (hs : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}))
    {g : Ico (0 : ℝ) 1 → ℝ} (hg : Measurable g) {C : ℝ} (hbd : ∀ x, |g x| ≤ C) :
    ∫ x : Ico (0 : ℝ) 1, g x ∂(pushforwardState X ρ₀ μ t : Measure _) =
      (∫ x₀ : Ico (0 : ℝ) 1,
        (if h : X t 0 (x₀ : ℝ) ∈ Ico (0 : ℝ) 1 then g ⟨X t 0 (x₀ : ℝ), h⟩ else 0)
        ∂(ρ₀ : Measure _)) +
      ∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t},
        (if h : X t (s : ℝ) 0 ∈ Ico (0 : ℝ) 1 then g ⟨X t (s : ℝ) 0, h⟩ else 0)
        ∂(μ : Measure _) := by
  let G : ℝ → ℝ := Function.extend (Subtype.val : Ico (0 : ℝ) 1 → ℝ) g (0 : ℝ → ℝ)
  have hemb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hG_meas : Measurable G := hemb.measurable_extend hg measurable_const
  have hG_eq (y : ℝ) : G y = if h : y ∈ Ico (0 : ℝ) 1 then g ⟨y, h⟩ else 0 := by
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · rw [dite_eq_left hy]
      exact Subtype.coe_injective.extend_apply g (0 : ℝ → ℝ) (⟨y, hy⟩ : Ico (0 : ℝ) 1)
    · rw [dite_eq_right hy]
      exact Function.extend_apply' g (0 : ℝ → ℝ) y fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)
  have hG_ind : (Ico (0 : ℝ) 1).indicator G = G := by
    ext y
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · exact indicator_of_mem hy G
    · rw [indicator_of_notMem hy, hG_eq y, dite_eq_right hy]
  have hC0 : 0 ≤ max 0 C := le_max_left 0 C
  have hG_bd (y : ℝ) : ‖G y‖ ≤ max 0 C := by
    rw [hG_eq y]
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · rw [dite_eq_left hy, Real.norm_eq_abs]
      exact (hbd ⟨y, hy⟩).trans (le_max_right 0 C)
    · rw [dite_eq_right hy, norm_zero]
      exact hC0
  let m₁ : Measure ℝ := Measure.map (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _)
  let m₂ : Measure ℝ := Measure.map (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
    ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t})
  have hm₁ : IsFiniteMeasure m₁ := Measure.isFiniteMeasure_map _ _
  have hm₂ : IsFiniteMeasure m₂ := Measure.isFiniteMeasure_map _ _
  have hint₁ : Integrable G m₁ :=
    Integrable.of_bound hG_meas.aestronglyMeasurable (max 0 C) (ae_of_all _ hG_bd)
  have hint₂ : Integrable G m₂ :=
    Integrable.of_bound hG_meas.aestronglyMeasurable (max 0 C) (ae_of_all _ hG_bd)
  have hsub_eq : (fun x : Ico (0 : ℝ) 1 ↦ g x) = fun x : Ico (0 : ℝ) 1 ↦ G (x : ℝ) := by
    ext x; exact (Subtype.coe_injective.extend_apply g (0 : ℝ → ℝ) x).symm
  rw [pushforwardState_toMeasure, hsub_eq,
    integral_subtype_comap measurableSet_Ico G, ← integral_indicator measurableSet_Ico, hG_ind,
    integral_add_measure hint₁ hint₂,
    integral_map hx hG_meas.aestronglyMeasurable,
    integral_map hs hG_meas.aestronglyMeasurable]
  simp_rw [hG_eq]

/-- Change-of-variables formula for integrating `x ↦ f (x : ℝ)` against `pushforwardState`. -/
theorem pushforwardState_integral_coe {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {t : ℝ}
    (hx : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _))
    (hs : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}))
    {f : ℝ → ℝ} (hf : Measurable fun x : Ico (0 : ℝ) 1 ↦ f (x : ℝ)) {C : ℝ}
    (hbd : ∀ x ∈ Ico (0 : ℝ) 1, |f x| ≤ C) :
    ∫ x : Ico (0 : ℝ) 1, f (x : ℝ) ∂(pushforwardState X ρ₀ μ t : Measure _) =
      (∫ x₀ : Ico (0 : ℝ) 1,
        (Ico (0 : ℝ) 1).indicator f (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
      ∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t},
        (Ico (0 : ℝ) 1).indicator f (X t (s : ℝ) 0) ∂(μ : Measure _) := by
  rw [pushforwardState_integral hx hs hf (fun x ↦ hbd x.1 x.2)]
  have hind (y : ℝ) :
      (if h : y ∈ Ico (0 : ℝ) 1 then f y else 0) = (Ico (0 : ℝ) 1).indicator f y := by
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · rw [dite_eq_left hy, indicator_of_mem hy]
    · rw [dite_eq_right hy, indicator_of_notMem hy]
  simp_rw [hind]

/-- Indicator-integral representation of `(pushforwardState X ρ₀ μ t).real E` on `[0, 1)`. -/
theorem pushforwardState_apply_real_eq_integral_indicator {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {t : ℝ}
    (hx : AEMeasurable (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) (ρ₀ : Measure _))
    (hs : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}))
    {E : Set (Ico (0 : ℝ) 1)} (hE : MeasurableSet E) :
    (pushforwardState X ρ₀ μ t : Measure (Ico (0 : ℝ) 1)).real E =
      (∫ x₀ : Ico (0 : ℝ) 1,
        (Subtype.val '' E).indicator (1 : ℝ → ℝ) (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
      ∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t},
        (Subtype.val '' E).indicator (1 : ℝ → ℝ) (X t (s : ℝ) 0) ∂(μ : Measure _) := by
  have hemb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hE' : MeasurableSet (Subtype.val '' E) := hemb.measurableSet_image.mpr hE
  have hf_meas : Measurable fun x : Ico (0 : ℝ) 1 ↦
      (Subtype.val '' E).indicator (1 : ℝ → ℝ) (x : ℝ) :=
    (measurable_const.indicator hE').comp measurable_subtype_coe
  have hbd (y : ℝ) (_ : y ∈ Ico (0 : ℝ) 1) :
      |(Subtype.val '' E).indicator (1 : ℝ → ℝ) y| ≤ 1 := by
    by_cases hy : y ∈ Subtype.val '' E <;> simp [hy]
  have hind_eq : (Ico (0 : ℝ) 1).indicator ((Subtype.val '' E).indicator (1 : ℝ → ℝ)) =
      (Subtype.val '' E).indicator (1 : ℝ → ℝ) := by
    ext y
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · exact indicator_of_mem hy _
    · have hyE : y ∉ Subtype.val '' E := fun ⟨z, _, hz⟩ ↦ hy (hz ▸ z.2)
      rw [indicator_of_notMem hy, indicator_of_notMem hyE]
  have hsub_ind : (fun x : Ico (0 : ℝ) 1 ↦ (Subtype.val '' E).indicator (1 : ℝ → ℝ) (x : ℝ)) =
      E.indicator (1 : Ico (0 : ℝ) 1 → ℝ) := by
    ext x
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem (mem_image_of_mem Subtype.val hxE), indicator_of_mem hxE]; rfl
    · have hxE' : (x : ℝ) ∉ Subtype.val '' E := by
        rintro ⟨z, hz, hzx⟩; exact hxE (Subtype.ext hzx ▸ hz)
      rw [indicator_of_notMem hxE', indicator_of_notMem hxE]
  rw [← integral_indicator_one hE, ← hsub_ind,
    pushforwardState_integral_coe hx hs hf_meas hbd, hind_eq]

/-- At `t = 0`, pushing forward along any map with `X 0 0 x₀ = x₀` on `[0, 1)` recovers `ρ₀`. -/
theorem pushforwardState_zero {T : ℝ} {X : ℝ → ℝ → ℝ → ℝ}
    (hX₀ : ∀ x₀ : Ico (0 : ℝ) 1, X 0 0 (x₀ : ℝ) = x₀)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    pushforwardState X ρ₀ μ 0 = ρ₀ := by
  have hemb : MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  ext E hE
  have hfun : (fun x₀ : Ico (0 : ℝ) 1 ↦ X 0 0 (x₀ : ℝ)) = Subtype.val := funext hX₀
  have hemp : {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ 0} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [s.2.1]
  rw [pushforwardState_toMeasure, hfun, hemp, Measure.restrict_empty, Measure.map_zero, add_zero,
    hemb.comap_map]

/-- Extension by zero of a measure curve `ρ : [0, T] → FiniteMeasure [0, 1)` to all `t : ℝ`. -/
def extendMeasureCurve {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) (t : ℝ) :
    Measure (Ico (0 : ℝ) 1) :=
  if ht : t ∈ Icc (0 : ℝ) T then (ρ ⟨t, ht⟩ : Measure (Ico (0 : ℝ) 1)) else 0

theorem extendMeasureCurve_def {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    (t : ℝ) :
    extendMeasureCurve ρ t =
      if ht : t ∈ Icc (0 : ℝ) T then (ρ ⟨t, ht⟩ : Measure (Ico (0 : ℝ) 1)) else 0 := rfl

@[simp, grind =]
theorem extendMeasureCurve_of_mem {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    extendMeasureCurve ρ t = (ρ ⟨t, ht⟩ : Measure (Ico (0 : ℝ) 1)) := by
  rw [extendMeasureCurve_def]; split_ifs; rfl

@[simp, grind =]
theorem extendMeasureCurve_of_notMem {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) T) :
    extendMeasureCurve ρ t = 0 := by
  rw [extendMeasureCurve_def]; split_ifs; rfl

theorem extendMeasureCurve_coe {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    (t : Icc (0 : ℝ) T) :
    extendMeasureCurve ρ (t : ℝ) = (ρ t : Measure (Ico (0 : ℝ) 1)) :=
  extendMeasureCurve_of_mem ρ t.2

/-- `extendMeasureCurve ρ t` is a finite measure at every `t : ℝ`. -/
instance instIsFiniteMeasureExtendMeasureCurve {T : ℝ}
    (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) (t : ℝ) :
    IsFiniteMeasure (extendMeasureCurve ρ t) := by
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · rw [extendMeasureCurve_of_mem ρ ht]; infer_instance
  · rw [extendMeasureCurve_of_notMem ρ ht]; infer_instance

/-- Total load curve `W(t) = ρ_t([0, 1))` extended by `0` outside `[0, T]`. -/
def totalLoadCurve {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) (t : ℝ) : ℝ :=
  (extendMeasureCurve ρ t).real Set.univ

theorem totalLoadCurve_def {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) (t : ℝ) :
    totalLoadCurve ρ t = (extendMeasureCurve ρ t).real Set.univ := rfl

/-- Total load `totalLoadCurve ρ t` is nonnegative for all `t : ℝ`. -/
theorem totalLoadCurve_nonneg {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    (t : ℝ) : 0 ≤ totalLoadCurve ρ t := measureReal_nonneg

@[simp, grind =]
theorem totalLoadCurve_of_mem {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    totalLoadCurve ρ t = stateMass (ρ ⟨t, ht⟩) := by
  rw [totalLoadCurve_def, extendMeasureCurve_of_mem ρ ht, stateMass_def]

@[simp, grind =]
theorem totalLoadCurve_of_notMem {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) T) :
    totalLoadCurve ρ t = 0 := by
  rw [totalLoadCurve_def, extendMeasureCurve_of_notMem ρ ht, measureReal_zero_apply]

theorem totalLoadCurve_coe {T : ℝ} (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
    (t : Icc (0 : ℝ) T) :
    totalLoadCurve ρ (t : ℝ) = stateMass (ρ t) := totalLoadCurve_of_mem ρ t.2

/-- Lagrangian solution `Φ : [0, T] → FiniteMeasure [0, 1)` for initial datum `ρ₀` and boundary
influx `μ`, pushed forward along a semiflow `X` of the nonlocal velocity `t ↦ α(W(t))`. -/
def IsLagrangianSolution (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) : Prop :=
  ∃ X : ℝ → ℝ → ℝ → ℝ,
    IsSemiflowOf T (fun t _ ↦ α (totalLoadCurve Φ t)) X ∧
      ∀ t : Icc (0 : ℝ) T, Φ t = pushforwardState X ρ₀ μ t

@[simp, grind =]
theorem isLagrangianSolution_iff (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) :
    IsLagrangianSolution α T ρ₀ μ Φ ↔
      ∃ X : ℝ → ℝ → ℝ → ℝ,
        IsSemiflowOf T (fun t _ ↦ α (totalLoadCurve Φ t)) X ∧
          ∀ t : Icc (0 : ℝ) T, Φ t = pushforwardState X ρ₀ μ t := Iff.rfl

theorem isLagrangianSolution_def (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) :
    IsLagrangianSolution α T ρ₀ μ Φ =
      (∃ X : ℝ → ℝ → ℝ → ℝ,
        IsSemiflowOf T (fun t _ ↦ α (totalLoadCurve Φ t)) X ∧
          ∀ t : Icc (0 : ℝ) T, Φ t = pushforwardState X ρ₀ μ t) := rfl

/-- Every Lagrangian solution satisfies the initial condition `Φ 0 = ρ₀` when `0 ≤ T`. -/
theorem IsLagrangianSolution.apply_zero {α : ℝ → ℝ} {T : ℝ} {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hΦ : IsLagrangianSolution α T ρ₀ μ Φ) (hT : 0 ≤ T) :
    Φ ⟨0, left_mem_Icc.mpr hT⟩ = ρ₀ := by
  rcases hΦ with ⟨X, hX, hpush⟩
  rw [hpush ⟨0, left_mem_Icc.mpr hT⟩]
  exact pushforwardState_zero (fun x₀ ↦ hX.diag (left_mem_Icc.mpr hT) x₀.2.1) ρ₀ μ

end SemiflowAndLagrangian

section WeakSolutions

/-- Closed-interval weak test function on `[0, T] × [0, 1]`: vanishes at the outflow boundary
`x = 1`, is differentiable in `x ∈ [0, 1]` with jointly continuous spatial derivative on
`[0, T] × [0, 1]`, and is uniformly Lipschitz in `t ∈ [0, T]` across `x ∈ [0, 1]`. -/
def IsWeakTestFunction (T : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Icc 0 1) x) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
    (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
  ∃ K : ℝ≥0, ∀ x ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)

@[simp, grind =]
theorem isWeakTestFunction_iff (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsWeakTestFunction T φ ↔
      (∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Icc 0 1) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
        (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
      ∃ K : ℝ≥0, ∀ x ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T) := Iff.rfl

theorem isWeakTestFunction_def (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsWeakTestFunction T φ =
      ((∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Icc 0 1) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
        (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ∧
      ∃ K : ℝ≥0, ∀ x ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)) := rfl

/-- Literal half-open test-function condition on `[0, T] × [0, 1)` with `φ t 1 = 0` and pointwise
in `x ∈ [0, 1)` Lipschitz continuity in `t ∈ [0, T]`. -/
def IsLiteralWeakTestFunction (T : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Ico (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Ico 0 1) x) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Ico 0 1) p.2)
    (Icc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1) ∧
  ∀ x ∈ Ico (0 : ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)

@[simp, grind =]
theorem isLiteralWeakTestFunction_iff (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsLiteralWeakTestFunction T φ ↔
      (∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Ico (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Ico 0 1) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Ico 0 1) p.2)
        (Icc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T) := Iff.rfl

theorem isLiteralWeakTestFunction_def (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsLiteralWeakTestFunction T φ =
      ((∀ t ∈ Icc (0 : ℝ) T, φ t 1 = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Ico (0 : ℝ) 1, DifferentiableWithinAt ℝ (φ t) (Ico 0 1) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Ico 0 1) p.2)
        (Icc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)) := rfl

/-- Every `IsWeakTestFunction` satisfies `IsLiteralWeakTestFunction`. -/
theorem IsWeakTestFunction.isLiteralWeakTestFunction {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsWeakTestFunction T φ) : IsLiteralWeakTestFunction T φ := by
  rcases hφ with ⟨h1, hdiff, hcont, ⟨K, hlip⟩⟩
  refine ⟨h1, fun t ht x hx ↦ (hdiff t ht x (Ico_subset_Icc_self hx)).mono Ico_subset_Icc_self,
    ?_, fun x hx ↦ ⟨K, hlip x (Ico_subset_Icc_self hx)⟩⟩
  refine (hcont.mono (prod_mono Subset.rfl Ico_subset_Icc_self)).congr fun p hp ↦ ?_
  have hd := (hdiff p.1 hp.1 p.2 (Ico_subset_Icc_self hp.2)).hasDerivWithinAt.mono
    Ico_subset_Icc_self
  exact hd.derivWithin (uniqueDiffOn_Ico 0 1 p.2 hp.2)

/-- Every `IsWeakTestFunction` is continuous in `x ∈ [0, 1]` at each `t ∈ [0, T]`. -/
theorem IsWeakTestFunction.continuousOn_space {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsWeakTestFunction T φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (φ t) (Icc 0 1) :=
  fun x hx ↦ (hφ.2.1 t ht x hx).continuousWithinAt

/-- Every `IsWeakTestFunction` is jointly continuous on `[0, T] × [0, 1]`. -/
theorem IsWeakTestFunction.continuousOn_uncurry {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsWeakTestFunction T φ) :
    ContinuousOn (Function.uncurry φ) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := hφ.2.2.2
  rw [Metric.continuousOn_iff]
  intro ⟨t₀, x₀⟩ hp₀ ε hε
  obtain ⟨δₓ, hδₓ, hx_near⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ.continuousOn_space hp₀.1 x₀ hp₀.2) (ε / 2) (half_pos hε)
  let δ := min δₓ ((ε / 2) / ((K : ℝ) + 1))
  refine ⟨δ, lt_min hδₓ (div_pos (half_pos hε) (by positivity)), fun ⟨t, x⟩ hp hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdt : dist t t₀ < (ε / 2) / ((K : ℝ) + 1) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hdx : dist x x₀ < δₓ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hlip_bound : dist (φ t x) (φ t₀ x) ≤ (K : ℝ) * dist t t₀ :=
    (hK x hp.2).dist_le_mul t hp.1 t₀ hp₀.1
  have hKt : (K : ℝ) * dist t t₀ < ε / 2 := by
    calc (K : ℝ) * dist t t₀ ≤ ((K : ℝ) + 1) * dist t t₀ := by
          nlinarith [dist_nonneg (x := t) (y := t₀)]
      _ < ((K : ℝ) + 1) * ((ε / 2) / ((K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hdt (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  calc dist (φ t x) (φ t₀ x₀)
      ≤ dist (φ t x) (φ t₀ x) + dist (φ t₀ x) (φ t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hlip_bound hKt) (hx_near hp.2 hdx)
    _ = ε := add_halves ε

/-- Nontrivial linear test function `(t, x) ↦ 1 - x` belongs to `IsWeakTestFunction T`. -/
theorem isWeakTestFunction_one_sub (T : ℝ) : IsWeakTestFunction T (fun _ x ↦ 1 - x) := by
  have hd (x : ℝ) : HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Icc 0 1) x := by
    have h01 : (-1 : ℝ) = 0 - 1 := by norm_num
    rw [h01]
    exact (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (1 : ℝ)).sub
      (hasDerivWithinAt_id x (Icc (0 : ℝ) 1))
  refine ⟨fun _ _ ↦ sub_self 1, fun _ _ x _ ↦ (hd x).differentiableWithinAt, ?_,
    ⟨0, fun x _ ↦ (LipschitzWith.const (1 - x)).lipschitzOnWith⟩⟩
  refine (continuousOn_const (c := (-1 : ℝ))).congr fun p hp ↦ ?_
  exact (hd p.2).derivWithin (uniqueDiffOn_Icc zero_lt_one p.2 hp.2)

/-- Measure-valued weak solution `ρ : [0, T] → FiniteMeasure [0, 1)` of the conservation law
with initial condition `ρ₀` and boundary influx `μ`: integrable total load `W(t) = ρ_t([0, 1))`
and weak transport identity on `(0, τ] × [0, 1)` for every `τ ∈ [0, T]` and every test function
`φ` satisfying `IsWeakTestFunction T φ`. -/
def IsWeakSolution (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) : Prop :=
  IntegrableOn (totalLoadCurve ρ) (Icc 0 T) ∧
  ∀ τ : Icc (0 : ℝ) T, ∀ φ : ℝ → ℝ → ℝ, IsWeakTestFunction T φ →
    0 = (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
            α (totalLoadCurve ρ t) * derivWithin (φ t) (Icc 0 1) x)
          ∂(extendMeasureCurve ρ t)) +
        (∫ t : Ioc (0 : ℝ) T in {t : Ioc (0 : ℝ) T | (t : ℝ) ≤ τ}, φ t 0 ∂(μ : Measure _)) -
        (∫ x : Ico (0 : ℝ) 1, φ τ x ∂(ρ τ : Measure _)) +
        (∫ x : Ico (0 : ℝ) 1, φ 0 x ∂(ρ₀ : Measure _))

@[simp, grind =]
theorem isWeakSolution_iff (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) :
    IsWeakSolution α T ρ₀ μ ρ ↔
      IntegrableOn (totalLoadCurve ρ) (Icc 0 T) ∧
      ∀ τ : Icc (0 : ℝ) T, ∀ φ : ℝ → ℝ → ℝ, IsWeakTestFunction T φ →
        0 = (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
              (derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
                α (totalLoadCurve ρ t) * derivWithin (φ t) (Icc 0 1) x)
              ∂(extendMeasureCurve ρ t)) +
            (∫ t : Ioc (0 : ℝ) T in {t : Ioc (0 : ℝ) T | (t : ℝ) ≤ τ},
              φ t 0 ∂(μ : Measure _)) -
            (∫ x : Ico (0 : ℝ) 1, φ τ x ∂(ρ τ : Measure _)) +
            (∫ x : Ico (0 : ℝ) 1, φ 0 x ∂(ρ₀ : Measure _)) := Iff.rfl

theorem isWeakSolution_def (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)) :
    IsWeakSolution α T ρ₀ μ ρ =
      (IntegrableOn (totalLoadCurve ρ) (Icc 0 T) ∧
      ∀ τ : Icc (0 : ℝ) T, ∀ φ : ℝ → ℝ → ℝ, IsWeakTestFunction T φ →
        0 = (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
              (derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
                α (totalLoadCurve ρ t) * derivWithin (φ t) (Icc 0 1) x)
              ∂(extendMeasureCurve ρ t)) +
            (∫ t : Ioc (0 : ℝ) T in {t : Ioc (0 : ℝ) T | (t : ℝ) ≤ τ},
              φ t 0 ∂(μ : Measure _)) -
            (∫ x : Ico (0 : ℝ) 1, φ τ x ∂(ρ τ : Measure _)) +
            (∫ x : Ico (0 : ℝ) 1, φ 0 x ∂(ρ₀ : Measure _))) := rfl

/-- Integrability of `totalLoadCurve ρ` on `[0, T]` for any weak solution. -/
theorem IsWeakSolution.integrableOn_totalLoadCurve {α : ℝ → ℝ} {T : ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)} (hρ : IsWeakSolution α T ρ₀ μ ρ) :
    IntegrableOn (totalLoadCurve ρ) (Icc 0 T) := hρ.1

/-- Weak integral identity of a measure-valued weak solution against any `IsWeakTestFunction`. -/
theorem IsWeakSolution.integral_eq {α : ℝ → ℝ} {T : ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ρ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)} (hρ : IsWeakSolution α T ρ₀ μ ρ)
    (τ : Icc (0 : ℝ) T) {φ : ℝ → ℝ → ℝ} (hφ : IsWeakTestFunction T φ) :
    0 = (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
            α (totalLoadCurve ρ t) * derivWithin (φ t) (Icc 0 1) x)
          ∂(extendMeasureCurve ρ t)) +
        (∫ t : Ioc (0 : ℝ) T in {t : Ioc (0 : ℝ) T | (t : ℝ) ≤ τ}, φ t 0 ∂(μ : Measure _)) -
        (∫ x : Ico (0 : ℝ) 1, φ τ x ∂(ρ τ : Measure _)) +
        (∫ x : Ico (0 : ℝ) 1, φ 0 x ∂(ρ₀ : Measure _)) := hρ.2 τ φ hφ

end WeakSolutions

end Papers.arxiv_1903_00797
