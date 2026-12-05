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

public import Papers.arxiv_1903_00797.LagrangianSemigroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Lagrangian Solutions, Existence, Uniqueness, and Semigroup Property

Constructs global characteristic curves and unique global Lagrangian solutions on `[0, T]` (`0 ≤ T`)
for nonlocal scalar conservation laws with finite Borel measure initial data `ρ₀` on `[0, 1)` and
boundary influx `μ` on `(0, T]` (`arXiv:1903.00797`, Sections 3.3–3.4), proves global uniqueness
and the two-parameter semigroup property (Lemma 3.9), and proves preservation of zero singular
continuous part along the global solution (Lemma 3.5).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Global characteristic curves**: `IsGlobalCharCurve`, `isGlobalCharCurve_iff`,
  `isGlobalCharCurve_def`, `IsGlobalCharCurve.apply_zero`, `IsGlobalCharCurve.sub_bounds`,
  `existsUnique_isGlobalCharCurve`, `lagrangianCharCurve`, `lagrangianCharCurve_spec`,
  `lagrangianCharCurve_unique`, `lagrangianCharCurve_zero`, `lagrangianCharCurve_sub_bounds`,
  `lagrangianCharCurve_integral_eq`, `lagrangianCharCurve_ae_hasDerivAt`.
- **Global Lagrangian solutions**: `isLagrangianSolution_unique`,
  `existsUnique_isLagrangianSolution`, `lagrangianSemiflow`, `lagrangianSemiflow_def`,
  `lagrangianSemiflow_isSemiflowOf`, `lagrangianSolution`,
  `lagrangianSolution_eq_pushforwardState`, `lagrangianSolution_spec`, `lagrangianSolution_unique`,
  `lagrangianSolution_apply_zero`, `totalLoadCurve_lagrangianSolution_eq`,
  `lagrangianSolution_semigroup`, `lagrangianSolution_hasZeroSingularContinuousPart`.

## Source correspondence

`JGMK-Dec24.tex` (Sections 3.3–3.4, lines 1104–1660):
- Lemma 3.5 (lines 1147–1197): `lagrangianSolution_hasZeroSingularContinuousPart`.
- Section 3.3, items `(P1)`–`(P13)` and equations (3.27)–(3.30), (3.37) (lines 1225–1485):
  `IsGlobalCharCurve`, `existsUnique_isGlobalCharCurve`, `lagrangianCharCurve`,
  `lagrangianCharCurve_ae_hasDerivAt`, `totalLoadCurve_lagrangianSolution_eq`.
- Section 3.4, Definitions 3.6–3.7, equation (3.41), and Lemma 3.9 (lines 1498–1659):
  `existsUnique_isLagrangianSolution`, `isLagrangianSolution_unique`, `lagrangianSemiflow`,
  `lagrangianSolution`, `lagrangianSolution_semigroup`.

## Implementation notes

See `README.md` (`## Formalization Notes`, Minor Proof-Level Typographical Notes) for minor
proof-level typographical slips in Section 3.3 (item `(P6)`, lines 1275–1276, 1443, 1465) and
Lemma 3.9 (lines 1621–1623, 1642–1645).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma pushforwardState_congr {T : ℝ} {X₁ X₂ : ℝ → ℝ → ℝ → ℝ}
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {t : ℝ}
    (hx : ∀ x₀ : Ico (0 : ℝ) 1, X₁ t 0 (x₀ : ℝ) = X₂ t 0 (x₀ : ℝ))
    (hs : ∀ s : Ioc (0 : ℝ) T, (s : ℝ) ≤ t → X₁ t (s : ℝ) 0 = X₂ t (s : ℝ) 0) :
    pushforwardState X₁ ρ₀ μ t = pushforwardState X₂ ρ₀ μ t := by
  ext E hE; rw [pushforwardState_toMeasure, pushforwardState_toMeasure]
  have hfx : (fun x₀ : Ico (0 : ℝ) 1 ↦ X₁ t 0 (x₀ : ℝ)) =
      fun x₀ : Ico (0 : ℝ) 1 ↦ X₂ t 0 (x₀ : ℝ) := funext hx
  have hfs : (fun s : Ioc (0 : ℝ) T ↦ X₁ t (s : ℝ) 0) =ᵐ[(μ : Measure _).restrict
      {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}] fun s : Ioc (0 : ℝ) T ↦ X₂ t (s : ℝ) 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Iic.preimage measurable_subtype_coe)]
      with s h using hs s h
  rw [hfx, Measure.map_congr hfs]

/-! ### 1. Global characteristic curves and iterative construction -/

section GlobalCharCurve

/-- Global characteristic integral equation on `[0, T]` (`h0T : 0 ≤ T`):
`ξ(t) = ∫ s in 0..t, α(ρ₀([0, 1 - ξ(s))) + μ({r ∈ (0, s] | ξ(s) - ξ(r) < 1}))`. -/
def IsGlobalCharCurve (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (h0T : 0 ≤ T) (ξ : C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  ∀ t : Icc (0 : ℝ) T, ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
    α (remainingMass ρ₀ (1 - IccExtend h0T ξ s) +
      (μ : Measure (Ioc (0 : ℝ) T)).real
        {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend h0T ξ s - IccExtend h0T ξ r < 1})

@[simp, grind =]
theorem isGlobalCharCurve_iff (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (h0T : 0 ≤ T) (ξ : C(Icc (0 : ℝ) T, ℝ)) :
    IsGlobalCharCurve α T ρ₀ μ h0T ξ ↔
      ∀ t : Icc (0 : ℝ) T, ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass ρ₀ (1 - IccExtend h0T ξ s) +
          (μ : Measure (Ioc (0 : ℝ) T)).real
            {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend h0T ξ s - IccExtend h0T ξ r < 1}) :=
  Iff.rfl

theorem isGlobalCharCurve_def (α : ℝ → ℝ) (T : ℝ) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (h0T : 0 ≤ T) (ξ : C(Icc (0 : ℝ) T, ℝ)) :
    IsGlobalCharCurve α T ρ₀ μ h0T ξ =
      (∀ t : Icc (0 : ℝ) T, ξ t = ∫ s in (0 : ℝ)..(t : ℝ),
        α (remainingMass ρ₀ (1 - IccExtend h0T ξ s) +
          (μ : Measure (Ioc (0 : ℝ) T)).real
            {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend h0T ξ s - IccExtend h0T ξ r < 1})) := rfl

private abbrev globalLoad {T S : ℝ} (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (h0S : 0 ≤ S) (ξ : C(Icc (0 : ℝ) S, ℝ)) (s : ℝ) : ℝ :=
  remainingMass ρ₀ (1 - IccExtend h0S ξ s) +
    (μ : Measure (Ioc (0 : ℝ) T)).real
      {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend h0S ξ s - IccExtend h0S ξ r < 1}

private lemma measurable_globalInfluxTerm {T S : ℝ} (h0S : 0 ≤ S)
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (ξ : C(Icc (0 : ℝ) S, ℝ)) :
    Measurable fun s : ℝ ↦ (μ : Measure (Ioc (0 : ℝ) T)).real
      {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend h0S ξ s - IccExtend h0S ξ r < 1} := by
  let E : Set (ℝ × Ioc (0 : ℝ) T) :=
    {p | (p.2 : ℝ) ≤ p.1 ∧ IccExtend h0S ξ p.1 - IccExtend h0S ξ (p.2 : ℝ) < 1}
  have hE : MeasurableSet E :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet.inter
      (isOpen_lt (((ξ.IccExtend h0S).continuous.comp continuous_fst).sub
        ((ξ.IccExtend h0S).continuous.comp (continuous_subtype_val.comp continuous_snd)))
        continuous_const).measurableSet
  have hlint : Measurable fun s : ℝ ↦
      ∫⁻ r : Ioc (0 : ℝ) T, E.indicator (1 : ℝ × Ioc (0 : ℝ) T → ℝ≥0∞) (s, r) ∂(μ : Measure _) :=
    (measurable_const.indicator hE).lintegral_prod_right'
  have heq : (fun s : ℝ ↦ (μ : Measure (Ioc (0 : ℝ) T)).real
      {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend h0S ξ s - IccExtend h0S ξ r < 1}) =
      fun s : ℝ ↦ (∫⁻ r : Ioc (0 : ℝ) T,
        E.indicator (1 : ℝ × Ioc (0 : ℝ) T → ℝ≥0∞) (s, r) ∂(μ : Measure _)).toReal := by
    ext s
    have hslice : MeasurableSet {r : Ioc (0 : ℝ) T | (s, r) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [measureReal_def, show {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧
        IccExtend h0S ξ s - IccExtend h0S ξ r < 1} = {r : Ioc (0 : ℝ) T | (s, r) ∈ E} from rfl,
      ← lintegral_indicator_one hslice]
    rfl
  rw [heq]; exact ENNReal.measurable_toReal.comp hlint

private lemma intervalIntegrable_globalCharIntegrand {T S : ℝ} {α : ℝ → ℝ}
    (hα : ContinuousOn α (Ici 0)) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (h0S : 0 ≤ S) (ξ : C(Icc (0 : ℝ) S, ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ α (globalLoad ρ₀ μ h0S ξ s)) volume a b := by
  have hw_mem (s : ℝ) : globalLoad ρ₀ μ h0S ξ s ∈ Icc 0 (stateMass ρ₀ + influxMass μ) :=
    ⟨add_nonneg (remainingMass_nonneg _ _) measureReal_nonneg,
      add_le_add (remainingMass_le_stateMass _ _) (measureReal_mono (subset_univ _))⟩
  have hw_meas : Measurable (globalLoad ρ₀ μ h0S ξ) :=
    ((measurable_remainingMass ρ₀).comp
      (measurable_const.sub (ξ.IccExtend h0S).continuous.measurable)).add
      (measurable_globalInfluxTerm h0S μ ξ)
  have hcomp_meas : Measurable fun s ↦ α (globalLoad ρ₀ μ h0S ξ s) :=
    (continuousOn_iff_continuous_domRestrict.mp hα).measurable.comp
      (hw_meas.subtype_mk (h := fun s ↦ (hw_mem s).1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.mono Icc_subset_Ici_self)
  exact intervalIntegrable_iff.mpr <| Integrable.mono'
    (integrableOn_const (C := C) (hs := by rw [uIoc]; exact measure_Ioc_lt_top.ne))
    hcomp_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ hC _ (hw_mem s))

/-- Every global characteristic curve vanishes at `t = 0`. -/
theorem IsGlobalCharCurve.apply_zero {T : ℝ} {α : ℝ → ℝ} {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {h0T : 0 ≤ T} {ξ : C(Icc (0 : ℝ) T, ℝ)}
    (hξ : IsGlobalCharCurve α T ρ₀ μ h0T ξ) :
    ξ ⟨0, left_mem_Icc.mpr h0T⟩ = 0 := by simpa using hξ ⟨0, left_mem_Icc.mpr h0T⟩

/-- Every global characteristic curve under an admissible velocity law satisfies uniform
bi-Lipschitz increment bounds `vmin α ρ₀ μ * (t - s) ≤ ξ t - ξ s ≤ t - s`. -/
theorem IsGlobalCharCurve.sub_bounds {T L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {h0T : 0 ≤ T} {ξ : C(Icc (0 : ℝ) T, ℝ)} (hξ : IsGlobalCharCurve α T ρ₀ μ h0T ξ)
    {s t : Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ t) :
    vmin α ρ₀ μ * ((t : ℝ) - s) ≤ ξ t - ξ s ∧ ξ t - ξ s ≤ (t : ℝ) - s := by
  have hi (a b : ℝ) := intervalIntegrable_globalCharIntegrand hα.continuousOn ρ₀ μ h0T ξ a b
  rw [hξ t, hξ s, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)]
  have hbd (u : ℝ) : vmin α ρ₀ μ ≤ α (globalLoad ρ₀ μ h0T ξ u) ∧
      α (globalLoad ρ₀ μ h0T ξ u) ≤ 1 := by
    have hw₀ : 0 ≤ globalLoad ρ₀ μ h0T ξ u :=
      add_nonneg (remainingMass_nonneg _ _) measureReal_nonneg
    have hw₁ : globalLoad ρ₀ μ h0T ξ u ≤ 1 + stateMass ρ₀ + influxMass μ := by
      linarith [remainingMass_le_stateMass ρ₀ (1 - IccExtend h0T ξ u),
        measureReal_mono (μ := (μ : Measure (Ioc (0 : ℝ) T))) (subset_univ
          {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ u ∧ IccExtend h0T ξ u - IccExtend h0T ξ r < 1}),
        influxMass_def μ]
    exact ⟨hα.vmin_le_apply ρ₀ μ hw₀ hw₁, hα.le_one hw₀⟩
  exact ⟨by
      calc vmin α ρ₀ μ * ((t : ℝ) - s) = ∫ _ in (s : ℝ)..(t : ℝ), vmin α ρ₀ μ := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := intervalIntegral.integral_mono_on hst intervalIntegrable_const (hi s t)
            fun u _ ↦ (hbd u).1,
    by
      calc _ ≤ ∫ _ in (s : ℝ)..(t : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on hst (hi s t) intervalIntegrable_const
              fun u _ ↦ (hbd u).2
        _ = (t : ℝ) - s := by simp⟩

private lemma stateMass_pushforwardState_of_charCurve {T S : ℝ} (h0S : 0 ≤ S)
    {ξ : C(Icc (0 : ℝ) S, ℝ)} (hξ0 : ξ ⟨0, left_mem_Icc.mpr h0S⟩ = 0) (hξ_mono : Monotone ξ)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) S) :
    stateMass (pushforwardState (fun t r x ↦ x + IccExtend h0S ξ t - IccExtend h0S ξ r) ρ₀ μ s) =
      globalLoad ρ₀ μ h0S ξ s := by
  have hx : Measurable fun x₀ : Ico (0 : ℝ) 1 ↦
      (x₀ : ℝ) + IccExtend h0S ξ s - IccExtend h0S ξ 0 :=
    ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable
  have hsm : Measurable fun r : Ioc (0 : ℝ) T ↦
      (0 : ℝ) + IccExtend h0S ξ s - IccExtend h0S ξ (r : ℝ) :=
    (continuous_const.sub ((ξ.IccExtend h0S).continuous.comp continuous_subtype_val)).measurable
  rw [stateMass_def, pushforwardState_apply_real hx.aemeasurable hsm.aemeasurable
    MeasurableSet.univ, globalLoad, remainingMass_def]
  have h0e : IccExtend h0S ξ 0 = 0 := by rw [IccExtend_of_mem h0S ξ (left_mem_Icc.mpr h0S), hξ0]
  have hs_nn : 0 ≤ IccExtend h0S ξ s := by
    rw [IccExtend_of_mem h0S ξ hs]
    linarith [hξ_mono (show (⟨0, left_mem_Icc.mpr h0S⟩ : Icc (0 : ℝ) S) ≤ ⟨s, hs⟩ from hs.1), hξ0]
  congr 1
  · congr 1; ext x₀
    simp only [mem_ofPred_eq, mem_image, mem_univ, true_and, Subtype.exists, mem_Ico, h0e, sub_zero]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ by linarith [ha.2],
      fun h ↦ ⟨(x₀ : ℝ) + IccExtend h0S ξ s, ⟨by linarith [x₀.2.1], by linarith⟩, rfl⟩⟩
  · congr 1; ext r
    simp only [mem_ofPred_eq, zero_add, mem_image, mem_univ, true_and, Subtype.exists, mem_Ico]
    refine and_congr_right fun hrs ↦ ⟨fun ⟨a, ha, heq⟩ ↦ by linarith [ha.2], fun h ↦ ?_⟩
    have hrS : (r : ℝ) ∈ Icc (0 : ℝ) S := ⟨r.2.1.le, hrs.trans hs.2⟩
    have hmr : IccExtend h0S ξ (r : ℝ) ≤ IccExtend h0S ξ s := by
      rw [IccExtend_of_mem h0S ξ hs, IccExtend_of_mem h0S ξ hrS]
      exact hξ_mono (show (⟨r.1, hrS⟩ : Icc (0 : ℝ) S) ≤ ⟨s, hs⟩ from hrs)
    exact ⟨IccExtend h0S ξ s - IccExtend h0S ξ r, ⟨by linarith, h⟩, rfl⟩

private def glueCurve {S τ : ℝ} (h0S : 0 ≤ S) (h0τ : 0 ≤ τ)
    (ξ : C(Icc (0 : ℝ) S, ℝ)) (ξ_step : C(Icc (0 : ℝ) τ, ℝ))
    (hstep0 : ξ_step ⟨0, left_mem_Icc.mpr h0τ⟩ = 0) : C(Icc (0 : ℝ) (S + τ), ℝ) :=
  ⟨fun t ↦ if (t : ℝ) ≤ S then IccExtend h0S ξ t
      else ξ ⟨S, right_mem_Icc.mpr h0S⟩ + IccExtend h0τ ξ_step ((t : ℝ) - S),
    Continuous.if_le ((ξ.IccExtend h0S).continuous.comp continuous_subtype_val)
      (continuous_const.add ((ξ_step.IccExtend h0τ).continuous.comp
        (continuous_subtype_val.sub continuous_const)))
      continuous_subtype_val continuous_const fun t ht ↦ by
        rw [ht, IccExtend_of_mem h0S ξ (right_mem_Icc.mpr h0S), sub_self,
          IccExtend_of_mem h0τ ξ_step (left_mem_Icc.mpr h0τ), hstep0, add_zero]⟩

private lemma glueCurve_of_le {S τ : ℝ} (h0S : 0 ≤ S) (h0τ : 0 ≤ τ)
    (ξ : C(Icc (0 : ℝ) S, ℝ)) (ξ_step : C(Icc (0 : ℝ) τ, ℝ))
    (hstep0 : ξ_step ⟨0, left_mem_Icc.mpr h0τ⟩ = 0) {t : Icc (0 : ℝ) (S + τ)} (ht : (t : ℝ) ≤ S) :
    glueCurve h0S h0τ ξ ξ_step hstep0 t = ξ ⟨t.1, t.2.1, ht⟩ := by
  change (if (t : ℝ) ≤ S then IccExtend h0S ξ t else _) = _
  rw [ite_eq_left ht, IccExtend_of_mem h0S ξ ⟨t.2.1, ht⟩]

private lemma glueCurve_of_ge {S τ : ℝ} (h0S : 0 ≤ S) (h0τ : 0 ≤ τ)
    (ξ : C(Icc (0 : ℝ) S, ℝ)) (ξ_step : C(Icc (0 : ℝ) τ, ℝ))
    (hstep0 : ξ_step ⟨0, left_mem_Icc.mpr h0τ⟩ = 0) {t : Icc (0 : ℝ) (S + τ)} (ht : S ≤ (t : ℝ)) :
    glueCurve h0S h0τ ξ ξ_step hstep0 t =
      ξ ⟨S, right_mem_Icc.mpr h0S⟩ +
        ξ_step ⟨(t : ℝ) - S, sub_nonneg.mpr ht, by linarith [t.2.2]⟩ := by
  rcases ht.eq_or_lt with heq | hlt
  · rw [glueCurve_of_le h0S h0τ ξ ξ_step hstep0 heq.symm.le,
      show (⟨t.1, t.2.1, heq.symm.le⟩ : Icc (0 : ℝ) S) = ⟨S, right_mem_Icc.mpr h0S⟩ from
        Subtype.ext heq.symm,
      show (⟨(t : ℝ) - S, sub_nonneg.mpr ht, by linarith [t.2.2]⟩ : Icc (0 : ℝ) τ) =
        ⟨0, left_mem_Icc.mpr h0τ⟩ from Subtype.ext (by linarith), hstep0, add_zero]
  · change (if (t : ℝ) ≤ S then _ else _) = _
    rw [ite_eq_right (not_le.mpr hlt),
      IccExtend_of_mem h0τ ξ_step ⟨sub_nonneg.mpr ht, by linarith [t.2.2]⟩]

private lemma glueCurve_sub_bounds {S τ vMin : ℝ} (h0S : 0 ≤ S) (h0τ : 0 ≤ τ)
    {ξ : C(Icc (0 : ℝ) S, ℝ)} {ξ_step : C(Icc (0 : ℝ) τ, ℝ)}
    (hstep0 : ξ_step ⟨0, left_mem_Icc.mpr h0τ⟩ = 0)
    (hξ_sl : ∀ t₁ t₂ : Icc (0 : ℝ) S, (t₁ : ℝ) ≤ t₂ →
      vMin * ((t₂ : ℝ) - t₁) ≤ ξ t₂ - ξ t₁ ∧ ξ t₂ - ξ t₁ ≤ (t₂ : ℝ) - t₁)
    (hstep_sl : ∀ u₁ u₂ : Icc (0 : ℝ) τ, (u₁ : ℝ) ≤ u₂ →
      vMin * ((u₂ : ℝ) - u₁) ≤ ξ_step u₂ - ξ_step u₁ ∧ ξ_step u₂ - ξ_step u₁ ≤ (u₂ : ℝ) - u₁)
    {t₁ t₂ : Icc (0 : ℝ) (S + τ)} (hle : (t₁ : ℝ) ≤ t₂) :
    vMin * ((t₂ : ℝ) - t₁) ≤
        glueCurve h0S h0τ ξ ξ_step hstep0 t₂ - glueCurve h0S h0τ ξ ξ_step hstep0 t₁ ∧
      glueCurve h0S h0τ ξ ξ_step hstep0 t₂ - glueCurve h0S h0τ ξ ξ_step hstep0 t₁ ≤
        (t₂ : ℝ) - t₁ := by
  rcases le_total (t₂ : ℝ) S with h2S | hS2
  · rw [glueCurve_of_le h0S h0τ ξ ξ_step hstep0 (hle.trans h2S),
      glueCurve_of_le h0S h0τ ξ ξ_step hstep0 h2S]
    exact hξ_sl ⟨t₁.1, t₁.2.1, hle.trans h2S⟩ ⟨t₂.1, t₂.2.1, h2S⟩ hle
  · rcases le_total S (t₁ : ℝ) with hS1 | h1S
    · rw [glueCurve_of_ge h0S h0τ ξ ξ_step hstep0 hS1,
        glueCurve_of_ge h0S h0τ ξ ξ_step hstep0 hS2]
      have hb := hstep_sl ⟨(t₁ : ℝ) - S, sub_nonneg.mpr hS1, by linarith [t₁.2.2]⟩
        ⟨(t₂ : ℝ) - S, sub_nonneg.mpr hS2, by linarith [t₂.2.2]⟩ (by linarith)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · rw [glueCurve_of_le h0S h0τ ξ ξ_step hstep0 h1S,
        glueCurve_of_ge h0S h0τ ξ ξ_step hstep0 hS2]
      have hb₁ := hξ_sl ⟨t₁.1, t₁.2.1, h1S⟩ ⟨S, right_mem_Icc.mpr h0S⟩ h1S
      have hb₂ := hstep_sl ⟨0, left_mem_Icc.mpr h0τ⟩
        ⟨(t₂ : ℝ) - S, sub_nonneg.mpr hS2, by linarith [t₂.2.2]⟩ (sub_nonneg.mpr hS2)
      rw [hstep0] at hb₂; exact ⟨by linarith [hb₁.1, hb₂.1], by linarith [hb₁.2, hb₂.2]⟩

private lemma monotone_IccExtend {a b : ℝ} (hab : a ≤ b) {f : C(Icc a b, ℝ)} (hf : Monotone f) :
    Monotone (IccExtend hab f) := fun _ _ hxy ↦ by
  simp only [IccExtend_apply]
  exact hf (Subtype.mk_le_mk.mpr (max_le_max_left a (min_le_min_left b hxy)))

private lemma stateMass_shifted_step_eq {T S' S τ : ℝ} (h0S' : 0 ≤ S') (h0S : 0 ≤ S) (h0τ : 0 ≤ τ)
    (hS_end : S + τ ≤ S') (hS'T : S' ≤ T) {ξ' : C(Icc (0 : ℝ) S', ℝ)}
    (hξ'_mono : Monotone ξ') {ζ : C(Icc (0 : ℝ) τ, ℝ)}
    (hζ_eq : ∀ u : Icc (0 : ℝ) τ,
      ζ u = ξ' ⟨S + (u : ℝ), add_nonneg h0S u.2.1, by linarith [u.2.2]⟩ -
        ξ' ⟨S, h0S, by linarith⟩)
    (hζ_lt1 : ∀ u : Icc (0 : ℝ) τ, ζ u < 1)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) τ) :
    stateMass (pushforwardState (fun t₁ t₂ x ↦ x + IccExtend h0S' ξ' t₁ - IccExtend h0S' ξ' t₂)
        ρ₀ μ (S + v)) =
      remainingMass (pushforwardState
        (fun t₁ t₂ x ↦ x + IccExtend h0S' ξ' t₁ - IccExtend h0S' ξ' t₂) ρ₀ μ S)
        (1 - IccExtend h0τ ζ v) + cumulativeInflux (shiftInflux μ S) v := by
  let X' : ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ x ↦ x + IccExtend h0S' ξ' t₁ - IccExtend h0S' ξ' t₂
  let ρ_S := pushforwardState X' ρ₀ μ S
  have hS_mem : S ∈ Icc (0 : ℝ) S' := ⟨h0S, by linarith⟩
  have hSv_mem : S + v ∈ Icc (0 : ℝ) S' := ⟨add_nonneg h0S hv.1, by linarith [hv.2]⟩
  have hsemi : pushforwardStateFrom X' S (S + v) ρ_S μ = pushforwardState X' ρ₀ μ (S + v) := by
    simpa only [X', ρ_S, pushforwardStateFrom_zero_eq] using pushforwardStateFrom_comp_of_monotone
      (T := T) ((monotone_IccExtend h0S' hξ'_mono).monotoneOn _) le_rfl h0S
      (le_add_of_nonneg_right hv.1) (hSv_mem.2.trans hS'T) ρ₀ μ
  have hshift_pf : pushforwardStateFrom X' S (S + v) ρ_S μ =
      pushforwardState (fun u₁ u₂ x ↦ X' (S + u₁) (S + u₂) x) ρ_S (shiftInflux μ S) v :=
    pushforwardStateFrom_eq_shift (X := X') (r := S) (u := v) (ρ_r := ρ_S) (μ := μ)
      ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable.aemeasurable
      (continuous_const.sub (ξ'.IccExtend h0S').continuous).measurable
  rw [← hsemi, hshift_pf, stateMass_def, pushforwardState_apply_real
    ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable.aemeasurable
    (continuous_const.sub ((ξ'.IccExtend h0S').continuous.comp
      (continuous_const.add continuous_subtype_val))).measurable.aemeasurable MeasurableSet.univ,
    remainingMass_def, cumulativeInflux_def]
  have hdiff_v : IccExtend h0S' ξ' (S + v) - IccExtend h0S' ξ' S = IccExtend h0τ ζ v := by
    rw [IccExtend_of_mem h0S' ξ' hSv_mem, IccExtend_of_mem h0S' ξ' hS_mem,
      IccExtend_of_mem h0τ ζ hv, hζ_eq ⟨v, hv⟩]
  have hζ_v_nn : 0 ≤ IccExtend h0τ ζ v := by
    rw [← hdiff_v, IccExtend_of_mem h0S' ξ' hSv_mem, IccExtend_of_mem h0S' ξ' hS_mem]
    have hle := hξ'_mono (show (⟨S, hS_mem⟩ : Icc (0 : ℝ) S') ≤ ⟨S + v, hSv_mem⟩ from
      le_add_of_nonneg_right hv.1)
    linarith
  congr 1
  · congr 1; ext x₀
    simp only [X', add_zero, mem_ofPred_eq, mem_image, mem_univ, true_and, Subtype.exists, mem_Ico]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ by linarith [ha.2, hdiff_v], fun h ↦
      ⟨(x₀ : ℝ) + IccExtend h0S' ξ' (S + v) - IccExtend h0S' ξ' S,
        ⟨by linarith [x₀.2.1, hdiff_v], by linarith [hdiff_v]⟩, rfl⟩⟩
  · congr 1; ext w
    simp only [X', zero_add, mem_ofPred_eq, mem_image, mem_univ, true_and, Subtype.exists, mem_Ico]
    refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, IccExtend h0S' ξ' (S + v) - IccExtend h0S' ξ' (S + w),
      ⟨?_, ?_⟩, rfl⟩⟩
    · linarith [monotone_IccExtend h0S' hξ'_mono (show S + (w : ℝ) ≤ S + v by linarith)]
    · have hlt1 := hζ_lt1 ⟨v, hv⟩
      rw [← IccExtend_of_mem h0τ ζ hv, ← hdiff_v] at hlt1
      linarith [monotone_IccExtend h0S' hξ'_mono (show S ≤ S + (w : ℝ) by linarith [w.2.1])]

private lemma glueCurve_integral_eq {T S τ L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (h0S : 0 ≤ S) (h0τ : 0 ≤ τ) (hST : S + τ ≤ T)
    {ξ : C(Icc (0 : ℝ) S, ℝ)} {ξ_step : C(Icc (0 : ℝ) τ, ℝ)}
    (hξ0 : ξ ⟨0, left_mem_Icc.mpr h0S⟩ = 0)
    (hξ_sl : ∀ t₁ t₂ : Icc (0 : ℝ) S, (t₁ : ℝ) ≤ t₂ → 0 ≤ ξ t₂ - ξ t₁ ∧ ξ t₂ - ξ t₁ ≤ (t₂ : ℝ) - t₁)
    (hstep0 : ξ_step ⟨0, left_mem_Icc.mpr h0τ⟩ = 0)
    (hstep_sl : ∀ u₁ u₂ : Icc (0 : ℝ) τ, (u₁ : ℝ) ≤ u₂ →
      0 ≤ ξ_step u₂ - ξ_step u₁ ∧ ξ_step u₂ - ξ_step u₁ ≤ (u₂ : ℝ) - u₁)
    (hstep_lt1 : ∀ u : Icc (0 : ℝ) τ, ξ_step u < 1)
    (hξ_int : ∀ t : Icc (0 : ℝ) S, ξ t = ∫ s in (0 : ℝ)..(t : ℝ), α (globalLoad ρ₀ μ h0S ξ s))
    (hstep_int : IsShortTimeCharCurve α
      (pushforwardState (fun t r x ↦ x + IccExtend h0S ξ t - IccExtend h0S ξ r) ρ₀ μ S)
      (shiftInflux μ S) τ h0τ ξ_step) (t : Icc (0 : ℝ) (S + τ)) :
    let h0S' : 0 ≤ S + τ := add_nonneg h0S h0τ
    glueCurve h0S h0τ ξ ξ_step hstep0 t =
      ∫ s in (0 : ℝ)..(t : ℝ), α (globalLoad ρ₀ μ h0S' (glueCurve h0S h0τ ξ ξ_step hstep0) s) := by
  intro h0S'; set ξ' := glueCurve h0S h0τ ξ ξ_step hstep0
  have hξ'_mono : Monotone ξ' := fun t₁ t₂ hle ↦ by
    have hb := (glueCurve_sub_bounds (vMin := 0) h0S h0τ hstep0
      (fun a b h ↦ by simpa only [zero_mul] using hξ_sl a b h)
      (fun a b h ↦ by simpa only [zero_mul] using hstep_sl a b h) hle).1
    linarith
  have hξ'_zero : ξ' ⟨0, left_mem_Icc.mpr h0S'⟩ = 0 := by
    rw [glueCurve_of_le h0S h0τ ξ ξ_step hstep0 h0S]; exact hξ0
  have hIcc_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) S) : IccExtend h0S' ξ' s = IccExtend h0S ξ s := by
    rw [IccExtend_of_mem h0S' ξ' ⟨hs.1, hs.2.trans (le_add_of_nonneg_right h0τ)⟩,
      glueCurve_of_le h0S h0τ ξ ξ_step hstep0 hs.2, IccExtend_of_mem h0S ξ hs]
  have hpart1 (t₀ : Icc (0 : ℝ) S) :
      ξ t₀ = ∫ s in (0 : ℝ)..(t₀ : ℝ), α (globalLoad ρ₀ μ h0S' ξ' s) := by
    rw [hξ_int t₀]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t₀.2.1] at hs
    have hsS : s ∈ Icc (0 : ℝ) S := ⟨hs.1, hs.2.trans t₀.2.2⟩
    dsimp only [globalLoad]; rw [hIcc_le hsS]; congr 3; ext r; simp only [mem_ofPred_eq]
    exact and_congr_right fun hrs ↦ by rw [hIcc_le ⟨r.2.1.le, hrs.trans hsS.2⟩]
  rcases le_total (t : ℝ) S with htS | hSt
  · rw [glueCurve_of_le h0S h0τ ξ ξ_step hstep0 htS]; exact hpart1 ⟨t.1, t.2.1, htS⟩
  · let ρ_S := pushforwardState (fun t₁ t₂ x ↦ x + IccExtend h0S ξ t₁ - IccExtend h0S ξ t₂) ρ₀ μ S
    have hρS_eq : ρ_S = pushforwardState
        (fun t₁ t₂ x ↦ x + IccExtend h0S' ξ' t₁ - IccExtend h0S' ξ' t₂) ρ₀ μ S :=
      pushforwardState_congr
        (fun x₀ ↦ by rw [hIcc_le (right_mem_Icc.mpr h0S), hIcc_le (left_mem_Icc.mpr h0S)])
        (fun r hr ↦ by rw [hIcc_le (right_mem_Icc.mpr h0S), hIcc_le ⟨r.2.1.le, hr⟩])
    let u : Icc (0 : ℝ) τ := ⟨(t : ℝ) - S, sub_nonneg.mpr hSt, by linarith [t.2.2]⟩
    rw [glueCurve_of_ge h0S h0τ ξ ξ_step hstep0 hSt, hpart1 ⟨S, right_mem_Icc.mpr h0S⟩, hstep_int u]
    have hshift_int := intervalIntegral.integral_comp_sub_right
      (f := fun v ↦ α (remainingMass ρ_S (1 - IccExtend h0τ ξ_step v) +
        cumulativeInflux (shiftInflux μ S) v)) (a := S) (b := (t : ℝ)) S
    rw [sub_self] at hshift_int; rw [← hshift_int]
    have hcongr_step : ∫ s in S..(t : ℝ), α (remainingMass ρ_S (1 - IccExtend h0τ ξ_step (s - S)) +
          cumulativeInflux (shiftInflux μ S) (s - S)) =
        ∫ s in S..(t : ℝ), α (globalLoad ρ₀ μ h0S' ξ' s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hSt] at hs
      have hζ_eq (w : Icc (0 : ℝ) τ) : ξ_step w =
          ξ' ⟨S + (w : ℝ), add_nonneg h0S w.2.1, by linarith [w.2.2]⟩ -
            ξ' ⟨S, h0S, le_add_of_nonneg_right h0τ⟩ := by
        rw [glueCurve_of_ge h0S h0τ ξ ξ_step hstep0 (le_add_of_nonneg_right w.2.1),
          glueCurve_of_le h0S h0τ ξ ξ_step hstep0 le_rfl,
          show (⟨S + (w : ℝ) - S, sub_nonneg.mpr (le_add_of_nonneg_right w.2.1),
            by linarith [w.2.2]⟩ : Icc (0 : ℝ) τ) = w from Subtype.ext (by ring)]; ring
      have hsm := stateMass_shifted_step_eq h0S' h0S h0τ le_rfl hST hξ'_mono hζ_eq hstep_lt1
        ρ₀ μ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, t.2.2]⟩
      rw [add_sub_cancel, stateMass_pushforwardState_of_charCurve h0S' hξ'_zero hξ'_mono ρ₀ μ
        ⟨h0S.trans hs.1, hs.2.trans t.2.2⟩, ← hρS_eq] at hsm
      exact congrArg α hsm.symm
    rw [hcongr_step, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_globalCharIntegrand hα.continuousOn ρ₀ μ h0S' ξ' 0 S)
      (intervalIntegrable_globalCharIntegrand hα.continuousOn ρ₀ μ h0S' ξ' S t)]

private lemma measureReal_iUnion_le {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] {S : ℕ → Set X} (hmono : Monotone S) {ε : ℝ}
    (h : ∀ n, m.real (S n) ≤ ε) : m.real (⋃ n, S n) ≤ ε :=
  le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top m _)).comp
    (tendsto_measure_iUnion_atTop hmono)) h

private lemma exists_nat_div_add_two_lt {Δ d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, Δ / ((n : ℝ) + 2) < d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Δ / d)
  exact ⟨n, (div_lt_iff₀ (by positivity)).mpr <| by
    simpa [mul_comm] using (div_lt_iff₀ hd).mp (by linarith : Δ / d < (n : ℝ) + 2)⟩

private lemma diffusePart_Ico_le_of_stepBound {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {Δ t₀₀ ε c : ℝ} (h0Δ : 0 < Δ) (hΔ : Δ ≤ t₀₀)
    (hmod : ∀ u v : ℝ, u ≤ v → v - u < t₀₀ →
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | (x : ℝ) ∈ Icc u v} < ε) :
    (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | (x : ℝ) ∈ Ico (c - Δ) c} ≤ ε := by
  let S (n : ℕ) : Set (Ico (0 : ℝ) 1) := {x | (x : ℝ) ∈ Icc (c - Δ) (c - Δ / ((n : ℝ) + 2))}
  have hmono : Monotone S := fun i j hij _ hx ↦ ⟨hx.1, hx.2.trans <| by
    have hij' : ((i : ℝ) + 2) ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    linarith [div_le_div_of_nonneg_left h0Δ.le (by positivity) hij']⟩
  have hiU : (⋃ n : ℕ, S n) = {x : Ico (0 : ℝ) 1 | (x : ℝ) ∈ Ico (c - Δ) c} := by
    ext x; simp only [S, mem_iUnion, mem_ofPred_eq, mem_Icc, mem_Ico]
    exact ⟨fun ⟨n, hx₁, hx₂⟩ ↦ ⟨hx₁, by linarith [div_pos h0Δ (by positivity : (0 : ℝ) < n + 2)]⟩,
      fun ⟨hx₁, hx₂⟩ ↦ let ⟨n, hn⟩ := exists_nat_div_add_two_lt (Δ := Δ) (sub_pos.mpr hx₂)
        ⟨n, hx₁, by linarith⟩⟩
  rw [← hiU]
  exact measureReal_iUnion_le hmono fun n ↦ (hmod _ _
    (by linarith [div_le_self h0Δ.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)])
    (by linarith [div_pos h0Δ (by positivity : (0 : ℝ) < (n : ℝ) + 2)])).le

private lemma diffusePart_preimage_le_of_stepBound {T S vMin Δ t₀₀ ε : ℝ}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} (h0S : 0 ≤ S) (hv : 0 < vMin) (h0Δ : 0 < Δ)
    (hΔ : Δ ≤ t₀₀) (hε : 0 < ε) {ξ : C(Icc (0 : ℝ) S, ℝ)}
    (hξ_lb : ∀ t₁ t₂ : Icc (0 : ℝ) S, (t₁ : ℝ) ≤ t₂ → vMin * ((t₂ : ℝ) - t₁) ≤ ξ t₂ - ξ t₁)
    (hmod : ∀ u v : ℝ, u ≤ v → v - u < t₀₀ / vMin →
      (μ : Measure (Ioc (0 : ℝ) T)).diffusePart.real {r | (r : ℝ) ∈ Icc u v} < ε) :
    (μ : Measure (Ioc (0 : ℝ) T)).diffusePart.real
      {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ S ∧
        1 - Δ ≤ ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r ∧
        ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r < 1} ≤ ε := by
  let ξS := ξ ⟨S, right_mem_Icc.mpr h0S⟩
  let E (n : ℕ) : Set (Ioc (0 : ℝ) T) := {r | (r : ℝ) ≤ S ∧
    1 - Δ ≤ ξS - IccExtend h0S ξ r ∧ ξS - IccExtend h0S ξ r ≤ 1 - Δ / ((n : ℝ) + 2)}
  have hmono : Monotone E := fun i j hij _ hr ↦ ⟨hr.1, hr.2.1, hr.2.2.trans <| by
    have hij' : ((i : ℝ) + 2) ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    linarith [div_le_div_of_nonneg_left h0Δ.le (by positivity) hij']⟩
  have hiU : (⋃ n : ℕ, E n) = {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ S ∧
      1 - Δ ≤ ξS - IccExtend h0S ξ r ∧ ξS - IccExtend h0S ξ r < 1} := by
    ext r; simp only [E, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨n, h1, h2, h3⟩ ↦ ⟨h1, h2,
        by linarith [div_pos h0Δ (by positivity : (0 : ℝ) < n + 2)]⟩,
      fun ⟨h1, h2, h3⟩ ↦ let ⟨n, hn⟩ := exists_nat_div_add_two_lt (Δ := Δ) (sub_pos.mpr h3)
        ⟨n, h1, h2, by linarith⟩⟩
  rw [← hiU]
  refine measureReal_iUnion_le hmono fun n ↦ ?_
  rcases (E n).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
  · rw [hemp, measureReal_empty]; exact hε.le
  · let a := sInf (Subtype.val '' E n); let b := sSup (Subtype.val '' E n)
    have hne : (Subtype.val '' E n).Nonempty := ⟨r₀.1, r₀, hr₀, rfl⟩
    have hlo : BddBelow (Subtype.val '' E n) := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact r.2.1.le⟩
    have hhi : BddAbove (Subtype.val '' E n) := ⟨S, by rintro _ ⟨r, hr, rfl⟩; exact hr.1⟩
    have hgap : b - a ≤ (Δ - Δ / ((n : ℝ) + 2)) / vMin := by
      suffices b ≤ a + (Δ - Δ / ((n : ℝ) + 2)) / vMin by linarith
      refine csSup_le hne fun _ ⟨r₂, hr₂, hr₂eq⟩ ↦ by
        subst hr₂eq; suffices (r₂ : ℝ) - (Δ - Δ / ((n : ℝ) + 2)) / vMin ≤ a by linarith
        refine le_csInf hne fun _ ⟨r₁, hr₁, hr₁eq⟩ ↦ by
          subst hr₁eq
          have hnn : 0 ≤ (Δ - Δ / ((n : ℝ) + 2)) / vMin := div_nonneg
            (by linarith [div_le_self h0Δ.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)]) hv.le
          rcases le_total (r₂ : ℝ) (r₁ : ℝ) with h21 | h12
          · linarith
          · have h1S : (r₁ : ℝ) ∈ Icc (0 : ℝ) S := ⟨r₁.2.1.le, hr₁.1⟩
            have h2S : (r₂ : ℝ) ∈ Icc (0 : ℝ) S := ⟨r₂.2.1.le, hr₂.1⟩
            have hdiv : (r₂ : ℝ) - r₁ ≤ (Δ - Δ / ((n : ℝ) + 2)) / vMin :=
              (le_div_iff₀ hv).mpr (by linarith [hξ_lb ⟨r₁.1, h1S⟩ ⟨r₂.1, h2S⟩ h12,
                hr₁.2.2, hr₂.2.1, IccExtend_of_mem h0S ξ h1S, IccExtend_of_mem h0S ξ h2S])
            linarith
    have hsub : E n ⊆ {r : Ioc (0 : ℝ) T | (r : ℝ) ∈ Icc a b} := fun r hr ↦
      ⟨csInf_le hlo ⟨r, hr, rfl⟩, le_csSup hhi ⟨r, hr, rfl⟩⟩
    exact (measureReal_mono hsub).trans
      (hmod a b ((csInf_le hlo ⟨r₀, hr₀, rfl⟩).trans (le_csSup hhi ⟨r₀, hr₀, rfl⟩))
        (hgap.trans_lt <| div_lt_div_of_pos_right
          (by linarith [div_pos h0Δ (by positivity : (0 : ℝ) < n + 2)]) hv)).le

private lemma relocateAtoms_tail_pushforward_le {T S vMin Δ t₀₀ ε : ℝ}
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (A₀ : Finset (Ico (0 : ℝ) 1)) (B₀ : Finset (Ioc (0 : ℝ) T))
    (h0S : 0 ≤ S) (hv : 0 < vMin) (h0Δ : 0 < Δ) (hΔ₁ : Δ < 1) (hΔ : Δ ≤ t₀₀) (hε : 0 < ε)
    {ξ : C(Icc (0 : ℝ) S, ℝ)} (hξ0 : ξ ⟨0, left_mem_Icc.mpr h0S⟩ = 0)
    (hξ_lb : ∀ t₁ t₂ : Icc (0 : ℝ) S, (t₁ : ℝ) ≤ t₂ → vMin * ((t₂ : ℝ) - t₁) ≤ ξ t₂ - ξ t₁)
    (hA₀ : (ρ₀ : Measure (Ico (0 : ℝ) 1)).atomicPart.real (↑A₀ : Set _)ᶜ < ε / 2)
    (hB₀ : (μ : Measure (Ioc (0 : ℝ) T)).atomicPart.real (↑B₀ : Set _)ᶜ < ε / 2)
    (hmod₁ : ∀ u v : ℝ, u ≤ v → v - u < t₀₀ →
      (ρ₀ : Measure (Ico (0 : ℝ) 1)).diffusePart.real {x | (x : ℝ) ∈ Icc u v} < ε / 2)
    (hmod₂ : ∀ u v : ℝ, u ≤ v → v - u < t₀₀ / vMin →
      (μ : Measure (Ioc (0 : ℝ) T)).diffusePart.real {r | (r : ℝ) ∈ Icc u v} < ε / 2)
    (A_S : Finset (Ico (0 : ℝ) 1))
    (hA_img₁ : ∀ x ∈ A₀, (x : ℝ) + ξ ⟨S, right_mem_Icc.mpr h0S⟩ < 1 →
      ∃ y ∈ A_S, (y : ℝ) = (x : ℝ) + ξ ⟨S, right_mem_Icc.mpr h0S⟩)
    (hA_img₂ : ∀ r ∈ B₀, (r : ℝ) ≤ S → ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r < 1 →
      ∃ y ∈ A_S, (y : ℝ) = ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r) :
    (relocateAtoms
      (pushforwardState (fun t r x ↦ x + IccExtend h0S ξ t - IccExtend h0S ξ r) ρ₀ μ S)
      A_S : Measure (Ico (0 : ℝ) 1)).real {y | 1 - Δ ≤ (y : ℝ)} ≤ 2 * ε := by
  let ξS := ξ ⟨S, right_mem_Icc.mpr h0S⟩
  let X_S : ℝ → ℝ → ℝ → ℝ := fun t r x ↦ x + IccExtend h0S ξ t - IccExtend h0S ξ r
  let E : Set (Ico (0 : ℝ) 1) := {y | 1 - Δ ≤ (y : ℝ) ∧ y ∉ A_S}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Ici.preimage measurable_subtype_coe).inter (Finset.measurableSet A_S).compl
  rw [relocateAtoms_tail_eq _ A_S hΔ₁, pushforwardState_apply_real
    ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable.aemeasurable
    (continuous_const.sub ((ξ.IccExtend h0S).continuous.comp
      continuous_subtype_val)).measurable.aemeasurable hE_meas]
  have h0e : IccExtend h0S ξ 0 = 0 := by rw [IccExtend_of_mem h0S ξ (left_mem_Icc.mpr h0S), hξ0]
  have hSe : IccExtend h0S ξ S = ξS := IccExtend_of_mem h0S ξ (right_mem_Icc.mpr h0S)
  let E₁ : Set (Ico (0 : ℝ) 1) := {x₀ | X_S S 0 (x₀ : ℝ) ∈ Subtype.val '' E}
  let E₂ : Set (Ioc (0 : ℝ) T) := {r | (r : ℝ) ≤ S ∧ X_S S (r : ℝ) 0 ∈ Subtype.val '' E}
  have hρ₁ : (ρ₀ : Measure _).real E₁ ≤ ε := by
    rw [show (ρ₀ : Measure _).real E₁ = (ρ₀ : Measure _).atomicPart.real E₁ +
        (ρ₀ : Measure _).diffusePart.real E₁ by
      rw [← measureReal_add_apply, Measure.atomicPart_add_diffusePart]]
    have hnot : E₁ ⊆ (↑A₀ : Set (Ico (0 : ℝ) 1))ᶜ := fun x₀ ⟨y, hyE, hy_eq⟩ hx₀A₀ ↦ by
      have hval : (y : ℝ) = (x₀ : ℝ) + ξS := by
        simpa [X_S, ξS, h0e, hSe, hξ0, sub_zero] using hy_eq
      obtain ⟨y', hy'A, hy'_val⟩ := hA_img₁ x₀ hx₀A₀ (by linarith [y.2.2])
      exact hyE.2 (Subtype.ext (hval.trans hy'_val.symm) ▸ hy'A)
    have hIco : E₁ ⊆ {x₀ : Ico (0 : ℝ) 1 | (x₀ : ℝ) ∈ Ico (1 - ξS - Δ) (1 - ξS)} := by
      rintro x₀ ⟨y, hyE, hy_eq⟩
      have hval : (y : ℝ) = (x₀ : ℝ) + ξS := by
        simpa [X_S, ξS, h0e, hSe, hξ0, sub_zero] using hy_eq
      exact ⟨by linarith [hyE.1], by linarith [y.2.2]⟩
    linarith [(measureReal_mono hnot).trans hA₀.le,
      (measureReal_mono hIco).trans (diffusePart_Ico_le_of_stepBound h0Δ hΔ hmod₁)]
  have hμ₂ : (μ : Measure _).real E₂ ≤ ε := by
    rw [show (μ : Measure _).real E₂ = (μ : Measure _).atomicPart.real E₂ +
        (μ : Measure _).diffusePart.real E₂ by
      rw [← measureReal_add_apply, Measure.atomicPart_add_diffusePart]]
    have hnot : E₂ ⊆ (↑B₀ : Set (Ioc (0 : ℝ) T))ᶜ := by
      rintro r ⟨hrS, y, hyE, hy_eq⟩ hrB₀
      have hval : (y : ℝ) = ξS - IccExtend h0S ξ r := by
        simpa [X_S, ξS, hSe, zero_add] using hy_eq
      obtain ⟨y', hy'A, hy'_val⟩ := hA_img₂ r hrB₀ hrS (by linarith [y.2.2])
      exact hyE.2 (Subtype.ext (hval.trans hy'_val.symm) ▸ hy'A)
    have hpre : E₂ ⊆ {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ S ∧ 1 - Δ ≤ ξS - IccExtend h0S ξ r ∧
        ξS - IccExtend h0S ξ r < 1} := by
      rintro r ⟨hrS, y, hyE, hy_eq⟩
      have hval : (y : ℝ) = ξS - IccExtend h0S ξ r := by
        simpa [X_S, ξS, hSe, zero_add] using hy_eq
      exact ⟨hrS, by linarith [hyE.1], by linarith [y.2.2]⟩
    linarith [(measureReal_mono hnot).trans hB₀.le, (measureReal_mono hpre).trans
      (diffusePart_preimage_le_of_stepBound h0S hv h0Δ hΔ (half_pos hε) hξ_lb hmod₂)]
  linarith

private lemma globalPot_lt {T t₀₀ S τ : ℝ} (A₀ : Finset (Ico (0 : ℝ) 1))
    (B₀ : Finset (Ioc (0 : ℝ) T)) (ht₀₀ : 0 < t₀₀) (h0S : 0 ≤ S) (h0τ : 0 < τ)
    (hS'lt : S + τ < T) {ξ : C(Icc (0 : ℝ) S, ℝ)} {ξ_step : C(Icc (0 : ℝ) τ, ℝ)}
    (hstep0 : ξ_step ⟨0, left_mem_Icc.mpr h0τ.le⟩ = 0)
    (hstep_pos : 0 < ξ_step ⟨τ, right_mem_Icc.mpr h0τ.le⟩)
    (hdich : τ = min t₀₀ (T - S) ∨
      (∃ x ∈ A₀, (x : ℝ) + ξ ⟨S, right_mem_Icc.mpr h0S⟩ < 1 ∧
        (x : ℝ) + ξ ⟨S, right_mem_Icc.mpr h0S⟩ + ξ_step ⟨τ, right_mem_Icc.mpr h0τ.le⟩ = 1) ∨
      (∃ r ∈ B₀, (r : ℝ) ≤ S ∧ ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r < 1 ∧
        ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r +
          ξ_step ⟨τ, right_mem_Icc.mpr h0τ.le⟩ = 1)) :
    let h0S' : 0 ≤ S + τ := add_nonneg h0S h0τ.le
    let ξ' := glueCurve h0S h0τ.le ξ ξ_step hstep0
    Nat.ceil ((T - (S + τ)) / t₀₀) +
        (A₀.filter fun x : Ico (0 : ℝ) 1 ↦ (x : ℝ) + ξ' ⟨S + τ, right_mem_Icc.mpr h0S'⟩ < 1).card +
        (B₀.filter fun r : Ioc (0 : ℝ) T ↦
          ¬ ((r : ℝ) ≤ S + τ ∧ 1 ≤ ξ' ⟨S + τ, right_mem_Icc.mpr h0S'⟩ - IccExtend h0S' ξ' r)).card <
      Nat.ceil ((T - S) / t₀₀) +
        (A₀.filter fun x : Ico (0 : ℝ) 1 ↦ (x : ℝ) + ξ ⟨S, right_mem_Icc.mpr h0S⟩ < 1).card +
        (B₀.filter fun r : Ioc (0 : ℝ) T ↦
          ¬ ((r : ℝ) ≤ S ∧ 1 ≤ ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r)).card := by
  classical
  intro h0S' ξ'
  let ξS := ξ ⟨S, right_mem_Icc.mpr h0S⟩
  have hξ'end : ξ' ⟨S + τ, right_mem_Icc.mpr h0S'⟩ = ξS + ξ_step ⟨τ, right_mem_Icc.mpr h0τ.le⟩ := by
    rw [glueCurve_of_ge h0S h0τ.le ξ ξ_step hstep0 (le_add_of_nonneg_right h0τ.le)]
    congr 1; exact congrArg ξ_step (Subtype.ext (by ring))
  have hIcc_r {r : Ioc (0 : ℝ) T} (hrS : (r : ℝ) ≤ S) : IccExtend h0S' ξ' r = IccExtend h0S ξ r :=
    (IccExtend_of_mem h0S' ξ' ⟨r.2.1.le, by linarith⟩).trans <|
      (glueCurve_of_le h0S h0τ.le ξ ξ_step hstep0 hrS).trans
        (IccExtend_of_mem h0S ξ ⟨r.2.1.le, hrS⟩).symm
  let aA (R : ℝ) (h0R : 0 ≤ R) (η : C(Icc (0 : ℝ) R, ℝ)) :=
    A₀.filter fun x : Ico (0 : ℝ) 1 ↦ (x : ℝ) + η ⟨R, right_mem_Icc.mpr h0R⟩ < 1
  let aB (R : ℝ) (h0R : 0 ≤ R) (η : C(Icc (0 : ℝ) R, ℝ)) :=
    B₀.filter fun r : Ioc (0 : ℝ) T ↦
      ¬ ((r : ℝ) ≤ R ∧ 1 ≤ η ⟨R, right_mem_Icc.mpr h0R⟩ - IccExtend h0R η r)
  have hc_le := Nat.ceil_mono (div_le_div_of_nonneg_right (a := T - (S + τ)) (b := T - S)
    (by linarith) ht₀₀.le)
  have hA_sub : aA (S + τ) h0S' ξ' ⊆ aA S h0S ξ := fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      by linarith [(Finset.mem_filter.mp hx).2, hξ'end]⟩
  have hB_sub : aB (S + τ) h0S' ξ' ⊆ aB S h0S ξ := fun r hr ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, fun ⟨hrS, hge⟩ ↦
      (Finset.mem_filter.mp hr).2 ⟨by linarith, by linarith [hξ'end, hIcc_r hrS]⟩⟩
  have hA_le := Finset.card_le_card hA_sub; have hB_le := Finset.card_le_card hB_sub
  change Nat.ceil ((T - (S + τ)) / t₀₀) + (aA (S + τ) h0S' ξ').card + (aB (S + τ) h0S' ξ').card <
    Nat.ceil ((T - S) / t₀₀) + (aA S h0S ξ).card + (aB S h0S ξ).card
  rcases hdich with hτ_eq | ⟨x, hxA, hxlt, hxhit⟩ | ⟨r, hrB, hrS, hrlt, hrhit⟩
  · have hmin_eq : min t₀₀ (T - S) = t₀₀ := min_eq_left <| by
      by_contra! hlt; linarith [min_eq_right hlt.le, hS'lt, hτ_eq]
    have hceil_lt : Nat.ceil ((T - (S + τ)) / t₀₀) < Nat.ceil ((T - S) / t₀₀) := by
      have h1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hS'lt.le) ht₀₀.le)
      have h2 : (T - (S + τ)) / t₀₀ + 1 = (T - S) / t₀₀ := by
        have hne : t₀₀ ≠ 0 := ht₀₀.ne'; field_simp; linarith [hτ_eq, hmin_eq]
      exact_mod_cast (h1.trans_le (h2.symm ▸ Nat.le_ceil ((T - S) / t₀₀)) :
        (Nat.ceil ((T - (S + τ)) / t₀₀) : ℝ) < (Nat.ceil ((T - S) / t₀₀) : ℝ))
    omega
  · have hA_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hA_sub, fun h ↦ by
        have hm : x ∈ aA (S + τ) h0S' ξ' := h ▸ Finset.mem_filter.mpr ⟨hxA, hxlt⟩
        linarith [(Finset.mem_filter.mp hm).2, hξ'end]⟩)
    omega
  · have hB_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hB_sub, fun h ↦ by
        have hm : r ∈ aB (S + τ) h0S' ξ' :=
          h ▸ Finset.mem_filter.mpr ⟨hrB, fun z ↦ by linarith [z.2]⟩
        exact (Finset.mem_filter.mp hm).2 ⟨by linarith, by linarith [hξ'end, hIcc_r hrS]⟩⟩)
    omega

private lemma exists_isGlobalCharCurve {T L : ℝ} {α : ℝ → ℝ} (h0T : 0 ≤ T)
    (hα : IsVelocityLaw α L) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∃ ξ : C(Icc (0 : ℝ) T, ℝ), IsGlobalCharCurve α T ρ₀ μ h0T ξ := by
  classical
  rcases h0T.eq_or_lt with rfl | hT
  · exact ⟨0, fun t ↦ by simp [le_antisymm t.2.2 t.2.1]⟩
  set vMin := vmin α ρ₀ μ; have hv : 0 < vMin := hα.vmin_pos ρ₀ μ
  have hL : 0 < L := hα.pos_lip
  set ε := vMin / (4 * L); have hε : 0 < ε := div_pos hv (by positivity)
  obtain ⟨t₀₀, ht₀₀, _, hmod₁, hmod₂⟩ := exists_stepBound_diffusePart hT hv (half_pos hε) ρ₀ μ
  obtain ⟨A₀, _, hA₀⟩ :=
    exists_finset_atomicPart_compl_lt (ρ₀ : Measure (Ico (0 : ℝ) 1)) (half_pos hε)
  obtain ⟨B₀, _, hB₀⟩ :=
    exists_finset_atomicPart_compl_lt (μ : Measure (Ioc (0 : ℝ) T)) (half_pos hε)
  let pot (S : ℝ) (h0S : 0 ≤ S) (ξ : C(Icc (0 : ℝ) S, ℝ)) : ℕ :=
    Nat.ceil ((T - S) / t₀₀) +
      (A₀.filter fun x : Ico (0 : ℝ) 1 ↦ (x : ℝ) + ξ ⟨S, right_mem_Icc.mpr h0S⟩ < 1).card +
      (B₀.filter fun r : Ioc (0 : ℝ) T ↦
        ¬ ((r : ℝ) ≤ S ∧ 1 ≤ ξ ⟨S, right_mem_Icc.mpr h0S⟩ - IccExtend h0S ξ r)).card
  have hstep : ∀ n : ℕ, ∀ (S : ℝ) (h0S : 0 ≤ S) (hST : S ≤ T) (ξ : C(Icc (0 : ℝ) S, ℝ)),
      pot S h0S ξ = n → ξ ⟨0, left_mem_Icc.mpr h0S⟩ = 0 →
      (∀ t₁ t₂ : Icc (0 : ℝ) S, (t₁ : ℝ) ≤ t₂ →
        vMin * ((t₂ : ℝ) - t₁) ≤ ξ t₂ - ξ t₁ ∧ ξ t₂ - ξ t₁ ≤ (t₂ : ℝ) - t₁) →
      (∀ t : Icc (0 : ℝ) S, ξ t = ∫ s in (0 : ℝ)..(t : ℝ), α (globalLoad ρ₀ μ h0S ξ s)) →
      ∃ ξT : C(Icc (0 : ℝ) T, ℝ), IsGlobalCharCurve α T ρ₀ μ h0T ξT := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S h0S hST ξ hpot hξ0 hξ_sl hξ_int
      rcases hST.eq_or_lt with rfl | hS_lt_T
      · exact ⟨ξ, hξ_int⟩
      have hξ_mono : Monotone ξ := fun t₁ t₂ hle ↦ by
        have hb := (hξ_sl t₁ t₂ hle).1; nlinarith [show (t₁ : ℝ) ≤ t₂ from hle]
      let ξS := ξ ⟨S, right_mem_Icc.mpr h0S⟩
      have hξS_nn : 0 ≤ ξS := by
        have h := hξ_mono (show (⟨0, left_mem_Icc.mpr h0S⟩ : Icc (0 : ℝ) S) ≤
          ⟨S, right_mem_Icc.mpr h0S⟩ from h0S)
        linarith [hξ0]
      let Δ := min t₀₀ (T - S)
      have h0Δ : 0 < Δ := lt_min ht₀₀.1 (sub_pos.mpr hS_lt_T)
      have hΔ₁ : Δ < 1 := lt_of_le_of_lt (min_le_left _ _) ht₀₀.2
      let ρ_S := pushforwardState (fun t r x ↦ x + IccExtend h0S ξ t - IccExtend h0S ξ r) ρ₀ μ S
      have hmass_le :
          stateMass ρ_S + influxMass (shiftInflux μ S) ≤ stateMass ρ₀ + influxMass μ := by
        rw [stateMass_pushforwardState_of_charCurve h0S hξ0 hξ_mono ρ₀ μ (right_mem_Icc.mpr h0S),
          globalLoad, influxMass_shiftInflux, cumulativeInflux_def]
        linarith [remainingMass_le_stateMass ρ₀ (1 - IccExtend h0S ξ S),
          measureReal_mono (μ := (μ : Measure _))
            (show {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ S ∧ IccExtend h0S ξ S - IccExtend h0S ξ r < 1} ⊆
              {r | (r : ℝ) ≤ S} from fun _ hr ↦ hr.1)]
      have hvMin' : vMin ≤ α (1 + stateMass ρ_S + influxMass (shiftInflux μ S)) :=
        hα.vmin_le_apply ρ₀ μ
          (by linarith [stateMass_nonneg ρ_S, influxMass_nonneg (shiftInflux μ S)]) (by linarith)
      let A_S₁ : Finset (Ico (0 : ℝ) 1) :=
        (A₀.filter fun x : Ico (0 : ℝ) 1 ↦ (x : ℝ) + ξS < 1).attach.image fun ⟨x, hx⟩ ↦
          ⟨(x : ℝ) + ξS, ⟨by linarith [x.2.1], (Finset.mem_filter.mp hx).2⟩⟩
      let A_S₂ : Finset (Ico (0 : ℝ) 1) :=
        (B₀.filter fun r : Ioc (0 : ℝ) T ↦ (r : ℝ) ≤ S ∧ ξS - IccExtend h0S ξ r < 1).attach.image
          fun ⟨r, hr⟩ ↦ ⟨ξS - IccExtend h0S ξ r, ⟨by
            have hrS := (Finset.mem_filter.mp hr).2.1
            have hlb := (hξ_sl ⟨r.1, r.2.1.le, hrS⟩ ⟨S, right_mem_Icc.mpr h0S⟩ hrS).1
            rw [IccExtend_of_mem h0S ξ ⟨r.2.1.le, hrS⟩]; nlinarith [r.2.1],
            (Finset.mem_filter.mp hr).2.2⟩⟩
      have htail : (relocateAtoms ρ_S (A_S₁ ∪ A_S₂) : Measure (Ico (0 : ℝ) 1)).real
          {y | 1 - Δ ≤ (y : ℝ)} ≤ vMin / (2 * L) :=
        (relocateAtoms_tail_pushforward_le ρ₀ μ A₀ B₀ h0S hv h0Δ hΔ₁ (min_le_left _ _) hε hξ0
          (fun t₁ t₂ h ↦ (hξ_sl t₁ t₂ h).1) hA₀ hB₀ hmod₁ hmod₂ (A_S₁ ∪ A_S₂)
          (fun x hxA₀ hxlt ↦ ⟨⟨(x : ℝ) + ξS, ⟨by linarith [x.2.1], hxlt⟩⟩,
            Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨⟨x, Finset.mem_filter.mpr ⟨hxA₀, hxlt⟩⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩)
          (fun r hrB₀ hrS hrlt ↦ ⟨⟨ξS - IccExtend h0S ξ r, ⟨by
              have hlb := (hξ_sl ⟨r.1, r.2.1.le, hrS⟩ ⟨S, right_mem_Icc.mpr h0S⟩ hrS).1
              rw [IccExtend_of_mem h0S ξ ⟨r.2.1.le, hrS⟩]; nlinarith [r.2.1], hrlt⟩⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨⟨r, Finset.mem_filter.mpr ⟨hrB₀, hrS, hrlt⟩⟩, Finset.mem_attach _ _, rfl⟩),
            rfl⟩)).trans_eq (by dsimp only [ε]; ring)
      obtain ⟨τ, hτ, ξ_step, hstep_om, hstep_Ico, hstep_int, hdich, _⟩ :=
        existsUnique_shortTime_step hα ρ_S (shiftInflux μ S) (A_S₁ ∪ A_S₂) hv hvMin' h0Δ hΔ₁ htail
      have hstep0 : ξ_step ⟨0, left_mem_Icc.mpr hτ.1.le⟩ = 0 :=
        (mem_omegaCurveSet_iff.mp hstep_om).2.1 hτ.1.le
      have hstep_sl :=
        ((mem_omegaCurveSet_iff_sub_bounds hv.le hτ.1.le (hτ.2.trans hΔ₁.le)).mp hstep_om).2
      have h0S' : 0 ≤ S + τ := add_nonneg h0S hτ.1.le
      have hS'T : S + τ ≤ T := by linarith [hτ.2, min_le_right t₀₀ (T - S)]
      let ξ' := glueCurve h0S hτ.1.le ξ ξ_step hstep0
      have hξ'_int := fun t ↦ glueCurve_integral_eq hα ρ₀ μ h0S hτ.1.le hS'T hξ0
        (fun a b h ↦ ⟨by have := (hξ_sl a b h).1; nlinarith, (hξ_sl a b h).2⟩) hstep0
        (fun a b h ↦ ⟨by have := (hstep_sl a b h).1; nlinarith, (hstep_sl a b h).2⟩)
        (fun u ↦ (hstep_Ico u).2) hξ_int hstep_int t
      rcases hS'T.eq_or_lt with hS'eq | hS'lt
      · refine ⟨ξ'.comp ⟨fun t ↦ ⟨t.1, t.2.1, hS'eq ▸ t.2.2⟩, continuous_subtype_val.subtype_mk _⟩,
          fun t ↦ ?_⟩; subst hS'eq; exact hξ'_int t
      have hstep_pos : 0 < ξ_step ⟨τ, right_mem_Icc.mpr hτ.1.le⟩ := by
        have hb := (hstep_sl ⟨0, left_mem_Icc.mpr hτ.1.le⟩ ⟨τ, right_mem_Icc.mpr hτ.1.le⟩ hτ.1.le).1
        rw [hstep0] at hb; nlinarith [hτ.1]
      have hdich' : τ = min t₀₀ (T - S) ∨
          (∃ x ∈ A₀, (x : ℝ) + ξS < 1 ∧ (x : ℝ) + ξS + ξ_step ⟨τ, right_mem_Icc.mpr hτ.1.le⟩ = 1) ∨
          (∃ r ∈ B₀, (r : ℝ) ≤ S ∧ ξS - IccExtend h0S ξ r < 1 ∧
            ξS - IccExtend h0S ξ r + ξ_step ⟨τ, right_mem_Icc.mpr hτ.1.le⟩ = 1) := by
        rcases hdich with rfl | ⟨_, y, hyA, _, hy_hit⟩
        · exact Or.inl rfl
        · rcases Finset.mem_union.mp hyA with hy1 | hy2
          · rcases Finset.mem_image.mp hy1 with ⟨⟨x, hx⟩, _, hy_eq⟩
            rcases Finset.mem_filter.mp hx with ⟨hxA, hxlt⟩
            exact Or.inr (Or.inl ⟨x, hxA, hxlt, by linarith [congrArg Subtype.val hy_eq]⟩)
          · rcases Finset.mem_image.mp hy2 with ⟨⟨r, hr⟩, _, hy_eq⟩
            rcases Finset.mem_filter.mp hr with ⟨hrB, hrS, hrlt⟩
            exact Or.inr (Or.inr ⟨r, hrB, hrS, hrlt, by linarith [congrArg Subtype.val hy_eq]⟩)
      exact ih (pot (S + τ) h0S' ξ')
        (hpot ▸ globalPot_lt A₀ B₀ ht₀₀.1 h0S hτ.1 hS'lt hstep0 hstep_pos hdich')
        (S + τ) h0S' hS'T ξ' rfl
        (by rw [glueCurve_of_le h0S hτ.1.le ξ ξ_step hstep0 h0S]; exact hξ0)
        (fun t₁ t₂ hle ↦ glueCurve_sub_bounds h0S hτ.1.le hstep0 hξ_sl hstep_sl hle) hξ'_int
  exact hstep (pot 0 le_rfl (0 : C(Icc (0 : ℝ) 0, ℝ))) 0 le_rfl h0T 0 rfl rfl
    (fun t₁ t₂ _ ↦ by simp [le_antisymm t₁.2.2 t₁.2.1, le_antisymm t₂.2.2 t₂.2.1])
    (fun t ↦ by simp [le_antisymm t.2.2 t.2.1])

end GlobalCharCurve

/-! ### 2. Global existence, uniqueness, and semigroup property of Lagrangian solutions -/

section GlobalLagrangian

attribute [local instance] Measure.Subtype.measureSpace

private lemma lipschitzWith_IccExtend_of_le_sub {T : ℝ} (h0T : 0 ≤ T) {ξ : C(Icc (0 : ℝ) T, ℝ)}
    (hsub : ∀ s t : Icc (0 : ℝ) T, (s : ℝ) ≤ t → 0 ≤ ξ t - ξ s ∧ ξ t - ξ s ≤ (t : ℝ) - s) :
    LipschitzWith 1 (IccExtend h0T ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  wlog hle : x ≤ y generalizing x y
  · simpa [dist_comm] using this y x (le_of_not_ge hle)
  let px := projIcc 0 T h0T x; let py := projIcc 0 T h0T y
  have hpxy : (px : ℝ) ≤ py := max_le_max_left 0 (min_le_min_left T hle)
  have hgap : (py : ℝ) - px ≤ y - x := by
    change max 0 (min T y) - max 0 (min T x) ≤ y - x
    have hmin : min T y - min T x ≤ y - x := by
      rcases le_total T x with hx | hx <;> rcases le_total T y with hy | hy
      · rw [min_eq_left hx, min_eq_left hy]; linarith
      · rw [min_eq_left hx, min_eq_right hy]; linarith
      · rw [min_eq_right hx, min_eq_left hy]; linarith
      · rw [min_eq_right hx, min_eq_right hy]
    have hmax : max 0 (min T y) - max 0 (min T x) ≤ min T y - min T x := by
      have hxy' : min T x ≤ min T y := min_le_min_left T hle
      rcases le_total 0 (min T x) with hx | hx <;> rcases le_total 0 (min T y) with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy]; linarith
      · rw [max_eq_left hx, max_eq_right hy]; linarith
      · rw [max_eq_left hx, max_eq_left hy]; linarith
    exact hmax.trans hmin
  obtain ⟨h1, h2⟩ := hsub px py hpxy
  change |ξ px - ξ py| ≤ |x - y|
  rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact h2.trans hgap

private lemma isLagrangianSolution_of_isGlobalCharCurve {T L : ℝ} {α : ℝ → ℝ} (h0T : 0 ≤ T)
    (hα : IsVelocityLaw α L) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {ξ : C(Icc (0 : ℝ) T, ℝ)}
    (hξ : IsGlobalCharCurve α T ρ₀ μ h0T ξ) :
    let X : ℝ → ℝ → ℝ → ℝ := fun t r x₀ ↦ x₀ + IccExtend h0T ξ t - IccExtend h0T ξ r
    let Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1) := fun t ↦ pushforwardState X ρ₀ μ t
    (∀ t ∈ Icc (0 : ℝ) T, totalLoadCurve Φ t = globalLoad ρ₀ μ h0T ξ t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      HasDerivAt (IccExtend h0T ξ) (α (totalLoadCurve Φ t)) t) ∧
    IsSemiflowOf T (fun t _ ↦ α (totalLoadCurve Φ t)) X := by
  intro X Φ
  have hv : 0 < vmin α ρ₀ μ := hα.vmin_pos ρ₀ μ
  have hξ_mono : Monotone ξ := fun s t hst ↦ by
    have hb := (hξ.sub_bounds hα hst).1; nlinarith [show (s : ℝ) ≤ t from hst]
  have hload (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : totalLoadCurve Φ t = globalLoad ρ₀ μ h0T ξ t := by
    rw [totalLoadCurve_of_mem Φ ht]
    exact stateMass_pushforwardState_of_charCurve h0T hξ.apply_zero hξ_mono ρ₀ μ ht
  have hae_deriv : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      HasDerivAt (IccExtend h0T ξ) (α (totalLoadCurve Φ t)) t := by
    have hldt :=
      (intervalIntegrable_globalCharIntegrand hα.continuousOn ρ₀ μ h0T ξ 0 T).ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hldt, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton T)] with t ht hne0 hneT htIcc
    have htIoo : t ∈ Ioo (0 : ℝ) T :=
      ⟨lt_of_le_of_ne htIcc.1 (Ne.symm hne0), lt_of_le_of_ne htIcc.2 hneT⟩
    have hd := ht (uIcc_of_le h0T ▸ htIcc) 0 (uIcc_of_le h0T ▸ left_mem_Icc.mpr h0T)
    rw [hload t htIcc]
    exact hd.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioo_mem_nhds htIoo.1 htIoo.2) fun x hx ↦ by
        rw [IccExtend_of_mem h0T ξ (Ioo_subset_Icc_self hx)]; exact hξ ⟨x, Ioo_subset_Icc_self hx⟩
  have hlip : LipschitzWith 1 (IccExtend h0T ξ) := lipschitzWith_IccExtend_of_le_sub h0T fun s t h ↦
    ⟨by have := (hξ.sub_bounds hα h).1; nlinarith, (hξ.sub_bounds hα h).2⟩
  refine ⟨hload, hae_deriv, fun r _ t ht x₀ hx₀ ↦ by linarith [monotone_IccExtend h0T hξ_mono ht.1],
    fun r hr x₀ _ ↦ ⟨?_, by simp [X], ?_⟩⟩
  · exact (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ ↦ by
      simpa [X, Real.dist_eq, add_sub_assoc] using
        hlip.dist_le_mul t₁ t₂).lipschitzOnWith.absolutelyContinuousOnInterval
  · filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hr.1) le_rfl) hae_deriv]
      with t ht
    exact (by simpa [X] using ((hasDerivAt_const t x₀).add ht).sub_const (IccExtend h0T ξ r) :
      HasDerivAt (fun s ↦ X s r x₀) (α (totalLoadCurve Φ t)) t).hasDerivWithinAt

private lemma lagrangianSolution_charData {T L : ℝ} {α : ℝ → ℝ} (h0T : 0 ≤ T)
    (hα : IsVelocityLaw α L) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} {Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hΦ : IsLagrangianSolution α T ρ₀ μ Φ) :
    ∃ ξ : C(Icc (0 : ℝ) T, ℝ),
      ξ ⟨0, left_mem_Icc.mpr h0T⟩ = 0 ∧
      (∀ s t : Icc (0 : ℝ) T, (s : ℝ) ≤ t → 0 ≤ ξ t - ξ s ∧ ξ t - ξ s ≤ (t : ℝ) - s) ∧
      (∀ r t : Icc (0 : ℝ) T, (r : ℝ) ≤ t →
        ξ t - ξ r = ∫ s in (r : ℝ)..(t : ℝ), α (totalLoadCurve Φ s)) ∧
      (∀ t : Icc (0 : ℝ) T, Φ t = pushforwardState
        (fun t₁ t₂ x ↦ x + IccExtend h0T ξ t₁ - IccExtend h0T ξ t₂) ρ₀ μ t) := by
  rcases hΦ with ⟨X, hX, hpush⟩
  have hAC := hX.absolutelyContinuousOnInterval (left_mem_Icc.mpr h0T) le_rfl
  have hcont : ContinuousOn (fun t ↦ X t 0 0) (Icc (0 : ℝ) T) := by
    simpa [uIcc_of_le h0T] using hAC.continuousOn
  let ξ : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ X t 0 0,
    hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hξ0 : ξ ⟨0, left_mem_Icc.mpr h0T⟩ = 0 := hX.diag (left_mem_Icc.mpr h0T) le_rfl
  have hX_int {r t x₀ : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc r T) (hx₀ : 0 ≤ x₀) :=
    eq_add_intervalIntegral_of_isSemiflowOf hX (fun _ _ _ _ ↦ rfl) hr ht hx₀
  have hint_0T : IntervalIntegrable (fun s ↦ α (totalLoadCurve Φ s)) volume 0 T := by
    have hae := (ae_restrict_iff' measurableSet_Icc).mp
      (hX.ae_hasDerivWithinAt (left_mem_Icc.mpr h0T) le_rfl)
    refine hAC.intervalIntegrable_of_ae_hasDerivAt ?_
    filter_upwards [hae, compl_mem_ae_iff.mpr (measure_singleton T)] with s hs hne hmem
    rw [uIoc_of_le h0T] at hmem; have hslt := lt_of_le_of_ne hmem.2 hne
    exact (hs ⟨hmem.1.le, hslt.le⟩).hasDerivAt (Icc_mem_nhds hmem.1 hslt)
  have hsub_int (r t : Icc (0 : ℝ) T) (hrt : (r : ℝ) ≤ t) :
      ξ t - ξ r = ∫ s in (r : ℝ)..(t : ℝ), α (totalLoadCurve Φ s) := by
    have h1 : ξ t = ∫ s in (0 : ℝ)..(t : ℝ), α (totalLoadCurve Φ s) := by
      simpa [ξ] using hX_int (left_mem_Icc.mpr h0T) t.2 le_rfl
    have h2 : ξ r = ∫ s in (0 : ℝ)..(r : ℝ), α (totalLoadCurve Φ s) := by
      simpa [ξ] using hX_int (left_mem_Icc.mpr h0T) r.2 le_rfl
    have ht_sub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le t.2.1, uIcc_of_le h0T]; exact Icc_subset_Icc_right t.2.2
    have hr_sub : uIcc (0 : ℝ) r ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le r.2.1, uIcc_of_le h0T]; exact Icc_subset_Icc_right r.2.2
    rw [h1, h2, intervalIntegral.integral_interval_sub_left
      (hint_0T.mono_set ht_sub) (hint_0T.mono_set hr_sub)]
  have hslope (r t : Icc (0 : ℝ) T) (hrt : (r : ℝ) ≤ t) :
      0 ≤ ξ t - ξ r ∧ ξ t - ξ r ≤ (t : ℝ) - r := by
    rw [hsub_int r t hrt]
    have hrt_sub : uIcc (r : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le hrt, uIcc_of_le h0T]; exact Icc_subset_Icc r.2.1 t.2.2
    have hi := hint_0T.mono_set hrt_sub
    have hlo : 0 ≤ ∫ s in (r : ℝ)..(t : ℝ), α (totalLoadCurve Φ s) := by
      simpa using intervalIntegral.integral_mono_on hrt intervalIntegrable_const hi
        fun s _ ↦ (hα.pos (totalLoadCurve_nonneg Φ s)).le
    have hhi : ∫ s in (r : ℝ)..(t : ℝ), α (totalLoadCurve Φ s) ≤ (t : ℝ) - r := by
      simpa using intervalIntegral.integral_mono_on hrt hi intervalIntegrable_const
        fun s _ ↦ hα.le_one (totalLoadCurve_nonneg Φ s)
    exact ⟨hlo, hhi⟩
  refine ⟨ξ, hξ0, hslope, hsub_int, fun t ↦ (hpush t).trans <| pushforwardState_congr ?_ ?_⟩
  · intro x₀
    rw [hX_int (left_mem_Icc.mpr h0T) t.2 x₀.2.1, IccExtend_of_mem h0T ξ t.2,
      IccExtend_of_mem h0T ξ (left_mem_Icc.mpr h0T), hξ0, sub_zero,
      show ξ t = ∫ s in (0 : ℝ)..(t : ℝ), α (totalLoadCurve Φ s) by
        simpa [ξ] using hX_int (left_mem_Icc.mpr h0T) t.2 le_rfl]
  · intro s hs
    have hsIcc : (s : ℝ) ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self s.2
    rw [hX_int hsIcc ⟨hs, t.2.2⟩ le_rfl, IccExtend_of_mem h0T ξ t.2, IccExtend_of_mem h0T ξ hsIcc,
      zero_add, zero_add, hsub_int ⟨s.1, hsIcc⟩ t hs]

private def shiftCurve {T t₀ τ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (hτT : t₀ + τ ≤ T)
    (ξ : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) τ, ℝ) :=
  ⟨fun u ↦ ξ ⟨t₀ + (u : ℝ), add_nonneg ht₀.1 u.2.1, by linarith [u.2.2]⟩ - ξ ⟨t₀, ht₀⟩,
    (ξ.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)).sub
      continuous_const⟩

/-- Global uniqueness of Lagrangian solutions on `[0, T]` (`0 ≤ T`). -/
theorem isLagrangianSolution_unique {T L : ℝ} {α : ℝ → ℝ} (h0T : 0 ≤ T)
    (hα : IsVelocityLaw α L) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {Φ₁ Φ₂ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hΦ₁ : IsLagrangianSolution α T ρ₀ μ Φ₁) (hΦ₂ : IsLagrangianSolution α T ρ₀ μ Φ₂) :
    Φ₁ = Φ₂ := by
  obtain ⟨ξ₁, hξ₁0, hξ₁_sl, hξ₁_int, hΦ₁_pf⟩ := lagrangianSolution_charData h0T hα hΦ₁
  obtain ⟨ξ₂, hξ₂0, hξ₂_sl, hξ₂_int, hΦ₂_pf⟩ := lagrangianSolution_charData h0T hα hΦ₂
  have hξ_eq : ξ₁ = ξ₂ := by
    by_contra hne
    let D : Set ℝ := {t | ∃ ht : t ∈ Icc (0 : ℝ) T, ξ₁ ⟨t, ht⟩ ≠ ξ₂ ⟨t, ht⟩}
    have hD_ne : D.Nonempty := by
      have ⟨t, ht⟩ : ∃ t, ξ₁ t ≠ ξ₂ t := by by_contra! h; exact hne (ContinuousMap.ext h)
      exact ⟨t.1, t.2, ht⟩
    have hD_lo : BddBelow D := ⟨0, fun _ ⟨ht, _⟩ ↦ ht.1⟩
    let t₀ := sInf D
    have ht₀_mem : t₀ ∈ Icc (0 : ℝ) T :=
      ⟨le_csInf hD_ne fun _ ⟨ht, _⟩ ↦ ht.1,
        let ⟨t, ht, _⟩ := hD_ne; (csInf_le hD_lo ⟨ht, by assumption⟩).trans ht.2⟩
    have hlt_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ) < t₀) : ξ₁ t = ξ₂ t := by
      by_contra hneq; exact not_lt_of_ge (csInf_le hD_lo ⟨t.2, hneq⟩) ht
    have ht₀_eq : ξ₁ ⟨t₀, ht₀_mem⟩ = ξ₂ ⟨t₀, ht₀_mem⟩ := by
      rcases ht₀_mem.1.eq_or_lt with h0 | hpos
      · rw [show (⟨t₀, ht₀_mem⟩ : Icc (0 : ℝ) T) = ⟨0, left_mem_Icc.mpr h0T⟩ from
          Subtype.ext h0.symm, hξ₁0, hξ₂0]
      · let seq (n : ℕ) : Icc (0 : ℝ) T := ⟨t₀ - t₀ / ((n : ℝ) + 2),
          ⟨by linarith [div_le_self hpos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
           by linarith [div_pos hpos (by positivity : (0 : ℝ) < n + 2), ht₀_mem.2]⟩⟩
        have htend : Tendsto seq atTop (𝓝 ⟨t₀, ht₀_mem⟩) := tendsto_subtype_rng.mpr <| by
          simpa [seq] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
        have h1 : Tendsto (fun n ↦ ξ₁ (seq n)) atTop (𝓝 (ξ₁ ⟨t₀, ht₀_mem⟩)) :=
          ξ₁.continuous.continuousAt.tendsto.comp htend
        have h2 : Tendsto (fun n ↦ ξ₁ (seq n)) atTop (𝓝 (ξ₂ ⟨t₀, ht₀_mem⟩)) := by
          refine (ξ₂.continuous.continuousAt.tendsto.comp htend).congr fun n ↦ ?_
          exact (hlt_eq (seq n) (by change t₀ - t₀ / ((n : ℝ) + 2) < t₀
                                    linarith [div_pos hpos (by positivity : (0 : ℝ) < n + 2)])).symm
        exact tendsto_nhds_unique h1 h2
    have hle_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ) ≤ t₀) : ξ₁ t = ξ₂ t :=
      ht.eq_or_lt.elim (fun h ↦ by
        have ht_eq : t = ⟨t₀, ht₀_mem⟩ := Subtype.ext h
        rw [ht_eq, ht₀_eq]) (hlt_eq t)
    have ht₀_lt : t₀ < T := ht₀_mem.2.eq_or_lt.resolve_left fun hT_eq ↦ by
      rcases hD_ne with ⟨t, ht, hneq⟩; exact hneq (hle_eq ⟨t, ht⟩ (le_of_le_of_eq ht.2 hT_eq.symm))
    have hρ_eq : Φ₁ ⟨t₀, ht₀_mem⟩ = Φ₂ ⟨t₀, ht₀_mem⟩ := by
      rw [hΦ₁_pf ⟨t₀, ht₀_mem⟩, hΦ₂_pf ⟨t₀, ht₀_mem⟩]
      exact pushforwardState_congr
        (fun _ ↦ by rw [IccExtend_of_mem h0T ξ₁ ht₀_mem, IccExtend_of_mem h0T ξ₂ ht₀_mem,
          IccExtend_of_mem h0T ξ₁ (left_mem_Icc.mpr h0T),
          IccExtend_of_mem h0T ξ₂ (left_mem_Icc.mpr h0T), ht₀_eq, hξ₁0, hξ₂0])
        (fun s hs ↦ by rw [IccExtend_of_mem h0T ξ₁ ht₀_mem, IccExtend_of_mem h0T ξ₂ ht₀_mem,
          IccExtend_of_mem h0T ξ₁ (Ioc_subset_Icc_self s.2),
          IccExtend_of_mem h0T ξ₂ (Ioc_subset_Icc_self s.2), ht₀_eq,
          hle_eq ⟨s.1, Ioc_subset_Icc_self s.2⟩ hs])
    let ρ₀' := Φ₁ ⟨t₀, ht₀_mem⟩
    obtain ⟨τ, hτ, hτ1, _, _, _, _, hloc_uniq⟩ :=
      existsUnique_shortTime_charCurve (sub_pos.mpr ht₀_lt) hα ρ₀' (shiftInflux μ t₀)
    have hτT : t₀ + τ ≤ T := by linarith [hτ.2, min_le_left (T - t₀) 1]
    have hmk_short : ∀ (Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1))
        (ξ : C(Icc (0 : ℝ) T, ℝ)),
        (∀ s t : Icc (0 : ℝ) T, (s : ℝ) ≤ t → 0 ≤ ξ t - ξ s ∧ ξ t - ξ s ≤ (t : ℝ) - s) →
        (∀ r t : Icc (0 : ℝ) T, (r : ℝ) ≤ t →
          ξ t - ξ r = ∫ s in (r : ℝ)..(t : ℝ), α (totalLoadCurve Φ s)) →
        (∀ t : Icc (0 : ℝ) T, Φ t = pushforwardState
          (fun t₁ t₂ x ↦ x + IccExtend h0T ξ t₁ - IccExtend h0T ξ t₂) ρ₀ μ t) →
        Φ ⟨t₀, ht₀_mem⟩ = ρ₀' →
        IsShortTimeCharCurve α ρ₀' (shiftInflux μ t₀) τ hτ.1.le (shiftCurve ht₀_mem hτT ξ) := by
      intro Φ ξ hsl hint hpf hρ_init u
      have hξ_mono : Monotone ξ := fun a b hab ↦ by linarith [(hsl a b hab).1]
      have hζ_lt1 (w : Icc (0 : ℝ) τ) : shiftCurve ht₀_mem hτT ξ w < 1 := by
        have hb := (hsl ⟨t₀, ht₀_mem⟩ ⟨t₀ + w.1, add_nonneg ht₀_mem.1 w.2.1, by linarith [w.2.2]⟩
          (le_add_of_nonneg_right w.2.1)).2
        change ξ _ - ξ _ < 1; linarith [w.2.2, hτ1]
      have htu : t₀ + (u : ℝ) ∈ Icc (0 : ℝ) T := ⟨add_nonneg ht₀_mem.1 u.2.1, by linarith [u.2.2]⟩
      refine (hint ⟨t₀, ht₀_mem⟩ ⟨t₀ + (u : ℝ), htu⟩ (le_add_of_nonneg_right u.2.1)).trans ?_
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun s ↦ α (totalLoadCurve Φ s)) (a := (0 : ℝ)) (b := (u : ℝ)) t₀
      rw [add_zero] at hcomp; rw [← hcomp]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le u.2.1] at hv
      have hvτ : v ∈ Icc (0 : ℝ) τ := ⟨hv.1, hv.2.trans u.2.2⟩
      have htv : t₀ + v ∈ Icc (0 : ℝ) T := ⟨add_nonneg ht₀_mem.1 hv.1, by linarith [hvτ.2]⟩
      have hsm := stateMass_shifted_step_eq h0T ht₀_mem.1 hτ.1.le hτT le_rfl hξ_mono
        (fun _ ↦ rfl) hζ_lt1 ρ₀ μ hvτ
      rw [totalLoadCurve_of_mem Φ htv, hpf ⟨t₀ + v, htv⟩, hsm, ← hpf ⟨t₀, ht₀_mem⟩, hρ_init]
    have hζ_eq : shiftCurve ht₀_mem hτT ξ₁ = shiftCurve ht₀_mem hτT ξ₂ :=
      (hloc_uniq _ (hmk_short Φ₁ ξ₁ hξ₁_sl hξ₁_int hΦ₁_pf rfl)).trans
        (hloc_uniq _ (hmk_short Φ₂ ξ₂ hξ₂_sl hξ₂_int hΦ₂_pf hρ_eq.symm)).symm
    have hlb_new : t₀ + τ ≤ t₀ := le_csInf hD_ne fun t ⟨ht, hneq⟩ ↦ by
      by_contra hlt; push Not at hlt
      rcases le_or_gt t t₀ with hle | hgt
      · exact hneq (hle_eq ⟨t, ht⟩ hle)
      · let u : Icc (0 : ℝ) τ := ⟨t - t₀, sub_nonneg.mpr hgt.le, by linarith⟩
        have hu := DFunLike.congr_fun hζ_eq u
        have hsub_t : (⟨t₀ + (u : ℝ), add_nonneg ht₀_mem.1 u.2.1, by linarith [u.2.2]⟩ :
            Icc (0 : ℝ) T) = ⟨t, ht⟩ := Subtype.ext (by simp [u])
        change ξ₁ _ - ξ₁ ⟨t₀, ht₀_mem⟩ = ξ₂ _ - ξ₂ ⟨t₀, ht₀_mem⟩ at hu
        rw [hsub_t, ht₀_eq] at hu; exact hneq (by linarith)
    linarith [hτ.1]
  funext t; rw [hΦ₁_pf t, hΦ₂_pf t, hξ_eq]

/-- Existence and uniqueness of the global characteristic curve on `[0, T]` (`0 ≤ T`). -/
theorem existsUnique_isGlobalCharCurve {T L : ℝ} {α : ℝ → ℝ} (h0T : 0 ≤ T)
    (hα : IsVelocityLaw α L) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∃! ξ : C(Icc (0 : ℝ) T, ℝ), IsGlobalCharCurve α T ρ₀ μ h0T ξ := by
  obtain ⟨ξ, hξ⟩ := exists_isGlobalCharCurve h0T hα ρ₀ μ
  refine ⟨ξ, hξ, fun ζ hζ ↦ ?_⟩
  have h1 := isLagrangianSolution_of_isGlobalCharCurve h0T hα hξ
  have h2 := isLagrangianSolution_of_isGlobalCharCurve h0T hα hζ
  have hΦ_eq := isLagrangianSolution_unique h0T hα ⟨_, h1.2.2, fun _ ↦ rfl⟩ ⟨_, h2.2.2, fun _ ↦ rfl⟩
  refine ContinuousMap.ext fun t ↦ ?_; rw [hζ t, hξ t]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le t.2.1] at hs
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
  change α (globalLoad ρ₀ μ h0T ζ s) = α (globalLoad ρ₀ μ h0T ξ s)
  rw [← h2.1 s hsT, ← h1.1 s hsT, hΦ_eq]

/-- Existence and uniqueness of the global Lagrangian solution on `[0, T]` (`0 ≤ T`). -/
theorem existsUnique_isLagrangianSolution {T L : ℝ} {α : ℝ → ℝ} (h0T : 0 ≤ T)
    (hα : IsVelocityLaw α L) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∃! Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1), IsLagrangianSolution α T ρ₀ μ Φ := by
  obtain ⟨ξ, hξ⟩ := exists_isGlobalCharCurve h0T hα ρ₀ μ
  exact ⟨_, ⟨_, (isLagrangianSolution_of_isGlobalCharCurve h0T hα hξ).2.2, fun _ ↦ rfl⟩,
    fun _ hΦ ↦ isLagrangianSolution_unique h0T hα hΦ
      ⟨_, (isLagrangianSolution_of_isGlobalCharCurve h0T hα hξ).2.2, fun _ ↦ rfl⟩⟩

/-- The unique global characteristic curve `ξ ∈ C([0, T], ℝ)` solving `IsGlobalCharCurve`. -/
def lagrangianCharCurve {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    C(Icc (0 : ℝ) T, ℝ) := (existsUnique_isGlobalCharCurve hT hα ρ₀ μ).choose

/-- `lagrangianCharCurve` satisfies `IsGlobalCharCurve`. -/
theorem lagrangianCharCurve_spec {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    IsGlobalCharCurve α T ρ₀ μ hT (lagrangianCharCurve hα hT ρ₀ μ) :=
  (existsUnique_isGlobalCharCurve hT hα ρ₀ μ).choose_spec.1

/-- Any curve solving `IsGlobalCharCurve` equals `lagrangianCharCurve`. -/
theorem lagrangianCharCurve_unique {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {ξ : C(Icc (0 : ℝ) T, ℝ)} (hξ : IsGlobalCharCurve α T ρ₀ μ hT ξ) :
    ξ = lagrangianCharCurve hα hT ρ₀ μ :=
  (existsUnique_isGlobalCharCurve hT hα ρ₀ μ).choose_spec.2 ξ hξ

/-- `lagrangianCharCurve` vanishes at `t = 0`. -/
@[simp]
theorem lagrangianCharCurve_zero {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    lagrangianCharCurve hα hT ρ₀ μ ⟨0, left_mem_Icc.mpr hT⟩ = 0 :=
  (lagrangianCharCurve_spec hα hT ρ₀ μ).apply_zero

/-- Uniform bi-Lipschitz increment bounds for `lagrangianCharCurve`. -/
theorem lagrangianCharCurve_sub_bounds {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    {s t : Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ t) :
    vmin α ρ₀ μ * ((t : ℝ) - s) ≤
        lagrangianCharCurve hα hT ρ₀ μ t - lagrangianCharCurve hα hT ρ₀ μ s ∧
      lagrangianCharCurve hα hT ρ₀ μ t - lagrangianCharCurve hα hT ρ₀ μ s ≤ (t : ℝ) - s :=
  (lagrangianCharCurve_spec hα hT ρ₀ μ).sub_bounds hα hst

/-- Characteristic semiflow `X(t; r, x₀) = x₀ + ξ(t) - ξ(r)` generated by `lagrangianCharCurve`. -/
def lagrangianSemiflow {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t r x₀ : ℝ) : ℝ :=
  x₀ + IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) t -
    IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) r

theorem lagrangianSemiflow_def {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t r x₀ : ℝ) :
    lagrangianSemiflow hα hT ρ₀ μ t r x₀ =
      x₀ + IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) t -
        IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) r := rfl

/-- The unique global Lagrangian solution `Φ : [0, T] → FiniteMeasure [0, 1)`. -/
def lagrangianSolution {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (t : Icc (0 : ℝ) T) : FiniteMeasure (Ico (0 : ℝ) 1) :=
  pushforwardState (lagrangianSemiflow hα hT ρ₀ μ) ρ₀ μ t

/-- Pushforward representation `(P8)` of `lagrangianSolution`. -/
theorem lagrangianSolution_eq_pushforwardState {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    {T : ℝ} (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t : Icc (0 : ℝ) T) :
    lagrangianSolution hα hT ρ₀ μ t = pushforwardState (lagrangianSemiflow hα hT ρ₀ μ) ρ₀ μ t := rfl

/-- `lagrangianSemiflow` is the semiflow of the nonlocal velocity `t ↦ α(totalLoadCurve Φ t)`. -/
theorem lagrangianSemiflow_isSemiflowOf {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    IsSemiflowOf T (fun t _ ↦ α (totalLoadCurve (lagrangianSolution hα hT ρ₀ μ) t))
      (lagrangianSemiflow hα hT ρ₀ μ) :=
  (isLagrangianSolution_of_isGlobalCharCurve hT hα (lagrangianCharCurve_spec hα hT ρ₀ μ)).2.2

/-- `lagrangianSolution` satisfies `IsLagrangianSolution`. -/
theorem lagrangianSolution_spec {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    IsLagrangianSolution α T ρ₀ μ (lagrangianSolution hα hT ρ₀ μ) :=
  ⟨lagrangianSemiflow hα hT ρ₀ μ, lagrangianSemiflow_isSemiflowOf hα hT ρ₀ μ, fun _ ↦ rfl⟩

/-- Every Lagrangian solution on `[0, T]` coincides with `lagrangianSolution`. -/
theorem lagrangianSolution_unique {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)} (hΦ : IsLagrangianSolution α T ρ₀ μ Φ) :
    Φ = lagrangianSolution hα hT ρ₀ μ :=
  isLagrangianSolution_unique hT hα hΦ (lagrangianSolution_spec hα hT ρ₀ μ)

/-- `lagrangianSolution` recovers the initial datum `ρ₀` at `t = 0`. -/
@[simp]
theorem lagrangianSolution_apply_zero {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    lagrangianSolution hα hT ρ₀ μ ⟨0, left_mem_Icc.mpr hT⟩ = ρ₀ :=
  (lagrangianSolution_spec hα hT ρ₀ μ).apply_zero hT

/-- Explicit formula for `totalLoadCurve (lagrangianSolution ...)` via `lagrangianCharCurve`. -/
theorem totalLoadCurve_lagrangianSolution_eq {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    {T : ℝ} (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    totalLoadCurve (lagrangianSolution hα hT ρ₀ μ) t =
      remainingMass ρ₀ (1 - IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) t) +
        (μ : Measure (Ioc (0 : ℝ) T)).real
          {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ t ∧
            IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) t -
              IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) r < 1} :=
  (isLagrangianSolution_of_isGlobalCharCurve hT hα (lagrangianCharCurve_spec hα hT ρ₀ μ)).1 t ht

/-- Integral identity `ξ(t) = ∫ s in 0..t, α(totalLoadCurve Φ s)` for `lagrangianCharCurve`. -/
theorem lagrangianCharCurve_integral_eq {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (t : Icc (0 : ℝ) T) :
    lagrangianCharCurve hα hT ρ₀ μ t =
      ∫ s in (0 : ℝ)..(t : ℝ), α (totalLoadCurve (lagrangianSolution hα hT ρ₀ μ) s) := by
  rw [lagrangianCharCurve_spec hα hT ρ₀ μ t]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le t.2.1] at hs
  rw [totalLoadCurve_lagrangianSolution_eq hα hT ρ₀ μ ⟨hs.1, hs.2.trans t.2.2⟩]

/-- Almost-everywhere velocity ODE `ξ'(t) = α(totalLoadCurve Φ t)` on `[0, T]` (`(P12)`–`(P13)`). -/
theorem lagrangianCharCurve_ae_hasDerivAt {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      HasDerivAt (IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ))
        (α (totalLoadCurve (lagrangianSolution hα hT ρ₀ μ) t)) t :=
  (isLagrangianSolution_of_isGlobalCharCurve hT hα (lagrangianCharCurve_spec hα hT ρ₀ μ)).2.1

/-- Semigroup property of the unique global Lagrangian solution: restarting at `r ∈ [0, T]` with
state `Φ_r` and shifted influx `shiftInflux μ r` reproduces `Φ_{r + u}` for `u ∈ [0, T - r]`. -/
theorem lagrangianSolution_semigroup {L : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) {T : ℝ}
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (r : Icc (0 : ℝ) T) (u : Icc (0 : ℝ) (T - r)) :
    lagrangianSolution hα (sub_nonneg.mpr r.2.2) (lagrangianSolution hα hT ρ₀ μ r)
        (shiftInflux μ r) u =
      lagrangianSolution hα hT ρ₀ μ
        ⟨(r : ℝ) + u, ⟨add_nonneg r.2.1 u.2.1, by linarith [u.2.2]⟩⟩ := by
  let Φ := lagrangianSolution hα hT ρ₀ μ; let ξ := lagrangianCharCurve hα hT ρ₀ μ
  let X := lagrangianSemiflow hα hT ρ₀ μ
  let Ψ : Icc (0 : ℝ) (T - r) → FiniteMeasure (Ico (0 : ℝ) 1) :=
    fun v ↦ Φ ⟨(r : ℝ) + v, ⟨add_nonneg r.2.1 v.2.1, by linarith [v.2.2]⟩⟩
  let X_r : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ x ↦ X ((r : ℝ) + u₁) ((r : ℝ) + u₂) x
  have hv : 0 < vmin α ρ₀ μ := hα.vmin_pos ρ₀ μ
  have hξ_mono : Monotone ξ := fun a b hab ↦ by
    have hb := (lagrangianCharCurve_sub_bounds hα hT ρ₀ μ hab).1
    nlinarith [show (a : ℝ) ≤ b from hab]
  have hlip : LipschitzWith 1 (IccExtend hT ξ) :=
    lipschitzWith_IccExtend_of_le_sub hT fun a b hab ↦
      ⟨by have := (lagrangianCharCurve_sub_bounds hα hT ρ₀ μ hab).1; nlinarith,
        (lagrangianCharCurve_sub_bounds hα hT ρ₀ μ hab).2⟩
  have hΨ_lag : IsLagrangianSolution α (T - r) (Φ r) (shiftInflux μ r) Ψ := by
    refine ⟨X_r, ⟨fun v₁ _ v₂ hv₂ x₀ hx₀ ↦ ?_,
      fun v₁ hv₁ x₀ _ ↦ ⟨?_, by simp [X_r, X, lagrangianSemiflow_def], ?_⟩⟩, fun v ↦ ?_⟩
    · dsimp only [X_r, X, lagrangianSemiflow_def]
      linarith [monotone_IccExtend hT hξ_mono
        (show (r : ℝ) + v₁ ≤ (r : ℝ) + v₂ by linarith [hv₂.1])]
    · exact (LipschitzWith.of_dist_le_mul (K := 1) fun w₁ w₂ ↦ by
        simpa [X_r, X, lagrangianSemiflow_def, Real.dist_eq, add_sub_assoc] using
          hlip.dist_le_mul ((r : ℝ) + w₁)
            ((r : ℝ) + w₂)).lipschitzOnWith.absolutelyContinuousOnInterval
    · have hae := (ae_restrict_iff' measurableSet_Icc).mp
        (lagrangianCharCurve_ae_hasDerivAt hα hT ρ₀ μ)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(measurePreserving_add_left volume (r : ℝ)).quasiMeasurePreserving.ae hae]
        with w hw hw_mem
      have hrw : (r : ℝ) + w ∈ Icc (0 : ℝ) T :=
        ⟨add_nonneg r.2.1 (hv₁.1.trans hw_mem.1), by linarith [hw_mem.2]⟩
      have hdw : HasDerivAt (fun s ↦ IccExtend hT ξ ((r : ℝ) + s))
          (α (totalLoadCurve Φ ((r : ℝ) + w))) w := by
        simpa [Function.comp_def] using
          (hw hrw).comp w ((hasDerivAt_id w).const_add (r : ℝ))
      have hd : HasDerivAt (fun s ↦ X_r s v₁ x₀) (α (totalLoadCurve Φ ((r : ℝ) + w))) w := by
        simpa [X_r, X, lagrangianSemiflow_def] using
          ((hasDerivAt_const w x₀).add hdw).sub_const (IccExtend hT ξ ((r : ℝ) + v₁))
      have hload : totalLoadCurve Ψ w = totalLoadCurve Φ ((r : ℝ) + w) := by
        rw [totalLoadCurve_of_mem Ψ ⟨hv₁.1.trans hw_mem.1, hw_mem.2⟩, totalLoadCurve_of_mem Φ hrw]
      rw [hload]; exact hd.hasDerivWithinAt
    · have hsemi := pushforwardStateFrom_comp_of_monotone (T := T)
        ((monotone_IccExtend hT hξ_mono).monotoneOn _) le_rfl r.2.1
        (le_add_of_nonneg_right v.2.1) (by linarith [v.2.2]) ρ₀ μ
      have hX_def : (fun t' r' x ↦ x + IccExtend hT ξ t' - IccExtend hT ξ r') = X := rfl
      rw [hX_def] at hsemi
      have hsemi' : pushforwardStateFrom X r ((r : ℝ) + v) (Φ r) μ = Ψ v := by
        simpa only [Φ, Ψ, lagrangianSolution_eq_pushforwardState,
          pushforwardStateFrom_zero_eq] using hsemi
      exact hsemi'.symm.trans <| pushforwardStateFrom_eq_shift (X := X) (r := r) (u := v)
        ((continuous_subtype_val.add continuous_const).sub continuous_const).measurable.aemeasurable
        (continuous_const.sub (ξ.IccExtend hT).continuous).measurable
  exact congrFun (lagrangianSolution_unique hα (sub_nonneg.mpr r.2.2) hΨ_lag).symm u

/-- Preservation of zero singular continuous part along the unique global Lagrangian solution. -/
theorem lagrangianSolution_hasZeroSingularContinuousPart {L : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) {T : ℝ} (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} (hρ₀ : HasZeroSingularContinuousPart ρ₀)
    (hμ : HasZeroSingularContinuousPart μ) (t : Icc (0 : ℝ) T) :
    HasZeroSingularContinuousPart (lagrangianSolution hα hT ρ₀ μ t) := by
  let ξ := lagrangianCharCurve hα hT ρ₀ μ
  have hξ0 : IccExtend hT ξ 0 = 0 := by
    rw [IccExtend_of_mem hT ξ (left_mem_Icc.mpr hT), lagrangianCharCurve_zero]
  rw [lagrangianSolution_eq_pushforwardState]
  refine hasZeroSingularContinuousPart_pushforwardState hT (hα.vmin_pos ρ₀ μ)
    (ξ := IccExtend hT ξ) (fun s₁ hs₁ s₂ hs₂ hle ↦ ?_)
    (fun x₀ ↦ by
      rw [lagrangianSemiflow_def]
      change (x₀ : ℝ) + IccExtend hT ξ t - IccExtend hT ξ 0 = (x₀ : ℝ) + IccExtend hT ξ t
      rw [hξ0, sub_zero])
    (fun s _ ↦ by simp [lagrangianSemiflow_def, ξ]) hρ₀ hμ
  rw [IccExtend_of_mem hT ξ hs₁, IccExtend_of_mem hT ξ hs₂]
  exact lagrangianCharCurve_sub_bounds hα hT ρ₀ μ (s := ⟨s₁, hs₁⟩) (t := ⟨s₂, hs₂⟩) hle

end GlobalLagrangian

end Papers.arxiv_1903_00797
