module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BinaryKL
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_1902_09465.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli Measures and Section 7 Binary KL Inequalities

This module defines the real-valued Bernoulli probability measure `bernoulliMeasure p` supported on
`{0, 1}` and proves the Section 7 relative-entropy identities and bounds (`main.tex:767-813`) of
LeJeune, Baraniuk, and Heckel (`arXiv:1902.09465`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1902_09465.bernoulliMeasure`: `Bernoulli(p)` probability measure on `ℝ`.

## Main results

* `Papers.arxiv_1902_09465.klDiv_bernoulliMeasure`: exact KL divergence between Bernoulli laws.
* `Papers.arxiv_1902_09465.binaryKL_mono_of_ge_le`: monotonicity of `binaryKL` (`main.tex:767`).
* `Papers.arxiv_1902_09465.binaryKL_ge_log_inv_two_mul`: `log(1/(2δ)) ≤ d(1-δ, δ)` for
  `δ ∈ (0, 0.14]` (`main.tex:769-772`).
* `Papers.arxiv_1902_09465.binaryKL_le_sq_div_var`: `d(p, q) ≤ (p - q)^2 / (q(1 - q))`
  (`main.tex:802-813`).
-/

public section

namespace Papers.arxiv_1902_09465

open MeasureTheory InformationTheory Real Cslib.Probability
open scoped ENNReal NNReal

/-- Bernoulli(`p`) probability measure on `ℝ` supported on `{0, 1}` (`main.tex:702-703`). -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)

/-- Evaluation formula for `bernoulliMeasure p` on any measurable set. -/
theorem bernoulliMeasure_apply (p : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    bernoulliMeasure p A =
      ENNReal.ofReal p * A.indicator 1 1 + ENNReal.ofReal (1 - p) * A.indicator 1 0 := by
  rw [bernoulliMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]

/-- `bernoulliMeasure p` is a probability measure whenever `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_bernoulliMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliMeasure p) := by
  refine ⟨?_⟩
  simp [bernoulliMeasure, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]

/-- Expectation of the identity under `bernoulliMeasure p` equals `p` for `p ∈ [0, 1]`. -/
theorem bernoulliMeasure_integral_id {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, y ∂(bernoulliMeasure p) = p := by
  have hi1 : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (f := fun y : ℝ ↦ y) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi0 : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (f := fun y : ℝ ↦ y) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliMeasure, integral_add_measure hi1 hi0, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal hp.1]

/-- KL divergence between two probability measures on `Bool` equals `binaryKL` when the second
probability lies in `(0, 1)`. -/
theorem klDiv_bool_eq_binaryKL {μ ν : Measure Bool} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hq0 : 0 < (ν {true}).toReal) (hq1 : (ν {true}).toReal < 1) :
    klDiv μ ν = ENNReal.ofReal (binaryKL (μ {true}).toReal (ν {true}).toReal) := by
  set p := (μ {true}).toReal
  set q := (ν {true}).toReal
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hμt : μ {true} = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hνt : ν {true} = ENNReal.ofReal q := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hμf : μ {false} = ENNReal.ofReal (1 - p) := by
    have hadd : μ {false} + μ {true} = 1 := by
      have hu : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
      have hd : Disjoint ({false} : Set Bool) {true} := by simp
      rw [← measure_union hd (measurableSet_singleton _), hu, measure_univ]
    rw [ENNReal.ofReal_sub 1 hp_mem.1, ENNReal.ofReal_one, ← hμt]
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hadd
  have hνf : ν {false} = ENNReal.ofReal (1 - q) := by
    have hadd : ν {false} + ν {true} = 1 := by
      have hu : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
      have hd : Disjoint ({false} : Set Bool) {true} := by simp
      rw [← measure_union hd (measurableSet_singleton _), hu, measure_univ]
    rw [ENNReal.ofReal_sub 1 hq0.le, ENNReal.ofReal_one, ← hνt]
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hadd
  let g : Bool → ℝ≥0∞ := fun b ↦
    if b then ENNReal.ofReal (p / q) else ENNReal.ofReal ((1 - p) / (1 - q))
  have hwd : μ = ν.withDensity g := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton]
    cases b with
    | true =>
      simp only [g, ↓reduceIte, hμt, hνt, ← ENNReal.ofReal_mul (div_nonneg hp_mem.1 hq0.le)]
      congr 1; field_simp [hq0.ne']
    | false =>
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      simp only [g, Bool.false_eq_true, ↓reduceIte, hμf, hνf,
        ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hp_mem.2) h1q.le)]
      congr 1; field_simp [h1q.ne']
  have hac : μ ≪ ν := hwd ▸ withDensity_absolutelyContinuous ν g
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hrn : μ.rnDeriv ν =ᵐ[ν] g := by
    rw [hwd]
    exact Measure.rnDeriv_withDensity ν (measurable_of_countable g)
  have hlint : ∫⁻ b, ENNReal.ofReal (klFun (μ.rnDeriv ν b).toReal) ∂ν =
      ∫⁻ b, ENNReal.ofReal (klFun (g b).toReal) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with b hb
    rw [hb]
  rw [hlint, lintegral_fintype, Fintype.sum_bool]
  have hdiv1 : 0 ≤ p / q := div_nonneg hp_mem.1 hq0.le
  have hdiv2 : 0 ≤ (1 - p) / (1 - q) := div_nonneg (sub_nonneg.mpr hp_mem.2) (sub_nonneg.mpr hq1.le)
  simp only [g, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_ofReal hdiv1,
    ENNReal.toReal_ofReal hdiv2, hνt, hνf]
  rw [← ENNReal.ofReal_mul (klFun_nonneg hdiv1), ← ENNReal.ofReal_mul (klFun_nonneg hdiv2),
    ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg hdiv1) hq0.le)
      (mul_nonneg (klFun_nonneg hdiv2) (sub_nonneg.mpr hq1.le)),
    binaryKL_def]
  congr 1; ring

/-- Data-processing inequality for an indicator event: `binaryKL (μ.real s) (ν.real s) ≤ klDiv μ ν`
whenever `0 < ν.real s < 1`. -/
theorem binaryKL_le_klDiv_of_event {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) (hq0 : 0 < ν.real s) (hq1 : ν.real s < 1) :
    ENNReal.ofReal (binaryKL (μ.real s) (ν.real s)) ≤ klDiv μ ν := by
  classical
  let ind : α → Bool := fun x ↦ if x ∈ s then true else false
  have hind : Measurable ind := measurable_const.ite hs measurable_const
  have hpre : ind ⁻¹' {true} = s := by ext x; simp [ind]
  have : IsProbabilityMeasure (μ.map ind) :=
    (Measure.isProbabilityMeasure_map_iff hind.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map ind) :=
    (Measure.isProbabilityMeasure_map_iff hind.aemeasurable).mpr inferInstance
  have hμt : (μ.map ind {true}).toReal = μ.real s := by
    rw [Measure.map_apply hind (measurableSet_singleton _), hpre, measureReal_def]
  have hνt : (ν.map ind {true}).toReal = ν.real s := by
    rw [Measure.map_apply hind (measurableSet_singleton _), hpre, measureReal_def]
  rw [← hμt, ← hνt, ← klDiv_bool_eq_binaryKL (hνt.symm ▸ hq0) (hνt.symm ▸ hq1)]
  exact klDiv_map_le _ _ hind

/-- Exact KL divergence between Bernoulli measures on `ℝ`:
`klDiv (bernoulliMeasure p) (bernoulliMeasure q) = ENNReal.ofReal (binaryKL p q)`
for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem klDiv_bernoulliMeasure {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    klDiv (bernoulliMeasure p) (bernoulliMeasure q) = ENNReal.ofReal (binaryKL p q) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  let μB : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  let νB : Measure Bool :=
    ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false
  have hμB_prob : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    simp [μB, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
  have hνB_prob : IsProbabilityMeasure νB := by
    refine ⟨?_⟩
    simp [νB, ← ENNReal.ofReal_add hq0.le (sub_nonneg.mpr hq1.le)]
  have hmap_μ : μB.map f = bernoulliMeasure p := by
    rw [Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hf true, Measure.map_dirac' hf false]
    · rfl
    · exact hf.aemeasurable
    · exact hf.aemeasurable
  have hmap_ν : νB.map f = bernoulliMeasure q := by
    rw [Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hf true, Measure.map_dirac' hf false]
    · rfl
    · exact hf.aemeasurable
    · exact hf.aemeasurable
  have hμB_t : (μB {true}).toReal = p := by
    simp [μB, ENNReal.toReal_ofReal hp.1]
  have hνB_t : (νB {true}).toReal = q := by
    simp [νB, ENNReal.toReal_ofReal hq0.le]
  have hle1 : klDiv (bernoulliMeasure p) (bernoulliMeasure q) ≤ ENNReal.ofReal (binaryKL p q) := by
    rw [← hmap_μ, ← hmap_ν]
    calc klDiv (μB.map f) (νB.map f) ≤ klDiv μB νB := klDiv_map_le _ _ hf
      _ = ENNReal.ofReal (binaryKL p q) := by
          rw [klDiv_bool_eq_binaryKL (hνB_t.symm ▸ hq0) (hνB_t.symm ▸ hq1), hμB_t, hνB_t]
  have hle2 : ENNReal.ofReal (binaryKL p q) ≤ klDiv (bernoulliMeasure p) (bernoulliMeasure q) := by
    have := isProbabilityMeasure_bernoulliMeasure hp
    have := isProbabilityMeasure_bernoulliMeasure ⟨hq0.le, hq1.le⟩
    have hμ1 : (bernoulliMeasure p).real ({1} : Set ℝ) = p := by
      rw [measureReal_def, bernoulliMeasure]
      simp [ENNReal.toReal_ofReal hp.1]
    have hν1 : (bernoulliMeasure q).real ({1} : Set ℝ) = q := by
      rw [measureReal_def, bernoulliMeasure]
      simp [ENNReal.toReal_ofReal hq0.le]
    have h := binaryKL_le_klDiv_of_event (μ := bernoulliMeasure p) (ν := bernoulliMeasure q)
      (measurableSet_singleton (1 : ℝ)) (hν1.symm ▸ hq0) (hν1.symm ▸ hq1)
    rwa [hμ1, hν1] at h
  exact le_antisymm hle1 hle2

/-- Monotonicity of `binaryKL` in its first argument above `q`: for `0 < q ≤ p₁ ≤ p₂ ≤ 1`,
`binaryKL p₁ q ≤ binaryKL p₂ q`. -/
private theorem binaryKL_mono_left {q p₁ p₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : q ≤ p₁) (h12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    binaryKL p₁ q ≤ binaryKL p₂ q := by
  have hcont : ContinuousOn (fun p ↦ binaryKL p q) (Set.Icc q 1) :=
    (continuous_binaryKL_left q).continuousOn
  have hderiv : ∀ p ∈ interior (Set.Icc q 1),
      0 ≤ deriv (fun x ↦ binaryKL x q) p := by
    intro p hp
    rw [interior_Icc] at hp
    have hp0 : 0 < p := lt_trans hq0 hp.1
    have hp1 : p < 1 := hp.2
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hhas : HasDerivAt (fun x ↦ binaryKL x q)
        (Real.log (p / q) - Real.log ((1 - p) / (1 - q))) p := by
      have heq : (fun x ↦ binaryKL x q) = fun x ↦
          x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) :=
        funext fun x ↦ binaryKL_eq_mul_log hq0 hq1
      rw [heq]
      have hd1 : HasDerivAt (fun x ↦ x * Real.log (x / q)) (Real.log (p / q) + 1) p := by
        have hlog : HasDerivAt (fun x ↦ Real.log (x / q)) (p⁻¹) p := by
          have hdiv : HasDerivAt (fun x ↦ x / q) (1 / q) p := (hasDerivAt_id' p).div_const q
          have h := hdiv.log (div_pos hp0 hq0).ne'
          convert h using 1
          field_simp [hp0.ne', hq0.ne']
        have h := (hasDerivAt_id' p).fun_mul hlog
        convert h using 1
        field_simp [hp0.ne']
      have hd2 : HasDerivAt (fun x ↦ (1 - x) * Real.log ((1 - x) / (1 - q)))
          (-Real.log ((1 - p) / (1 - q)) - 1) p := by
        have h1m : HasDerivAt (fun x ↦ 1 - x) (-1) p := by
          simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
        have hlog : HasDerivAt (fun x ↦ Real.log ((1 - x) / (1 - q))) (-(1 - p)⁻¹) p := by
          have hdiv : HasDerivAt (fun x ↦ (1 - x) / (1 - q)) (-1 / (1 - q)) p :=
            h1m.div_const (1 - q)
          have h := hdiv.log (div_pos h1p h1q).ne'
          convert h using 1
          field_simp [h1p.ne', h1q.ne']
        have h := h1m.fun_mul hlog
        convert h using 1
        field_simp [h1p.ne']
        ring
      have hsum := hd1.fun_add hd2
      convert hsum using 1
      ring
    rw [hhas.deriv, sub_nonneg]
    refine Real.log_le_log (div_pos h1p h1q) ?_
    rw [div_le_div_iff₀ h1q hq0]
    nlinarith [hp.1]
  have hmono : MonotoneOn (fun p ↦ binaryKL p q) (Set.Icc q 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc q 1) hcont
      (fun p hp ↦ by
        rw [interior_Icc] at hp
        have hp0 : 0 < p := lt_trans hq0 hp.1
        have h1p : 0 < 1 - p := sub_pos.mpr hp.2
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        have heq : (fun x ↦ binaryKL x q) = fun x ↦
            x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) :=
          funext fun x ↦ binaryKL_eq_mul_log hq0 hq1
        rw [heq]
        refine ((differentiableAt_id.mul (((differentiableAt_id.div_const q).log
          (div_pos hp0 hq0).ne'))).add
          (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).mul
            ((((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).div_const (1 - q)).log
              (div_pos h1p h1q).ne'))).differentiableWithinAt)
      hderiv
  exact hmono ⟨hqp, h12.trans hp2⟩ ⟨hqp.trans h12, hp2⟩ h12

/-- Antitonicity of `binaryKL` in its second argument below `p`: for `0 < q₁ ≤ q₂ ≤ p ≤ 1` with
`q₂ < 1`, `binaryKL p q₂ ≤ binaryKL p q₁`. -/
private theorem binaryKL_anti_right {p q₁ q₂ : ℝ} (hq1 : 0 < q₁) (h12 : q₁ ≤ q₂)
    (hqp : q₂ ≤ p) (hp1 : p ≤ 1) (hq2 : q₂ < 1) :
    binaryKL p q₂ ≤ binaryKL p q₁ := by
  have hcont : ContinuousOn (fun q ↦ binaryKL p q) (Set.Icc q₁ q₂) := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le hq1 hq.1
    have hq1' : q < 1 := lt_of_le_of_lt hq.2 hq2
    have hdef : (fun x ↦ binaryKL p x) = fun x ↦
        x * klFun (p / x) + (1 - x) * klFun ((1 - p) / (1 - x)) :=
      funext fun x ↦ binaryKL_def p x
    rw [hdef]
    have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1').ne'
    exact ((continuousAt_id.mul (continuous_klFun.continuousAt.comp
      (continuousAt_const.div continuousAt_id hq0.ne'))).add
      ((continuousAt_const.sub continuousAt_id).mul (continuous_klFun.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1q)))).continuousWithinAt
  have hderiv_at : ∀ q ∈ Set.Ioo q₁ q₂,
      HasDerivAt (fun x ↦ binaryKL p x) ((q - p) / (q * (1 - q))) q := by
    intro q hq
    have hq0 : 0 < q := lt_trans hq1 hq.1
    have hq1' : q < 1 := lt_trans hq.2 hq2
    have h1q : 0 < 1 - q := sub_pos.mpr hq1'
    have hopen : Set.Ioo (0 : ℝ) 1 ∈ nhds q := Ioo_mem_nhds hq0 hq1'
    have heq : (fun x ↦ binaryKL p x) =ᶠ[nhds q]
        fun x ↦ p * Real.log (p / x) + (1 - p) * Real.log ((1 - p) / (1 - x)) := by
      filter_upwards [hopen] with x hx
      exact binaryKL_eq_mul_log hx.1 hx.2
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hd1 : HasDerivAt (fun x ↦ p * Real.log (p / x)) (-(p / q)) q := by
      by_cases hp0 : p = 0
      · subst hp0; simp [hasDerivAt_const]
      · have hp_pos : 0 < p := lt_of_lt_of_le hq0 (le_trans hq.2.le hqp)
        have hdiv : HasDerivAt (fun x ↦ p / x) (-p / q ^ 2) q := by
          have h := (hasDerivAt_const q p).fun_div (hasDerivAt_id' q) hq0.ne'
          convert h using 1
          ring
        have hlog := hdiv.log (div_pos hp_pos hq0).ne'
        have h := hlog.const_mul p
        convert h using 1
        field_simp [hp_pos.ne', hq0.ne']
    have hd2 : HasDerivAt (fun x ↦ (1 - p) * Real.log ((1 - p) / (1 - x)))
        ((1 - p) / (1 - q)) q := by
      by_cases hp1' : p = 1
      · subst hp1'; simp [hasDerivAt_const]
      · have h1p : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp1')
        have h1m : HasDerivAt (fun x ↦ 1 - x) (-1) q := by
          simpa using (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id' q)
        have hdiv : HasDerivAt (fun x ↦ (1 - p) / (1 - x)) ((1 - p) / (1 - q) ^ 2) q := by
          have h := (hasDerivAt_const q (1 - p)).fun_div h1m h1q.ne'
          convert h using 1
          ring
        have hlog := hdiv.log (div_pos h1p h1q).ne'
        have h := hlog.const_mul (1 - p)
        convert h using 1
        field_simp [h1p.ne', h1q.ne']
    have hsum := hd1.fun_add hd2
    convert hsum using 1
    field_simp [hq0.ne', h1q.ne']
    ring
  have hanti : AntitoneOn (fun q ↦ binaryKL p q) (Set.Icc q₁ q₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc q₁ q₂) hcont
      (fun q hq ↦ by
        rw [interior_Icc] at hq
        exact (hderiv_at q hq).differentiableAt.differentiableWithinAt)
      (fun q hq ↦ by
        rw [interior_Icc] at hq
        rw [(hderiv_at q hq).deriv]
        have hq0 : 0 < q := lt_trans hq1 hq.1
        have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hq.2 hq2)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hq.2, hqp]) (mul_pos hq0 h1q).le)
  exact hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

/-- **Section 7 Monotonicity (`main.tex:767-768`)**: for `δ ∈ (0, 1/2]`, `1 - δ ≤ p ≤ 1`, and
`0 < q ≤ δ`, `binaryKL (1 - δ) δ ≤ binaryKL p q`. -/
theorem binaryKL_mono_of_ge_le {δ p q : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ (1 : ℝ) / 2)
    (hp1 : 1 - δ ≤ p) (hp2 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ δ) :
    binaryKL (1 - δ) δ ≤ binaryKL p q := by
  have hδ1 : δ < 1 := by linarith
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 hδ1
  calc binaryKL (1 - δ) δ
      ≤ binaryKL p δ := binaryKL_mono_left hδ0 hδ1 (by linarith) hp1 hp2
    _ ≤ binaryKL p q := binaryKL_anti_right hq0 hq1 (by linarith) hp2 hδ1

/-- **Section 7 Lower Bound (`main.tex:769-772`)**: for `δ ∈ (0, 0.14]`,
`log(1 / (2δ)) ≤ binaryKL (1 - δ) δ`. -/
theorem binaryKL_ge_log_inv_two_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ (7 : ℝ) / 50) :
    Real.log (1 / (2 * δ)) ≤ binaryKL (1 - δ) δ := by
  have hδ1 : δ < 1 := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hrew : binaryKL (1 - δ) δ - Real.log (1 / (2 * δ)) =
      Real.log (2 * (1 - δ)) - 2 * δ * Real.log ((1 - δ) / δ) := by
    rw [binaryKL_eq_mul_log hδ0 hδ1]
    have h1 : 1 - (1 - δ) = δ := by ring
    rw [h1, Real.log_div h1δ.ne' hδ0.ne', Real.log_div hδ0.ne' h1δ.ne',
      Real.log_div one_ne_zero (mul_pos two_pos hδ0).ne', Real.log_one, zero_sub,
      Real.log_mul two_ne_zero hδ0.ne', Real.log_mul two_ne_zero h1δ.ne']
    ring
  rw [← sub_nonneg, hrew]
  let g : ℝ → ℝ := fun x ↦ Real.log (2 * (1 - x)) - 2 * x * Real.log ((1 - x) / x)
  change 0 ≤ g δ
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) ((7 : ℝ) / 50),
      HasDerivAt g (1 / (1 - x) - 2 * Real.log ((1 - x) / x)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1m : HasDerivAt (fun t ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hd1 : HasDerivAt (fun t ↦ Real.log (2 * (1 - t))) (-(1 / (1 - x))) x := by
      have hm : HasDerivAt (fun t ↦ 2 * (1 - t)) (-2) x := by
        simpa using h1m.const_mul 2
      have h := hm.log (mul_pos two_pos h1x).ne'
      convert h using 1
      field_simp [h1x.ne']
    have hd2 : HasDerivAt (fun t ↦ 2 * t * Real.log ((1 - t) / t))
        (2 * Real.log ((1 - x) / x) - 2 / (1 - x)) x := by
      have h2t : HasDerivAt (fun t ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hdiv : HasDerivAt (fun t ↦ (1 - t) / t) (-1 / x ^ 2) x := by
        have h := h1m.fun_div (hasDerivAt_id' x) hx0.ne'
        convert h using 1
        ring
      have hlog : HasDerivAt (fun t ↦ Real.log ((1 - t) / t)) (-(1 / (x * (1 - x)))) x := by
        have h := hdiv.log (div_pos h1x hx0).ne'
        convert h using 1
        field_simp [hx0.ne', h1x.ne']
      have h := h2t.fun_mul hlog
      convert h using 1
      field_simp [hx0.ne', h1x.ne']
      ring
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    ring
  have hanti : AntitoneOn g (Set.Icc δ ((7 : ℝ) / 50)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc δ ((7 : ℝ) / 50)) ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hδ0 hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2]
      exact (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).log
        (mul_pos two_pos h1x).ne').sub
        ((continuousAt_const.mul continuousAt_id).mul
          (((continuousAt_const.sub continuousAt_id).div continuousAt_id hx0.ne').log
            (div_pos h1x hx0).ne'))).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨lt_trans hδ0 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨lt_trans hδ0 hx.1, hx.2⟩).deriv]
      have hx0 : 0 < x := lt_trans hδ0 hx.1
      have h1x : (43 : ℝ) / 50 < 1 - x := by linarith [hx.2]
      have hratio : (6 : ℝ) ≤ (1 - x) / x := by
        rw [le_div_iff₀ hx0]; linarith [hx.2]
      have hlog_ge : (1 : ℝ) ≤ Real.log ((1 - x) / x) := by
        have he : Real.exp 1 ≤ (6 : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 6 := Real.log_le_log (Real.exp_pos 1) he
          _ ≤ Real.log ((1 - x) / x) := Real.log_le_log (by norm_num) hratio
      have hinv_le : 1 / (1 - x) ≤ (50 : ℝ) / 43 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
  have hg_end : 0 ≤ g ((7 : ℝ) / 50) := by
    dsimp only [g]
    have h1 : 2 * (1 - (7 : ℝ) / 50) = (43 : ℝ) / 25 := by norm_num
    have h2 : (1 - (7 : ℝ) / 50) / ((7 : ℝ) / 50) = (43 : ℝ) / 7 := by norm_num
    rw [h1, h2, sub_nonneg]
    have hmul : (14 : ℝ) * Real.log ((43 : ℝ) / 7) ≤ 50 * Real.log ((43 : ℝ) / 25) := by
      rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
        show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num,
        ← Real.log_pow, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
    linarith
  exact hg_end.trans (hanti ⟨le_rfl, hδ14⟩ ⟨hδ14, le_rfl⟩ hδ14)

/-- **Section 7 Variance Upper Bound (`main.tex:802-813`)**: for `p ∈ [0, 1]` and `q ∈ (0, 1)`,
`binaryKL p q ≤ (p - q)^2 / (q * (1 - q))`. -/
theorem binaryKL_le_sq_div_var {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    binaryKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [binaryKL_eq_mul_log hq0 hq1]
  have ht1 : p * Real.log (p / q) ≤ p * (p / q - 1) := by
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)) hp.1
  have ht2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) * ((1 - p) / (1 - q) - 1) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp.2) with h1p0 | h1p_pos
    · rw [← h1p0]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1p_pos h1q)) h1p_pos.le
  have halg : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) =
      (p - q) ^ 2 / (q * (1 - q)) := by
    field_simp [hq0.ne', h1q.ne']
    ring
  linarith

end Papers.arxiv_1902_09465
