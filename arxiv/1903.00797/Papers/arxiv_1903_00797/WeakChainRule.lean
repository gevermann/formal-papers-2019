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

public import Papers.arxiv_1903_00797.WeakTests

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Repaired Weak Chain Rule and Existence of Weak Solutions (`arXiv:1903.00797`, Sections 4.2–4.3)

Develops the regularity of closed-domain uniformly time-Lipschitz weak test functions, the repaired
weak chain rule along trajectories prior to exit (Lemma 4.2, `weakChainRule_lagrangianSemiflow`),
and **Theorem 4.3** (`IsLagrangianSolution.isWeakSolution`, `lagrangianSolution_isWeakSolution`)
from Section 4 of Gong and Kawski (`arXiv:1903.00797`). The counterexamples for Formalization
Notes 2 and 3 live in `Papers.arxiv_1903_00797.WeakTests`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- `weakChainRule_lagrangianSemiflow`
- `IsLagrangianSolution.isWeakSolution`, `lagrangianSolution_isWeakSolution`

## Source correspondence

`JGMK-Dec24.tex` (Section 4.2, lines 1713–1898):
- Lemma 4.2 and equation (4.3) (lines 1713–1828): `weakChainRule_lagrangianSemiflow`.
- Theorem 4.3 (lines 1832–1898): `IsLagrangianSolution.isWeakSolution`,
  `lagrangianSolution_isWeakSolution`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Weak test regularity, repaired weak chain rule, and Theorem 4.3 -/

section ExistenceWeak

private lemma isWeakTestFunction_spatial_lipschitz {T : ℝ} {φ : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hφ : IsWeakTestFunction T φ) :
    ∃ Mx : ℝ, 0 ≤ Mx ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin (φ t) (Icc 0 1) x| ≤ Mx) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1,
        |φ t x₁ - φ t x₂| ≤ Mx * |x₁ - x₂| := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφ.2.2.1
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, 0) ⟨left_mem_Icc.mpr hT, left_mem_Icc.mpr zero_le_one⟩)
  refine ⟨M, hM0, fun t ht x hx ↦ hM (t, x) ⟨ht, hx⟩, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
    (fun y hy ↦ hφ.2.1 t ht y hy) (fun y hy ↦ hM (t, y) ⟨ht, hy⟩) hx₂ hx₁

private lemma isWeakTestFunction_bound {T : ℝ} {φ : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hφ : IsWeakTestFunction T φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, |φ t x| ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφ.continuousOn_uncurry
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC (0, 0) ⟨left_mem_Icc.mpr hT, left_mem_Icc.mpr zero_le_one⟩)
  exact ⟨C, hC0, fun t ht x hx ↦ hC (t, x) ⟨ht, hx⟩⟩

private lemma isWeakTestFunction_deriv_time_bound {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsWeakTestFunction T φ) :
    ∃ K : ℝ≥0, (∀ x ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (fun t ↦ φ t x) (Icc 0 T)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1,
        |derivWithin (fun s ↦ φ s x) (Icc 0 T) t| ≤ K := by
  obtain ⟨K, hK⟩ := hφ.2.2.2
  refine ⟨K, hK, fun t ht x hx ↦ ?_⟩
  by_cases hd : DifferentiableWithinAt ℝ (fun s ↦ φ s x) (Icc 0 T) t
  · have htend : Tendsto (slope (fun s ↦ φ s x) t)
        (𝓝[Icc (0 : ℝ) T \ {t}] t) (𝓝 (derivWithin (fun s ↦ φ s x) (Icc 0 T) t)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
    let seq : ℕ → ℝ := fun n ↦ t + (T - t) / ((n : ℝ) + 2)
    have hmem (n : ℕ) : seq n ∈ Icc (0 : ℝ) T \ {t} := by
      have hpos : 0 < (T - t) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht.2) (by positivity)
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : (T - t) / ((n : ℝ) + 2) ≤ T - t := div_le_self (sub_nonneg.mpr ht.2.le) h1
      exact ⟨⟨by linarith [ht.1], by linarith⟩, ne_of_gt (lt_add_of_pos_right t hpos)⟩
    have hseq_tend : Tendsto seq atTop (𝓝[Icc (0 : ℝ) T \ {t}] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hmem)
      simpa [seq] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    refine le_of_tendsto (htend.abs.comp hseq_tend) (Eventually.of_forall fun n ↦ ?_)
    have hsl := (hK x hx).dist_le_mul (seq n) (hmem n).1 t (Ioo_subset_Icc_self ht)
    rw [Real.dist_eq, Real.dist_eq] at hsl
    have hne : 0 < |seq n - t| := abs_pos.mpr (sub_ne_zero.mpr (hmem n).2)
    simp only [Function.comp_apply, slope_def_field, abs_div]
    exact (div_le_iff₀ hne).mpr hsl
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, abs_zero]
    exact K.2

private lemma measurable_totalLoadCurve_of_pushforward {L T : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)}
    {μ : FiniteMeasure (Ioc (0 : ℝ) T)} :
    Measurable (totalLoadCurve (lagrangianSolution hα hT ρ₀ μ)) ∧
      IntegrableOn (totalLoadCurve (lagrangianSolution hα hT ρ₀ μ)) (Icc 0 T) := by
  let Φ := lagrangianSolution hα hT ρ₀ μ
  let ξ := lagrangianCharCurve hα hT ρ₀ μ
  let E : Set (ℝ × Ioc (0 : ℝ) T) :=
    {p | (p.2 : ℝ) ≤ p.1 ∧ IccExtend hT ξ p.1 - IccExtend hT ξ (p.2 : ℝ) < 1}
  have hE : MeasurableSet E :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet.inter
      (isOpen_lt (((ξ.IccExtend hT).continuous.comp continuous_fst).sub
        ((ξ.IccExtend hT).continuous.comp (continuous_subtype_val.comp continuous_snd)))
        continuous_const).measurableSet
  have hlint : Measurable fun s : ℝ ↦
      (∫⁻ r : Ioc (0 : ℝ) T, E.indicator (1 : ℝ × Ioc (0 : ℝ) T → ℝ≥0∞) (s, r)
        ∂(μ : Measure _)).toReal :=
    ((measurable_const.indicator hE).lintegral_prod_right').ennreal_toReal
  have hrem : Measurable fun s : ℝ ↦ remainingMass ρ₀ (1 - IccExtend hT ξ s) :=
    (measurable_remainingMass ρ₀).comp (measurable_const.sub (ξ.IccExtend hT).continuous.measurable)
  have heq : totalLoadCurve Φ =
      (Icc (0 : ℝ) T).indicator fun s ↦ remainingMass ρ₀ (1 - IccExtend hT ξ s) +
        (∫⁻ r : Ioc (0 : ℝ) T, E.indicator (1 : ℝ × Ioc (0 : ℝ) T → ℝ≥0∞) (s, r)
          ∂(μ : Measure _)).toReal := by
    ext s
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · rw [indicator_of_mem hs, totalLoadCurve_lagrangianSolution_eq hα hT ρ₀ μ hs]
      congr 1
      let S : Set (Ioc (0 : ℝ) T) :=
        {r | (r : ℝ) ≤ s ∧ IccExtend hT ξ s - IccExtend hT ξ r < 1}
      have hS_meas : MeasurableSet S :=
        hE.preimage (measurable_const.prodMk measurable_id)
      have hind :
          (fun r : Ioc (0 : ℝ) T ↦ E.indicator (1 : ℝ × Ioc (0 : ℝ) T → ℝ≥0∞) (s, r)) =
            S.indicator 1 :=
        funext fun r ↦ by
          by_cases hr : (r : ℝ) ≤ s ∧ IccExtend hT ξ s - IccExtend hT ξ r < 1
          · simp [E, S, hr]
          · simp [E, S, hr]
      rw [hind, measureReal_def, ← setLIntegral_one, ← lintegral_indicator hS_meas]
      rfl
    · rw [indicator_of_notMem hs, totalLoadCurve_of_notMem Φ hs]
  have hmeas : Measurable (totalLoadCurve Φ) := by
    rw [heq]; exact (hrem.add hlint).indicator measurableSet_Icc
  have hbd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖totalLoadCurve Φ t‖ ≤ stateMass ρ₀ + influxMass μ := by
    rw [totalLoadCurve_lagrangianSolution_eq hα hT ρ₀ μ ht, Real.norm_of_nonneg
      (add_nonneg (remainingMass_nonneg _ _) measureReal_nonneg)]
    exact add_le_add (remainingMass_le_stateMass _ _)
      (by rw [influxMass_def]; exact measureReal_mono (subset_univ _))
  refine ⟨hmeas, IntegrableOn.mono_set ?_ (subset_refl _)⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable.restrict (stateMass ρ₀ + influxMass μ)
    (ae_restrict_of_forall_mem measurableSet_Icc hbd)

private lemma integrable_indicator_continuousOn_comp {α : Type*} [MeasurableSpace α]
    {m : Measure α} [IsFiniteMeasure m] {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) :
    Integrable (fun a ↦ (Ico (0 : ℝ) 1).indicator f (g a)) m := by
  let gbar : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator fun z ↦ f (projIcc 0 1 zero_le_one z)
  have hgbar_meas : Measurable gbar :=
    (hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun z ↦ (projIcc 0 1 zero_le_one z).2).measurable.indicator measurableSet_Ico
  have hgbar_eq (y : ℝ) : (Ico (0 : ℝ) 1).indicator f y = gbar y :=
    congr_fun (indicator_congr fun z hz ↦ by
      rw [projIcc_of_mem zero_le_one (Ico_subset_Icc_self hz)]) y
  simp_rw [hgbar_eq]
  refine Integrable.of_bound (hgbar_meas.comp hg).aestronglyMeasurable C (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : g a ∈ Ico (0 : ℝ) 1
  · dsimp [gbar]; rw [indicator_of_mem hx, projIcc_of_mem zero_le_one (Ico_subset_Icc_self hx)]
    exact hC _ (Ico_subset_Icc_self hx)
  · dsimp [gbar]; rw [indicator_of_notMem hx, abs_zero]; exact hC0

private lemma lipschitzOnWith_one_of_sub_bounds {u : ℝ → ℝ} {a b vMin : ℝ} (hv_pos : 0 < vMin)
    (hu_bd : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      vMin * (t - s) ≤ u t - u s ∧ u t - u s ≤ t - s) :
    LipschitzOnWith 1 u (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total t₁ t₂ with hle | hle
  · have hb12 := hu_bd t₁ t₂ ht₁ ht₂ hle
    rw [abs_sub_comm, abs_of_nonneg ((mul_nonneg hv_pos.le (sub_nonneg.mpr hle)).trans hb12.1),
      abs_sub_comm t₁, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hb12.2
  · have hb21 := hu_bd t₂ t₁ ht₂ ht₁ hle
    rw [abs_of_nonneg ((mul_nonneg hv_pos.le (sub_nonneg.mpr hle)).trans hb21.1),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hb21.2

private lemma continuousOn_of_sub_bounds {u : ℝ → ℝ} {a b vMin : ℝ} (hv_pos : 0 < vMin)
    (hu_bd : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      vMin * (t - s) ≤ u t - u s ∧ u t - u s ≤ t - s) :
    ContinuousOn u (Icc a b) :=
  (lipschitzOnWith_one_of_sub_bounds hv_pos hu_bd).continuousOn

private lemma lipschitzOnWith_weakTest_comp {T a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T)
    (h0T : 0 ≤ T) {φ : ℝ → ℝ → ℝ} (hφ : IsWeakTestFunction T φ) {u : ℝ → ℝ}
    (hu_sub : ∀ t ∈ Icc a b, u t ∈ Icc (0 : ℝ) 1) (hu_lip : LipschitzOnWith 1 u (Icc a b)) :
    ∃ L_g : ℝ≥0, LipschitzOnWith L_g (fun t ↦ φ t (u t)) (Icc a b) := by
  obtain ⟨K, hK, _⟩ := isWeakTestFunction_deriv_time_bound hφ
  obtain ⟨Mx, hMx0, _, hMx⟩ := isWeakTestFunction_spatial_lipschitz h0T hφ
  let L_g : ℝ≥0 := ⟨(K : ℝ) + Mx, add_nonneg K.2 hMx0⟩
  refine ⟨L_g, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have ht₁T : t₁ ∈ Icc (0 : ℝ) T := ⟨ha0.trans ht₁.1, ht₁.2.trans hbT⟩
  have ht₂T : t₂ ∈ Icc (0 : ℝ) T := ⟨ha0.trans ht₂.1, ht₂.2.trans hbT⟩
  have hu₁ := hu_sub t₁ ht₁; have hu₂ := hu_sub t₂ ht₂
  have hht : |φ t₁ (u t₁) - φ t₂ (u t₁)| ≤ (K : ℝ) * |t₁ - t₂| := by
    simpa [Real.dist_eq] using (hK (u t₁) hu₁).dist_le_mul t₁ ht₁T t₂ ht₂T
  have hhx : |φ t₂ (u t₁) - φ t₂ (u t₂)| ≤ Mx * |u t₁ - u t₂| :=
    hMx t₂ ht₂T (u t₁) hu₁ (u t₂) hu₂
  have hhu : |u t₁ - u t₂| ≤ |t₁ - t₂| := by
    simpa [Real.dist_eq] using hu_lip.dist_le_mul t₁ ht₁ t₂ ht₂
  calc dist (φ t₁ (u t₁)) (φ t₂ (u t₂))
      = |φ t₁ (u t₁) - φ t₂ (u t₂)| := Real.dist_eq _ _
    _ ≤ |φ t₁ (u t₁) - φ t₂ (u t₁)| + |φ t₂ (u t₁) - φ t₂ (u t₂)| := abs_sub_le _ _ _
    _ ≤ (K : ℝ) * |t₁ - t₂| + Mx * |t₁ - t₂| :=
        add_le_add hht (hhx.trans (mul_le_mul_of_nonneg_left hhu hMx0))
    _ = (L_g : ℝ) * dist t₁ t₂ := by
        rw [Real.dist_eq]; change (K : ℝ) * |t₁ - t₂| + Mx * |t₁ - t₂| = ((K : ℝ) + Mx) * |t₁ - t₂|
        ring

private lemma exists_exitTime_of_sub_bounds {u : ℝ → ℝ} {a τ vMin : ℝ} (haτ : a ≤ τ)
    (hv_pos : 0 < vMin) (hua : u a ∈ Ico (0 : ℝ) 1)
    (hu_bd : ∀ s t, s ∈ Icc a τ → t ∈ Icc a τ → s ≤ t →
      vMin * (t - s) ≤ u t - u s ∧ u t - u s ≤ t - s) :
    ∃ b ∈ Icc a τ,
      (∀ t ∈ Ico a b, u t ∈ Ico (0 : ℝ) 1) ∧
      (∀ t ∈ Icc a b, u t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioc b τ, 1 < u t) ∧
      (u τ < 1 → b = τ) ∧
      (1 ≤ u τ → u b = 1) := by
  have hu_cont : ContinuousOn u (Icc a τ) := continuousOn_of_sub_bounds hv_pos hu_bd
  have hu_nonneg (t : ℝ) (ht : t ∈ Icc a τ) : 0 ≤ u t := by
    have := (hu_bd a t ⟨le_rfl, haτ⟩ ht ht.1).1
    nlinarith [hua.1, ht.1]
  by_cases huτ : u τ < 1
  · refine ⟨τ, right_mem_Icc.mpr haτ, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ by linarith [ht.1, ht.2], fun _ ↦ rfl, fun h1 ↦ absurd huτ h1.not_gt⟩
    · have := (hu_bd t τ ⟨ht.1, ht.2.le⟩ (right_mem_Icc.mpr haτ) ht.2.le).1
      exact ⟨hu_nonneg t ⟨ht.1, ht.2.le⟩, by nlinarith [ht.2]⟩
    · have := (hu_bd t τ ht (right_mem_Icc.mpr haτ) ht.2).1
      exact ⟨hu_nonneg t ht, by nlinarith [ht.2]⟩
  · have h1le : 1 ≤ u τ := not_lt.mp huτ
    obtain ⟨b, hb, hbu⟩ := intermediate_value_Icc haτ hu_cont ⟨hua.2.le, h1le⟩
    refine ⟨b, hb, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun hlt ↦ absurd hlt h1le.not_gt, fun _ ↦ hbu⟩
    · have := (hu_bd t b ⟨ht.1, ht.2.le.trans hb.2⟩ hb ht.2.le).1
      exact ⟨hu_nonneg t ⟨ht.1, ht.2.le.trans hb.2⟩, by nlinarith [ht.2]⟩
    · have := (hu_bd t b ⟨ht.1, ht.2.trans hb.2⟩ hb ht.2).1
      exact ⟨hu_nonneg t ⟨ht.1, ht.2.trans hb.2⟩, by nlinarith [ht.2]⟩
    · have := (hu_bd b t hb ⟨hb.1.trans ht.1.le, ht.2⟩ ht.1.le).1
      nlinarith [ht.1]

private lemma hasDerivAt_comp_trajectory_before_exit {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsWeakTestFunction T φ) {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T) (_hab : a < b)
    {u : ℝ → ℝ} (hu_sub : ∀ t ∈ Icc a b, u t ∈ Icc (0 : ℝ) 1)
    (hu_lip : LipschitzOnWith 1 u (Icc a b)) :
    let g : ℝ → ℝ := fun t ↦ φ t (u t)
    ∀ t ∈ Ioo a b, ∀ v g' : ℝ,
      HasDerivAt u v t → HasDerivAt g g' t →
      HasDerivAt (fun s ↦ φ s (u t)) (g' - v * derivWithin (φ t) (Icc 0 1) (u t)) t := by
  intro g t ht v g' huv hg'
  let x := u t
  let dx := derivWithin (φ t) (Icc 0 1) x
  have htT : t ∈ Ioo (0 : ℝ) T := ⟨ha0.trans_lt ht.1, ht.2.trans_le hbT⟩
  have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htT
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := hu_sub t (Ioo_subset_Icc_self ht)
  rw [hasDerivAt_iff_tendsto]
  have h1 : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖g s - g t - (s - t) * g'‖) (𝓝 t) (𝓝 0) :=
    hasDerivAt_iff_tendsto.mp hg'
  have h2 : Tendsto (fun s ↦ (u s - x) / (s - t)) (𝓝[≠] t) (𝓝 v) := by
    have h2' : Tendsto (fun s ↦ slope u t s) (𝓝[≠] t) (𝓝 v) := huv.tendsto_slope
    simpa only [slope_def_field, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div] using h2'
  have hcont_dx : ContinuousWithinAt (fun p : ℝ × ℝ ↦ derivWithin (φ p.1) (Icc 0 1) p.2)
      (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) (t, x) := hφ.2.2.1 (t, x) ⟨htIcc, hxIcc⟩
  have hmain : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖(φ s (u s) - φ s x) - (s - t) * (v * dx)‖)
      (𝓝[≠] t) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hdx_near⟩ :=
      Metric.continuousWithinAt_iff.mp hcont_dx (ε / 2) (half_pos hε)
    have hv_event : ∀ᶠ s in 𝓝[≠] t, dist ((u s - x) / (s - t)) v < (ε / 2) / (|dx| + 1) :=
      Metric.tendsto_nhds.mp h2 _ (div_pos (half_pos hε) (by positivity))
    have hIoo : Ioo a b ∈ 𝓝[≠] t := nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)
    have hball₁ : Metric.ball t δ₁ ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ₁)
    filter_upwards [hIoo, hball₁, hv_event, self_mem_nhdsWithin]
      with s hs_ab hs_ball hv_lt hne
    have hs_Icc_ab : s ∈ Icc a b := Ioo_subset_Icc_self hs_ab
    have hs_T : s ∈ Icc (0 : ℝ) T := ⟨ha0.trans hs_Icc_ab.1, hs_Icc_ab.2.trans hbT⟩
    have hus_Icc : u s ∈ Icc (0 : ℝ) 1 := hu_sub s hs_Icc_ab
    have h_u_diff : |u s - x| ≤ |s - t| := by
      simpa [Real.dist_eq] using hu_lip.dist_le_mul s hs_Icc_ab t (Ioo_subset_Icc_self ht)
    have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hsub_in : uIcc x (u s) ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hxIcc hus_Icc
    have hmv : |(φ s (u s) - dx * u s) - (φ s x - dx * x)| ≤ (ε / 2) * |u s - x| := by
      refine (convex_uIcc x (u s)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun y ↦ derivWithin (φ s) (Icc 0 1) y - dx)
        (fun y hy ↦ (((hφ.2.1 s hs_T y (hsub_in hy)).hasDerivWithinAt.mono hsub_in).sub
          ((hasDerivWithinAt_id y _).const_mul dx)).congr_deriv (by ring))
        (fun y hy ↦ ?_) left_mem_uIcc right_mem_uIcc
      have hy_dist : |y - x| ≤ |u s - x| := by
        rcases le_total x (u s) with hle | hle
        · rw [uIcc_of_le hle] at hy
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hy.2]
        · rw [uIcc_of_ge hle] at hy
          rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hy.1]
      have hdist_p : dist (s, y) (t, x) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        have hst_lt : dist s t < δ₁ := hs_ball
        refine ⟨hst_lt, ?_⟩
        rw [Real.dist_eq] at hst_lt ⊢
        exact hy_dist.trans_lt (h_u_diff.trans_lt hst_lt)
      rw [Real.norm_eq_abs]
      exact (hdx_near ⟨hs_T, hsub_in hy⟩ hdist_p).le
    have hsplit : (φ s (u s) - φ s x) - (s - t) * (v * dx) =
        ((φ s (u s) - dx * u s) - (φ s x - dx * x)) +
          (s - t) * (((u s - x) / (s - t) - v) * dx) := by
      have hne' : s - t ≠ 0 := sub_ne_zero.mpr hne
      field_simp; ring
    have hv_lt' : |(u s - x) / (s - t) - v| < (ε / 2) / (|dx| + 1) := by
      rwa [Real.dist_eq] at hv_lt
    have hsec : |((u s - x) / (s - t) - v) * dx| < ε / 2 := by
      rw [abs_mul]
      calc |(u s - x) / (s - t) - v| * |dx|
          ≤ |(u s - x) / (s - t) - v| * (|dx| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < ((ε / 2) / (|dx| + 1)) * (|dx| + 1) := mul_lt_mul_of_pos_right hv_lt' (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)), hsplit]
    have htri := abs_add_le ((φ s (u s) - dx * u s) - (φ s x - dx * x))
      ((s - t) * (((u s - x) / (s - t) - v) * dx))
    rw [abs_mul] at htri
    calc |s - t|⁻¹ * |((φ s (u s) - dx * u s) - (φ s x - dx * x)) +
            (s - t) * (((u s - x) / (s - t) - v) * dx)|
        ≤ |s - t|⁻¹ * (|((φ s (u s) - dx * u s) - (φ s x - dx * x))| +
            |s - t| * |((u s - x) / (s - t) - v) * dx|) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ |s - t|⁻¹ * ((ε / 2) * |u s - x| + |s - t| * |((u s - x) / (s - t) - v) * dx|) := by
          gcongr
      _ ≤ |s - t|⁻¹ * ((ε / 2) * |s - t| + |s - t| * |((u s - x) / (s - t) - v) * dx|) := by
          gcongr
      _ = (ε / 2) + |((u s - x) / (s - t) - v) * dx| := by
          field_simp [hst_pos.ne']
      _ < ε / 2 + ε / 2 := by linarith [hsec]
      _ = ε := add_halves ε
  have h1_nhds : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖g s - g t - (s - t) * g'‖) (𝓝[≠] t) (𝓝 0) :=
    h1.mono_left nhdsWithin_le_nhds
  have hdiff_tend : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖φ s x - φ t x - (s - t) * (g' - v * dx)‖)
      (𝓝[≠] t) (𝓝 0) := by
    have hsum := h1_nhds.add hmain
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum
    filter_upwards with s
    have halg : φ s x - φ t x - (s - t) * (g' - v * dx) =
        (g s - g t - (s - t) * g') - ((φ s (u s) - φ s x) - (s - t) * (v * dx)) := by
      dsimp [g, x]; ring
    rw [halg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg _))
  have hmem0 :
      (fun s ↦ ‖s - t‖⁻¹ * ‖φ s (u t) - φ t (u t) - (s - t) • (g' - v * derivWithin (φ t)
        (Icc 0 1) (u t))‖) t = 0 := by simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hdiff_tend ε hε)
  filter_upwards [hev] with s hs
  by_cases hst : s = t
  · subst hst; simpa [hmem0] using hε
  · simpa only [smul_eq_mul] using hs hst

private lemma weakChainRule_trajectory {T : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : IsWeakTestFunction T φ)
    {a τ : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ) (hτT : τ ≤ T)
    {u v : ℝ → ℝ} (hu_a : u a ∈ Ico (0 : ℝ) 1) (hv_min : ℝ) (hv_pos : 0 < hv_min)
    (hu_bd : ∀ s t, s ∈ Icc a τ → t ∈ Icc a τ → s ≤ t →
      hv_min * (t - s) ≤ u t - u s ∧ u t - u s ≤ t - s)
    (hu_deriv : ∀ᵐ t ∂(volume.restrict (Icc a τ)), HasDerivAt u (v t) t) :
    ∫ t in Ioc a τ,
      (Ico (0 : ℝ) 1).indicator
        (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t + v t * derivWithin (φ t) (Icc 0 1) x)
        (u t) =
      (Ico (0 : ℝ) 1).indicator (φ τ) (u τ) - φ a (u a) := by
  rcases haτ.eq_or_lt with rfl | halt
  · simp [hu_a]
  have h0T : 0 ≤ T := (ha0.trans haτ).trans hτT
  obtain ⟨b, hb_mem, h_before, h_exit, h_after, h_lt1, h_ge1⟩ :=
    exists_exitTime_of_sub_bounds haτ hv_pos hu_a hu_bd
  have h_end_eq : (Ico (0 : ℝ) 1).indicator (φ τ) (u τ) = φ b (u b) := by
    by_cases huτ : u τ < 1
    · have hu0 : 0 ≤ u τ := by
        have := (hu_bd a τ ⟨le_rfl, haτ⟩ (right_mem_Icc.mpr haτ) haτ).1
        nlinarith [hu_a.1, haτ]
      rw [h_lt1 huτ, indicator_of_mem (s := Ico (0 : ℝ) 1) ⟨hu0, huτ⟩]
    · have h1le : 1 ≤ u τ := not_lt.mp huτ
      rw [indicator_of_notMem (s := Ico (0 : ℝ) 1) (fun hmem ↦ h1le.not_gt hmem.2),
        h_ge1 h1le, hφ.1 b ⟨ha0.trans hb_mem.1, hb_mem.2.trans hτT⟩]
  have hu_lip_ab : LipschitzOnWith 1 u (Icc a b) :=
    lipschitzOnWith_one_of_sub_bounds hv_pos fun s t hs ht hle ↦
      hu_bd s t ⟨hs.1, hs.2.trans hb_mem.2⟩ ⟨ht.1, ht.2.trans hb_mem.2⟩ hle
  obtain ⟨L_g, hg_lip⟩ :=
    lipschitzOnWith_weakTest_comp ha0 (hb_mem.2.trans hτT) h0T hφ h_exit hu_lip_ab
  rcases hb_mem.1.eq_or_lt with hab_eq | hab_lt
  · rw [h_end_eq, ← hab_eq, sub_self]
    have hae_out : ∀ᵐ t ∂(volume.restrict (Ioc a τ)),
        (Ico (0 : ℝ) 1).indicator
          (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
            v t * derivWithin (φ t) (Icc 0 1) x) (u t) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hgt := h_after t ⟨by linarith [ht.1, hab_eq], ht.2⟩
      exact indicator_of_notMem (s := Ico (0 : ℝ) 1) (fun hmem ↦ hgt.not_ge hmem.2.le) _
    rw [integral_congr_ae hae_out, integral_zero]
  have hg_AC : AbsolutelyContinuousOnInterval (fun t ↦ φ t (u t)) a b := by
    rw [show Icc a b = uIcc a b from (uIcc_of_le hab_lt.le).symm] at hg_lip
    exact hg_lip.absolutelyContinuousOnInterval
  have hae_g : ∀ᵐ t, t ∈ uIcc a b → DifferentiableAt ℝ (fun t ↦ φ t (u t)) t :=
    hg_AC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hae_u : ∀ᵐ t, t ∈ Icc a τ → HasDerivAt u (v t) t :=
    (ae_restrict_iff' measurableSet_Icc).mp hu_deriv
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      (Ico (0 : ℝ) 1).indicator
        (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
          v t * derivWithin (φ t) (Icc 0 1) x) (u t) =
      deriv (fun s ↦ φ s (u s)) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_g, hae_u, compl_mem_ae_iff.mpr (measure_singleton b)]
      with t hgt hut hne htb
    have ht_Ioo : t ∈ Ioo a b := ⟨htb.1, lt_of_le_of_ne htb.2 hne⟩
    have ht_ab : t ∈ uIcc a b := uIcc_of_le hab_lt.le ▸ Ioo_subset_Icc_self ht_Ioo
    have ht_τ : t ∈ Icc a τ := ⟨htb.1.le, htb.2.trans hb_mem.2⟩
    have hdt := hasDerivAt_comp_trajectory_before_exit hφ ha0 (hb_mem.2.trans hτT) hab_lt
      h_exit hu_lip_ab t ht_Ioo (v t) (deriv (fun s ↦ φ s (u s)) t) (hut ht_τ)
      (hgt ht_ab).hasDerivAt
    have hdt_eq : derivWithin (fun s ↦ φ s (u t)) (Icc 0 T) t =
        deriv (fun s ↦ φ s (u s)) t - v t * derivWithin (φ t) (Icc 0 1) (u t) :=
      hdt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (ha0.trans_lt (hab_lt.trans_le (hb_mem.2.trans hτT))) t
          ⟨(ha0.trans_lt ht_Ioo.1).le, ht_Ioo.2.le.trans (hb_mem.2.trans hτT)⟩)
    rw [indicator_of_mem (h_before t ⟨ht_Ioo.1.le, ht_Ioo.2⟩), hdt_eq]
    ring
  have hsplit : Ioc a τ = Ioc a b ∪ Ioc b τ := (Ioc_union_Ioc_eq_Ioc hb_mem.1 hb_mem.2).symm
  have hdisj : Disjoint (Ioc a b) (Ioc b τ) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1]
  have hI_ab : IntegrableOn (deriv (fun s ↦ φ s (u s))) (Ioc a b) :=
    (hg_AC.intervalIntegrable_deriv_of_finiteDimensional).1
  have hI_ind_ab : IntegrableOn (fun t ↦ (Ico (0 : ℝ) 1).indicator
      (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
        v t * derivWithin (φ t) (Icc 0 1) x) (u t)) (Ioc a b) :=
    hI_ab.congr_fun_ae (Filter.Eventually.mono hae_Ioo fun _ h ↦ h.symm)
  have hae_zero_after : ∀ᵐ t ∂(volume.restrict (Ioc b τ)),
      (Ico (0 : ℝ) 1).indicator
        (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
          v t * derivWithin (φ t) (Icc 0 1) x) (u t) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hgt := h_after t ht
    exact indicator_of_notMem (s := Ico (0 : ℝ) 1) (fun hmem ↦ hgt.not_ge hmem.2.le) _
  have hI_ind_after : IntegrableOn (fun t ↦ (Ico (0 : ℝ) 1).indicator
      (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
        v t * derivWithin (φ t) (Icc 0 1) x) (u t)) (Ioc b τ) :=
    (integrableOn_zero.congr_fun_ae (Filter.Eventually.mono hae_zero_after fun _ h ↦ h.symm))
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hI_ind_ab hI_ind_after,
    integral_congr_ae hae_zero_after, integral_zero, add_zero, integral_congr_ae hae_Ioo,
    ← intervalIntegral.integral_of_le hab_lt.le,
    hg_AC.integral_deriv_eq_sub_of_finiteDimensional, h_end_eq]

/-- Weak chain rule along Lagrangian trajectories strictly prior to exit: for fixed data `(ρ₀, μ)`,
fixed `φ` satisfying `IsWeakTestFunction T φ`, and fixed `x₀ : Ico 0 1`, at almost every
`t ∈ [0, T]` with `lagrangianSemiflow ... t 0 x₀ < 1`, `s ↦ φ s (X s 0 x₀)` is differentiable at
`t` with derivative equal to
`derivWithin (fun s ↦ φ s (X t 0 x₀)) (Icc 0 T) t +
  α (totalLoadCurve (lagrangianSolution hα hT ρ₀ μ) t) *
    derivWithin (φ t) (Icc 0 1) (X t 0 x₀)`. -/
theorem weakChainRule_lagrangianSemiflow {L T : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    {φ : ℝ → ℝ → ℝ} (hφ : IsWeakTestFunction T φ) (x₀ : Ico (0 : ℝ) 1) :
    let Φ := lagrangianSolution hα hT ρ₀ μ
    let X := lagrangianSemiflow hα hT ρ₀ μ
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      X t 0 (x₀ : ℝ) < 1 →
        HasDerivAt (fun s ↦ φ s (X s 0 (x₀ : ℝ)))
          (derivWithin (fun s ↦ φ s (X t 0 (x₀ : ℝ))) (Icc 0 T) t +
            α (totalLoadCurve Φ t) * derivWithin (φ t) (Icc 0 1) (X t 0 (x₀ : ℝ))) t := by
  intro Φ X
  rcases hT.eq_or_lt with rfl | hTpos
  · have hvol : (volume.restrict (Icc (0 : ℝ) 0)) = 0 := by
      rw [Icc_self, Measure.restrict_eq_zero, measure_singleton]
    rw [hvol, ae_zero]; simp
  let ξ := lagrangianCharCurve hα hT ρ₀ μ
  let u : ℝ → ℝ := fun s ↦ X s 0 (x₀ : ℝ)
  have hu_eq (s : ℝ) : u s = (x₀ : ℝ) + IccExtend hT ξ s := by
    rw [show u s = lagrangianSemiflow hα hT ρ₀ μ s 0 (x₀ : ℝ) from rfl, lagrangianSemiflow_def,
      IccExtend_of_mem hT ξ (left_mem_Icc.mpr hT), lagrangianCharCurve_zero, sub_zero]
  have hu0 : u 0 = x₀ := by
    rw [hu_eq, IccExtend_of_mem hT ξ (left_mem_Icc.mpr hT), lagrangianCharCurve_zero, add_zero]
  have hv_pos : 0 < vmin α ρ₀ μ := hα.vmin_pos ρ₀ μ
  have hu_bd (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hle : s ≤ t) :
      vmin α ρ₀ μ * (t - s) ≤ u t - u s ∧ u t - u s ≤ t - s := by
    rw [hu_eq, hu_eq, IccExtend_of_mem hT ξ hs, IccExtend_of_mem hT ξ ht]
    simpa [sub_sub_sub_cancel_left] using
      lagrangianCharCurve_sub_bounds hα hT ρ₀ μ (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) hle
  obtain ⟨b, hb_mem, _, hb_lt_one, h_after, h_ltT, h_ge1⟩ :=
    exists_exitTime_of_sub_bounds hT hv_pos (hu0 ▸ x₀.2) hu_bd
  have hbu_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := le_antisymm (not_lt.mp hb0) hb_mem.1
    by_cases huT : u T < 1
    · linarith [h_ltT huT]
    · have hb1 := h_ge1 (not_lt.mp huT)
      rw [hb_eq, hu0] at hb1
      linarith [x₀.2.2]
  have hu_lip_0b : LipschitzOnWith 1 u (Icc 0 b) :=
    lipschitzOnWith_one_of_sub_bounds hv_pos fun s t hs ht hle ↦
      hu_bd s t ⟨hs.1, hs.2.trans hb_mem.2⟩ ⟨ht.1, ht.2.trans hb_mem.2⟩ hle
  obtain ⟨L_g, hg_lip⟩ :=
    lipschitzOnWith_weakTest_comp le_rfl hb_mem.2 hT hφ hb_lt_one hu_lip_0b
  have hg_AC : AbsolutelyContinuousOnInterval (fun t ↦ φ t (u t)) 0 b := by
    rw [show Icc 0 b = uIcc 0 b from (uIcc_of_le hbu_pos.le).symm] at hg_lip
    exact hg_lip.absolutelyContinuousOnInterval
  have hae_ξ := (ae_restrict_iff' measurableSet_Icc).mp
    (lagrangianCharCurve_ae_hasDerivAt hα hT ρ₀ μ)
  have hae_g := hg_AC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_ξ, hae_g, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
    compl_mem_ae_iff.mpr (measure_singleton T)] with t hξt hgt hne0 hneT ht_Icc hult
  have ht_Ioo_T : t ∈ Ioo (0 : ℝ) T :=
    ⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm hne0), lt_of_le_of_ne ht_Icc.2 hneT⟩
  have htb : t ≤ b := by
    by_contra hnb
    exact hult.not_gt (h_after t ⟨not_le.mp hnb, ht_Icc.2⟩)
  have ht_Ioo_b : t ∈ Ioo 0 b := by
    rcases htb.eq_or_lt with rfl | hlt
    · exfalso
      by_cases huT : u T < 1
      · exact ht_Ioo_T.2.ne (h_ltT huT)
      · exact hult.ne (h_ge1 (not_lt.mp huT))
    · exact ⟨ht_Ioo_T.1, hlt⟩
  have hu_deriv : HasDerivAt u (α (totalLoadCurve Φ t)) t := by
    rw [show u = fun s ↦ (x₀ : ℝ) + IccExtend hT ξ s from funext hu_eq]
    exact (hξt ht_Icc).const_add (x₀ : ℝ)
  have hg_diff : DifferentiableAt ℝ (fun s ↦ φ s (u s)) t :=
    hgt (uIcc_of_le hbu_pos.le ▸ Ioo_subset_Icc_self ht_Ioo_b)
  have hdt := hasDerivAt_comp_trajectory_before_exit hφ le_rfl hb_mem.2 hbu_pos
    hb_lt_one hu_lip_0b t ht_Ioo_b (α (totalLoadCurve Φ t)) (deriv (fun s ↦ φ s (u s)) t)
    hu_deriv hg_diff.hasDerivAt
  have hdt_eq : derivWithin (fun s ↦ φ s (u t)) (Icc 0 T) t =
      deriv (fun s ↦ φ s (u s)) t -
        α (totalLoadCurve Φ t) * derivWithin (φ t) (Icc 0 1) (u t) :=
    hdt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hTpos t ht_Icc)
  have hrhs : derivWithin (fun s ↦ φ s (u t)) (Icc 0 T) t +
      α (totalLoadCurve Φ t) * derivWithin (φ t) (Icc 0 1) (u t) =
      deriv (fun s ↦ φ s (u s)) t := by
    rw [hdt_eq]; ring
  rw [hrhs]; exact hg_diff.hasDerivAt

/-- Every Lagrangian solution of the nonlocal conservation law is a measure-valued weak
solution. -/
theorem IsLagrangianSolution.isWeakSolution {α : ℝ → ℝ} {L T : ℝ} (hα : IsVelocityLaw α L)
    {ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)} {μ : FiniteMeasure (Ioc (0 : ℝ) T)}
    {Φ : Icc (0 : ℝ) T → FiniteMeasure (Ico (0 : ℝ) 1)}
    (hΦ : IsLagrangianSolution α T ρ₀ μ Φ) :
    IsWeakSolution α T ρ₀ μ Φ := by
  by_cases hT : 0 ≤ T
  · obtain rfl : Φ = lagrangianSolution hα hT ρ₀ μ := lagrangianSolution_unique hα hT hΦ
    set Φ := lagrangianSolution hα hT ρ₀ μ
    set X := lagrangianSemiflow hα hT ρ₀ μ
    set ξ := lagrangianCharCurve hα hT ρ₀ μ
    set W := totalLoadCurve Φ
    obtain ⟨hW_meas, hW_int⟩ := measurable_totalLoadCurve_of_pushforward hα hT
    refine ⟨hW_int, fun τ φ hφ ↦ ?_⟩
    rcases (τ.2.1).eq_or_lt with hτ0 | hτ_pos
    · have hτ_sub : τ = ⟨0, left_mem_Icc.mpr hT⟩ := Subtype.ext hτ0.symm
      subst hτ_sub
      have hemp₂ :
          {t : Ioc (0 : ℝ) T | (t : ℝ) ≤ ((⟨0, left_mem_Icc.mpr hT⟩ : Icc (0 : ℝ) T) : ℝ)} =
            ∅ := by
        ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [s.2.1]
      simp [hemp₂, Φ, lagrangianSolution_apply_zero]
    obtain ⟨K, _, hK_bd⟩ := isWeakTestFunction_deriv_time_bound hφ
    obtain ⟨Mx, hMx0, hMx_bd, _⟩ := isWeakTestFunction_spatial_lipschitz hT hφ
    obtain ⟨Cφ, hCφ0, hCφ_bd⟩ := isWeakTestFunction_bound hT hφ
    let φ_all (x t : ℝ) : ℝ := φ (projIcc 0 T hT t) (projIcc 0 1 zero_le_one x)
    have hφ_all_cont : Continuous φ_all.uncurry := by
      have harg : Continuous fun p : ℝ × ℝ ↦
          ((projIcc 0 T hT p.2 : ℝ), (projIcc 0 1 zero_le_one p.1 : ℝ)) :=
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
      exact hφ.continuousOn_uncurry.comp_continuous harg
        fun p ↦ ⟨(projIcc 0 T hT p.2).2, (projIcc 0 1 zero_le_one p.1).2⟩
    have hdt_meas : Measurable fun p : ℝ × ℝ ↦ deriv (φ_all p.1) p.2 :=
      measurable_deriv_with_param hφ_all_cont
    let dx_all (p : ℝ × ℝ) : ℝ :=
      derivWithin (φ (projIcc 0 T hT p.1)) (Icc 0 1) (projIcc 0 1 zero_le_one p.2)
    have hdx_cont : Continuous dx_all := by
      have harg : Continuous fun p : ℝ × ℝ ↦
          ((projIcc 0 T hT p.1 : ℝ), (projIcc 0 1 zero_le_one p.2 : ℝ)) :=
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      exact hφ.2.2.1.comp_continuous harg
        fun p ↦ ⟨(projIcc 0 T hT p.1).2, (projIcc 0 1 zero_le_one p.2).2⟩
    have hα_cont : Continuous fun w : ℝ ↦ α (max 0 w) :=
      hα.continuousOn.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
    have hαW_meas : Measurable fun t : ℝ ↦ α (W t) := by
      have heq : (fun t : ℝ ↦ α (W t)) = fun t : ℝ ↦ α (max 0 (W t)) :=
        funext fun t ↦ by rw [max_eq_right (totalLoadCurve_nonneg Φ t)]
      rw [heq]; exact hα_cont.measurable.comp hW_meas
    let D (t x : ℝ) : ℝ :=
      (Ico (0 : ℝ) 1).indicator (fun y ↦ deriv (φ_all y) t + α (W t) * dx_all (t, y)) x
    have hD_meas : Measurable D.uncurry := by
      have h1 : Measurable fun p : ℝ × ℝ ↦ deriv (φ_all p.2) p.1 := hdt_meas.comp measurable_swap
      have h2 : Measurable fun p : ℝ × ℝ ↦ α (W p.1) := hαW_meas.comp measurable_fst
      have h3 : Measurable dx_all := hdx_cont.measurable
      have hind : D.uncurry = (Set.univ ×ˢ Ico (0 : ℝ) 1).indicator
          (fun p : ℝ × ℝ ↦ deriv (φ_all p.2) p.1 + α (W p.1) * dx_all p) := by
        ext p
        dsimp [D, uncurry]
        by_cases hp : p.2 ∈ Ico (0 : ℝ) 1
        · rw [indicator_of_mem hp, indicator_of_mem (⟨mem_univ p.1, hp⟩ : p ∈ Set.univ ×ˢ Ico 0 1)]
        · rw [indicator_of_notMem hp,
            indicator_of_notMem (fun h ↦ hp h.2 : p ∉ Set.univ ×ˢ Ico 0 1)]
      rw [hind]
      exact (h1.add (h2.mul h3)).indicator
        (MeasurableSet.univ.prod (measurableSet_Ico (a := (0 : ℝ)) (b := 1)))
    have hD_eq {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ Ico (0 : ℝ) 1) :
        D t x =
          derivWithin (fun s ↦ φ s x) (Icc 0 T) t + α (W t) * derivWithin (φ t) (Icc 0 1) x := by
      have hdt_eq : deriv (φ_all x) t = derivWithin (fun s ↦ φ s x) (Icc 0 T) t := by
        have hprojx : (projIcc 0 1 zero_le_one x : ℝ) = x :=
          congrArg Subtype.val (projIcc_of_mem zero_le_one (Ico_subset_Icc_self hx))
        have hev : φ_all x =ᶠ[𝓝 t] fun s ↦ φ s x := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          dsimp [φ_all]; rw [projIcc_of_mem hT (Ioo_subset_Icc_self hs), hprojx]
        rw [hev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      have hdx_eq : dx_all (t, x) = derivWithin (φ t) (Icc 0 1) x := by
        dsimp [dx_all]
        rw [projIcc_of_mem hT (Ioo_subset_Icc_self ht),
          projIcc_of_mem zero_le_one (Ico_subset_Icc_self hx)]
      dsimp [D]; rw [indicator_of_mem hx, hdt_eq, hdx_eq]
    have hD_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (x : ℝ) : |D t x| ≤ (K : ℝ) + Mx := by
      by_cases hx : x ∈ Ico (0 : ℝ) 1
      · rw [hD_eq ht hx]
        have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
        have hdt_bd := hK_bd t ht x hxIcc
        have hdx_bd := hMx_bd t (Ioo_subset_Icc_self ht) x hxIcc
        have hα_bd : |α (W t)| ≤ 1 := by
          rw [abs_of_pos (hα.pos (totalLoadCurve_nonneg Φ t))]
          exact hα.le_one (totalLoadCurve_nonneg Φ t)
        calc |derivWithin (fun s ↦ φ s x) (Icc 0 T) t + α (W t) * derivWithin (φ t) (Icc 0 1) x|
            ≤ |derivWithin (fun s ↦ φ s x) (Icc 0 T) t| +
                |α (W t)| * |derivWithin (φ t) (Icc 0 1) x| :=
              (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ (K : ℝ) + 1 * Mx :=
              add_le_add hdt_bd (mul_le_mul hα_bd hdx_bd (abs_nonneg _) zero_le_one)
          _ = (K : ℝ) + Mx := by rw [one_mul]
      · dsimp [D]; rw [indicator_of_notMem hx, abs_zero]; exact add_nonneg K.2 hMx0
    have h0e : IccExtend hT ξ 0 = 0 := by
      rw [IccExtend_of_mem hT ξ (left_mem_Icc.mpr hT), lagrangianCharCurve_zero]
    have hX_meas (t : ℝ) :
        Continuous (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) ∧
          Continuous (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0) :=
      ⟨by rw [show (fun x₀ : Ico (0 : ℝ) 1 ↦ X t 0 (x₀ : ℝ)) =
            fun x₀ : Ico (0 : ℝ) 1 ↦ (x₀ : ℝ) + IccExtend hT ξ t by
          ext x₀; dsimp only [X]; rw [lagrangianSemiflow_def, h0e, sub_zero]]
          exact continuous_subtype_val.add continuous_const,
       by rw [show (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0) =
            fun s : Ioc (0 : ℝ) T ↦ IccExtend hT ξ t - IccExtend hT ξ (s : ℝ) by
          ext s; dsimp only [X]; rw [lagrangianSemiflow_def, zero_add]]
          exact continuous_const.sub ((ξ.IccExtend hT).continuous.comp continuous_subtype_val)⟩
    have hX_joint₀ : Measurable fun p : ℝ × Ico (0 : ℝ) 1 ↦ (p.1, X p.1 0 (p.2 : ℝ)) :=
      measurable_fst.prodMk ((measurable_snd.subtype_coe.add
        ((ξ.IccExtend hT).continuous.measurable.comp measurable_fst)).sub_const _)
    have hX_joint₁ : Measurable fun p : ℝ × Ioc (0 : ℝ) T ↦ (p.1, X p.1 (p.2 : ℝ) 0) :=
      measurable_fst.prodMk
        (((continuous_const.add ((ξ.IccExtend hT).continuous.comp continuous_fst)).measurable).sub
          ((ξ.IccExtend hT).continuous.measurable.comp measurable_snd.subtype_coe))
    have hIoo_fin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) τ)) :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have h_inner_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) τ) :
        (∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ φ s x) (Icc 0 T) t + α (W t) * derivWithin (φ t) (Icc 0 1) x)
          ∂(extendMeasureCurve Φ t)) =
        (∫ x₀ : Ico (0 : ℝ) 1, D t (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
          (∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t},
            D t (X t (s : ℝ) 0) ∂(μ : Measure _)) := by
      have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_le τ.2.2⟩
      have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htT
      rw [extendMeasureCurve_of_mem Φ htIcc]
      have hsub_eq :
          (fun x : Ico (0 : ℝ) 1 ↦ derivWithin (fun s ↦ φ s (x : ℝ)) (Icc 0 T) t +
            α (W t) * derivWithin (φ t) (Icc 0 1) (x : ℝ)) =
            fun x : Ico (0 : ℝ) 1 ↦ D t (x : ℝ) :=
        funext fun x ↦ (hD_eq htT x.2).symm
      rw [hsub_eq, show Φ ⟨t, htIcc⟩ = pushforwardState X ρ₀ μ t from rfl,
        pushforwardState_integral_coe (hX_meas t).1.measurable.aemeasurable
          (hX_meas t).2.measurable.aemeasurable
          (hD_meas.comp (measurable_const.prodMk measurable_subtype_coe))
          (fun x _ ↦ hD_bound htT x)]
      have hD_ind : (Ico (0 : ℝ) 1).indicator (D t) = D t := by
        ext y; by_cases hy : y ∈ Ico (0 : ℝ) 1
        · exact indicator_of_mem hy _
        · rw [indicator_of_notMem hy]; simp [D, hy]
      simp_rw [hD_ind]
    have hsplit_main :
        (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
          (derivWithin (fun s ↦ φ s x) (Icc 0 T) t + α (W t) * derivWithin (φ t) (Icc 0 1) x)
          ∂(extendMeasureCurve Φ t)) =
        (∫ t in Ioo (0 : ℝ) τ, ∫ x₀ : Ico (0 : ℝ) 1, D t (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
          (∫ t in Ioo (0 : ℝ) τ,
            ∫ s : Ioc (0 : ℝ) T, (if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0)
              ∂(μ : Measure _)) := by
      have heq_int :
          (∫ t in Ioc (0 : ℝ) τ, ∫ x : Ico (0 : ℝ) 1,
            (derivWithin (fun s ↦ φ s x) (Icc 0 T) t + α (W t) * derivWithin (φ t) (Icc 0 1) x)
            ∂(extendMeasureCurve Φ t)) =
          ∫ t in Ioo (0 : ℝ) τ,
            ((∫ x₀ : Ico (0 : ℝ) 1, D t (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
              (∫ s : Ioc (0 : ℝ) T, (if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0)
                ∂(μ : Measure _))) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [h_inner_eq t ht]
        congr 1
        rw [← integral_indicator
          (isClosed_le continuous_subtype_val continuous_const).measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hst : (s : ℝ) ≤ t <;> simp [hst]
      have h_int₁ : Integrable
          (fun t : ℝ ↦ ∫ x₀ : Ico (0 : ℝ) 1, D t (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _))
          (volume.restrict (Ioo 0 τ)) := by
        have hm : AEStronglyMeasurable
            (fun t : ℝ ↦ ∫ x₀ : Ico (0 : ℝ) 1, D t (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _))
            (volume.restrict (Ioo 0 τ)) :=
          ((hD_meas.comp hX_joint₀).aestronglyMeasurable.integral_prod_right').mono_measure
            Measure.restrict_le_self
        refine Integrable.of_bound hm (((K : ℝ) + Mx) * stateMass ρ₀) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_le τ.2.2⟩
        rw [Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ x₀ : Ico (0 : ℝ) 1, |D t (X t 0 (x₀ : ℝ))| ∂(ρ₀ : Measure _)
            ≤ ∫ _ : Ico (0 : ℝ) 1, ((K : ℝ) + Mx) ∂(ρ₀ : Measure _) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun x₀ ↦ hD_bound htT _)
          _ = ((K : ℝ) + Mx) * stateMass ρ₀ := by
              rw [integral_const, smul_eq_mul, stateMass_def, mul_comm]
      have h_int₂ : Integrable
          (fun t : ℝ ↦ ∫ s : Ioc (0 : ℝ) T,
            (if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) ∂(μ : Measure _))
          (volume.restrict (Ioo 0 τ)) := by
        have hm_all : Measurable fun p : ℝ × Ioc (0 : ℝ) T ↦
            if (p.2 : ℝ) ≤ p.1 then D p.1 (X p.1 (p.2 : ℝ) 0) else 0 :=
          (hD_meas.comp hX_joint₁).ite
            (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet
            measurable_const
        have hm : AEStronglyMeasurable
            (fun t : ℝ ↦ ∫ s : Ioc (0 : ℝ) T,
              (if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) ∂(μ : Measure _))
            (volume.restrict (Ioo 0 τ)) :=
          (hm_all.aestronglyMeasurable.integral_prod_right').mono_measure
            Measure.restrict_le_self
        refine Integrable.of_bound hm (((K : ℝ) + Mx) * influxMass μ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_le τ.2.2⟩
        rw [Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ s : Ioc (0 : ℝ) T,
              |if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0| ∂(μ : Measure _)
            ≤ ∫ _ : Ioc (0 : ℝ) T, ((K : ℝ) + Mx) ∂(μ : Measure _) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun s ↦ ?_)
              by_cases hst : (s : ℝ) ≤ t
              · simp [hst, hD_bound htT _]
              · simp only [hst, ↓reduceIte, abs_zero]
                exact add_nonneg K.2 hMx0
          _ = ((K : ℝ) + Mx) * influxMass μ := by
              rw [integral_const, smul_eq_mul, influxMass_def, mul_comm]
      exact heq_int.trans (integral_add h_int₁ h_int₂)
    have hD_traj {a : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ) (y₀ : ℝ) (hy₀ : y₀ ∈ Ico (0 : ℝ) 1) :
        ∫ t in Ioo a τ, D t (X t a y₀) =
          (Ico (0 : ℝ) 1).indicator (φ τ) (X τ a y₀) - φ a y₀ := by
      have hae_ξ := (ae_restrict_iff' measurableSet_Icc).mp
        (lagrangianCharCurve_ae_hasDerivAt hα hT ρ₀ μ)
      have hu_deriv : ∀ᵐ t ∂(volume.restrict (Icc a τ)),
          HasDerivAt (fun s ↦ X s a y₀) (α (W t)) t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hae_ξ] with t ht ht_Icc
        dsimp only [X]
        simp_rw [lagrangianSemiflow_def]
        simpa using ((hasDerivAt_const t y₀).add
          (ht ⟨ha0.trans ht_Icc.1, ht_Icc.2.trans τ.2.2⟩)).sub_const (IccExtend hT ξ a)
      have hu_bd (s t : ℝ) (hs : s ∈ Icc a τ) (ht : t ∈ Icc a τ) (hle : s ≤ t) :
          vmin α ρ₀ μ * (t - s) ≤ X t a y₀ - X s a y₀ ∧ X t a y₀ - X s a y₀ ≤ t - s := by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨ha0.trans hs.1, hs.2.trans τ.2.2⟩
        have htT : t ∈ Icc (0 : ℝ) T := ⟨ha0.trans ht.1, ht.2.trans τ.2.2⟩
        dsimp only [X, ξ]
        simp_rw [lagrangianSemiflow_def, IccExtend_of_mem hT (lagrangianCharCurve hα hT ρ₀ μ) hsT,
          IccExtend_of_mem hT (lagrangianCharCurve hα hT ρ₀ μ) htT]
        simpa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left] using
          lagrangianCharCurve_sub_bounds hα hT ρ₀ μ (s := ⟨s, hsT⟩) (t := ⟨t, htT⟩) hle
      have hu_a : X a a y₀ ∈ Ico (0 : ℝ) 1 := by
        dsimp only [X]
        rw [lagrangianSemiflow_def, add_sub_cancel_right]
        exact hy₀
      have hw := weakChainRule_trajectory hφ ha0 haτ τ.2.2 hu_a (vmin α ρ₀ μ) (hα.vmin_pos ρ₀ μ)
        hu_bd hu_deriv
      have hcongr_D :
          ∫ t in Ioo a τ, D t (X t a y₀) =
            ∫ t in Ioc a τ,
              (Ico (0 : ℝ) 1).indicator
                (fun x ↦ derivWithin (fun s ↦ φ s x) (Icc 0 T) t +
                  α (W t) * derivWithin (φ t) (Icc 0 1) x)
                (X t a y₀) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨ha0.trans_lt ht.1, ht.2.trans_le τ.2.2⟩
        by_cases hx : X t a y₀ ∈ Ico (0 : ℝ) 1
        · rw [indicator_of_mem hx, hD_eq htT hx]
        · rw [indicator_of_notMem hx]; dsimp [D]; rw [indicator_of_notMem hx]
      rw [hcongr_D, hw, show X a a y₀ = y₀ by dsimp only [X]; simp [lagrangianSemiflow_def]]
    have hρ₀_fubini :
        (∫ t in Ioo (0 : ℝ) τ, ∫ x₀ : Ico (0 : ℝ) 1, D t (X t 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) =
        (∫ x₀ : Ico (0 : ℝ) 1,
          (Ico (0 : ℝ) 1).indicator (φ τ) (X τ 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) -
          (∫ x₀ : Ico (0 : ℝ) 1, φ 0 x₀ ∂(ρ₀ : Measure _)) := by
      have hint_prod : Integrable (fun p : ℝ × Ico (0 : ℝ) 1 ↦ D p.1 (X p.1 0 (p.2 : ℝ)))
          ((volume.restrict (Ioo (0 : ℝ) τ)).prod (ρ₀ : Measure _)) := by
        refine Integrable.of_bound (hD_meas.comp hX_joint₀).aestronglyMeasurable ((K : ℝ) + Mx) ?_
        rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
        exact hD_bound ⟨hp.1.1, hp.1.2.trans_le τ.2.2⟩ _
      rw [integral_integral_swap hint_prod]
      simp_rw [fun x₀ : Ico (0 : ℝ) 1 ↦ hD_traj le_rfl τ.2.1 (x₀ : ℝ) x₀.2]
      have hi₁ : Integrable
          (fun x₀ : Ico (0 : ℝ) 1 ↦ (Ico (0 : ℝ) 1).indicator (φ τ) (X τ 0 (x₀ : ℝ)))
          (ρ₀ : Measure _) :=
        integrable_indicator_continuousOn_comp (hφ.continuousOn_space τ.2)
          (hX_meas τ).1.measurable hCφ0 (hCφ_bd τ τ.2)
      have hi₂ : Integrable (fun x₀ : Ico (0 : ℝ) 1 ↦ φ 0 (x₀ : ℝ)) (ρ₀ : Measure _) := by
        refine Integrable.of_bound
          ((hφ.continuousOn_space (left_mem_Icc.mpr hT)).comp_continuous
            continuous_subtype_val (fun x ↦ Ico_subset_Icc_self x.2)).aestronglyMeasurable
          Cφ (ae_of_all _ fun x₀ ↦ ?_)
        rw [Real.norm_eq_abs]; exact hCφ_bd 0 (left_mem_Icc.mpr hT) x₀ (Ico_subset_Icc_self x₀.2)
      exact integral_sub hi₁ hi₂
    have hμ_fubini :
        (∫ t in Ioo (0 : ℝ) τ,
          ∫ s : Ioc (0 : ℝ) T, (if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0)
            ∂(μ : Measure _)) =
        (∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (τ : ℝ)},
          (Ico (0 : ℝ) 1).indicator (φ τ) (X τ (s : ℝ) 0) ∂(μ : Measure _)) -
          (∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (τ : ℝ)},
            φ (s : ℝ) 0 ∂(μ : Measure _)) := by
      have hm_all : Measurable fun p : ℝ × Ioc (0 : ℝ) T ↦
          if (p.2 : ℝ) ≤ p.1 then D p.1 (X p.1 (p.2 : ℝ) 0) else 0 :=
        (hD_meas.comp hX_joint₁).ite
          (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet
          measurable_const
      have hint_prod : Integrable
          (fun p : ℝ × Ioc (0 : ℝ) T ↦
            if (p.2 : ℝ) ≤ p.1 then D p.1 (X p.1 (p.2 : ℝ) 0) else 0)
          ((volume.restrict (Ioo (0 : ℝ) τ)).prod (μ : Measure _)) := by
        refine Integrable.of_bound hm_all.aestronglyMeasurable ((K : ℝ) + Mx) ?_
        rw [Measure.restrict_prod_eq_prod_univ]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
        split_ifs
        · exact hD_bound ⟨hp.1.1, hp.1.2.trans_le τ.2.2⟩ _
        · rw [Real.norm_eq_abs, abs_zero]; exact add_nonneg K.2 hMx0
      rw [integral_integral_swap hint_prod]
      have h_in (s : Ioc (0 : ℝ) T) :
          (∫ t in Ioo (0 : ℝ) τ,
            if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) =
          if (s : ℝ) ≤ (τ : ℝ) then
            (Ico (0 : ℝ) 1).indicator (φ τ) (X τ (s : ℝ) 0) - φ (s : ℝ) 0
          else 0 := by
        by_cases hst : (s : ℝ) ≤ (τ : ℝ)
        · simp only [hst, ↓reduceIte]
          rcases hst.eq_or_lt with hseq | hslt
          · have h0 : ∫ t in Ioo (0 : ℝ) τ,
                (if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) = 0 := by
              have hfun : (fun t ↦ if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) =ᵐ[
                  volume.restrict (Ioo (0 : ℝ) τ)] fun _ ↦ (0 : ℝ) := by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                simp [show ¬ (s : ℝ) ≤ t by linarith [ht.2, hseq]]
              rw [integral_congr_ae hfun, integral_zero]
            have hXeq : X (τ : ℝ) (s : ℝ) 0 = 0 := by
              dsimp only [X]
              rw [hseq, lagrangianSemiflow_def, add_sub_cancel_right]
            rw [h0, hXeq, indicator_of_mem (left_mem_Ico.mpr zero_lt_one), hseq, sub_self]
          · have heq_ind :
                (fun t ↦ if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) =
                  (Ici (s : ℝ)).indicator (fun t ↦ D t (X t (s : ℝ) 0)) := by
              ext t; by_cases h : (s : ℝ) ≤ t <;> simp [h]
            have hset_eq : Ioo (0 : ℝ) τ ∩ Ici (s : ℝ) = Ico (s : ℝ) τ := by
              ext t; constructor
              · intro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
              · intro ⟨h1, h2⟩; exact ⟨⟨s.2.1.trans_le h1, h2⟩, h1⟩
            rw [heq_ind, setIntegral_indicator measurableSet_Ici, hset_eq,
              setIntegral_congr_set Ioo_ae_eq_Ico.symm,
              hD_traj s.2.1.le hslt.le 0 (left_mem_Ico.mpr zero_lt_one)]
        · simp only [hst, ↓reduceIte]
          have hfun : (fun t ↦ if (s : ℝ) ≤ t then D t (X t (s : ℝ) 0) else 0) =ᵐ[
              volume.restrict (Ioo (0 : ℝ) τ)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            simp [show ¬ (s : ℝ) ≤ t by linarith [ht.2, not_le.mp hst]]
          rw [integral_congr_ae hfun, integral_zero]
      simp_rw [h_in]
      let Sτ : Set (Ioc (0 : ℝ) T) := {s | (s : ℝ) ≤ (τ : ℝ)}
      have hSτ : MeasurableSet Sτ := measurableSet_Iic.preimage measurable_subtype_coe
      have hite_eq :
          (fun s : Ioc (0 : ℝ) T ↦ if (s : ℝ) ≤ (τ : ℝ) then
            (Ico (0 : ℝ) 1).indicator (φ τ) (X τ (s : ℝ) 0) - φ (s : ℝ) 0 else 0) =
          Sτ.indicator (fun s ↦ (Ico (0 : ℝ) 1).indicator (φ τ) (X τ (s : ℝ) 0) - φ (s : ℝ) 0) :=
        funext fun s ↦ by by_cases hs : (s : ℝ) ≤ (τ : ℝ) <;> simp [Sτ, hs]
      rw [hite_eq, integral_indicator hSτ]
      have hi₁ : Integrable
          (fun s : Ioc (0 : ℝ) T ↦ (Ico (0 : ℝ) 1).indicator (φ τ) (X τ (s : ℝ) 0))
          ((μ : Measure _).restrict Sτ) :=
        integrable_indicator_continuousOn_comp (hφ.continuousOn_space τ.2)
          (hX_meas τ).2.measurable hCφ0 (hCφ_bd τ τ.2)
      have hi₂ : Integrable (fun s : Ioc (0 : ℝ) T ↦ φ (s : ℝ) 0)
          ((μ : Measure _).restrict Sτ) := by
        have hcont_s : Continuous fun s : Ioc (0 : ℝ) T ↦ φ (s : ℝ) 0 := by
          have hcomp : Continuous fun s : Ioc (0 : ℝ) T ↦ ((s : ℝ), (0 : ℝ)) :=
            continuous_subtype_val.prodMk continuous_const
          exact hφ.continuousOn_uncurry.comp_continuous hcomp
            fun s ↦ ⟨Ioc_subset_Icc_self s.2, left_mem_Icc.mpr zero_le_one⟩
        refine Integrable.of_bound hcont_s.aestronglyMeasurable Cφ (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_eq_abs]
        exact hCφ_bd s (Ioc_subset_Icc_self s.2) 0 (left_mem_Icc.mpr zero_le_one)
      exact integral_sub hi₁ hi₂
    have hΦτ_eval :
        (∫ x : Ico (0 : ℝ) 1, φ (τ : ℝ) x ∂(Φ τ : Measure _)) =
        (∫ x₀ : Ico (0 : ℝ) 1,
          (Ico (0 : ℝ) 1).indicator (φ (τ : ℝ)) (X τ 0 (x₀ : ℝ)) ∂(ρ₀ : Measure _)) +
          (∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (τ : ℝ)},
            (Ico (0 : ℝ) 1).indicator (φ (τ : ℝ)) (X τ (s : ℝ) 0) ∂(μ : Measure _)) := by
      rw [show Φ τ = pushforwardState X ρ₀ μ τ from rfl]
      exact pushforwardState_integral_coe (hX_meas τ).1.measurable.aemeasurable
        (hX_meas τ).2.measurable.aemeasurable
        ((hφ.continuousOn_space τ.2).comp_continuous continuous_subtype_val
          (fun x ↦ Ico_subset_Icc_self x.2)).measurable
        fun x hx ↦ hCφ_bd τ τ.2 x (Ico_subset_Icc_self hx)
    rw [hsplit_main, hρ₀_fubini, hμ_fubini, hΦτ_eval]
    ring
  · refine ⟨by rw [Icc_eq_empty hT]; exact integrableOn_empty,
      fun τ ↦ False.elim (hT (τ.2.1.trans τ.2.2))⟩

/-- The canonical unique global `lagrangianSolution` is a measure-valued weak solution. -/
theorem lagrangianSolution_isWeakSolution {L T : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    IsWeakSolution α T ρ₀ μ (lagrangianSolution hα hT ρ₀ μ) :=
  (lagrangianSolution_spec hα hT ρ₀ μ).isWeakSolution hα

end ExistenceWeak

end Papers.arxiv_1903_00797
