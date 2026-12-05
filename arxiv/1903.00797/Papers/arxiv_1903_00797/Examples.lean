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

public import Papers.arxiv_1903_00797.Regularity

/-!
# Canonical-Velocity Examples, Disproofs, and Non-Vacuity Benchmark (`arXiv:1903.00797`, §4.4)

Develops the explicit canonical-velocity examples, disproofs under standard Lean axioms of two
statement discrepancies in Section 4.4 of Gong and Kawski (`arXiv:1903.00797`), and the joint
intended-domain non-vacuity benchmark combining nontrivial Lebesgue and multi-atom initial state
and boundary influx measures on `[0, 1)` and `(0, 2]`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Canonical-velocity examples & disproofs**: `lagrangianSolution_zero_zero`,
  `lagrangianSolution_scaledFiniteDiracIco`, `exampleDelta0_eq_lagrangianSolution`,
  `exampleDelta0_flatSeminorm_eq`, `exampleDelta0_not_continuous_flatSeminorm`,
  `exampleDelta0_phiSeminorm_eq`, `exampleDelta1_eq_lagrangianSolution`,
  `exampleDelta1_not_continuous_any_norm`, `erratum4_g_no_good_counterexample`,
  `exampleGNoGood_not_continuous_phiSeminorm`, `exampleHMaybeGood_psiSeminorm_eq`,
  `erratum5_h_maybe_good_counterexample`, `exampleHMaybeGood_continuous`.
- **Joint intended-domain non-vacuity benchmark**: `benchmarkMixedState`, `benchmarkMixedInflux`,
  `regularity_joint_nonvacuity_benchmark`.

## Source correspondence

`JGMK-Dec24.tex` (Section 4.4, lines 2014–2300):
- Example 4.6 and Example 4.9 (lines 2014–2024, 2070–2078): `exampleDelta0_eq_lagrangianSolution`,
  `exampleDelta0_flatSeminorm_eq`, `exampleDelta0_not_continuous_flatSeminorm`,
  `exampleDelta0_phiSeminorm_eq`.
- Example 4.7 (lines 2026–2038): `exampleDelta1_eq_lagrangianSolution`,
  `exampleDelta1_not_continuous_any_norm`.
- Example 4.11 (lines 2171–2184): `erratum4_g_no_good_counterexample`,
  `exampleGNoGood_not_continuous_phiSeminorm`.
- Example 4.14, equations (4.37)–(4.38) (lines 2263–2297): `exampleHMaybeGood_psiSeminorm_eq`,
  `erratum5_h_maybe_good_counterexample`, `exampleHMaybeGood_continuous`.

## Implementation notes

See `README.md` (`## Formalization Notes`, Notes 4–5) for the time-horizon adjustment in
Example 4.11 (`0 < T ≤ 1 / 2`, counterexample `erratum4_g_no_good_counterexample`) and the
rational upper bound in Example 4.14, equation (4.38) (line 2290, counterexample
`erratum5_h_maybe_good_counterexample` and direct continuity proof `exampleHMaybeGood_continuous`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical-velocity examples and statement-discrepancy disproofs -/

section ExamplesAndErrata

private lemma toSignedMeasure_finiteZero {X : Type*} [MeasurableSpace X] :
    ((0 : FiniteMeasure X) : Measure X).toSignedMeasure = 0 := by
  ext E _; simp

private lemma pushforwardState_zero_zero {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    pushforwardState X (0 : FiniteMeasure (Ico (0 : ℝ) 1))
      (0 : FiniteMeasure (Ioc (0 : ℝ) T)) t = 0 := by ext E hE; simp [pushforwardState_toMeasure]

/-- With zero initial state and zero boundary influx, the unique Lagrangian solution is identically
zero on `[0, T]`. -/
theorem lagrangianSolution_zero_zero {L T : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L) (hT : 0 ≤ T)
    (t : Icc (0 : ℝ) T) :
    lagrangianSolution hα hT (0 : FiniteMeasure (Ico (0 : ℝ) 1))
      (0 : FiniteMeasure (Ioc (0 : ℝ) T)) t = 0 := by
  rw [lagrangianSolution_eq_pushforwardState]; exact pushforwardState_zero_zero _ _

private lemma pushforwardState_scaledDirac_zero {T : ℝ} (X : ℝ → ℝ → ℝ → ℝ) (c : ℝ≥0)
    (x₀ : Ico (0 : ℝ) 1) (t : ℝ) :
    pushforwardState X (scaledFiniteDiracIco c x₀)
        (0 : FiniteMeasure (Ioc (0 : ℝ) T)) t =
      if h : X t 0 (x₀ : ℝ) ∈ Ico (0 : ℝ) 1 then
        scaledFiniteDiracIco c ⟨X t 0 (x₀ : ℝ), h⟩
      else 0 := by
  have hx : AEMeasurable (fun x : Ico (0 : ℝ) 1 ↦ X t 0 (x : ℝ))
      (scaledFiniteDiracIco c x₀ : Measure _) := by
    rw [scaledFiniteDiracIco_toMeasure]
    exact aemeasurable_dirac.smul_measure _
  have hs : AEMeasurable (fun s : Ioc (0 : ℝ) T ↦ X t (s : ℝ) 0)
      (((0 : FiniteMeasure (Ioc (0 : ℝ) T)) : Measure _).restrict
        {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ t}) := by
    rw [FiniteMeasure.toMeasure_zero, Measure.restrict_zero]; exact aemeasurable_zero_measure
  ext E hE
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [pushforwardState_apply_real hx hs hE, FiniteMeasure.toMeasure_zero, measureReal_zero_apply,
    add_zero, scaledFiniteDiracIco_toMeasure, measureReal_def, smul_apply,
    Measure.dirac_apply x₀, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  by_cases h : X t 0 (x₀ : ℝ) ∈ Ico (0 : ℝ) 1
  · let y₀ : Ico (0 : ℝ) 1 := ⟨X t 0 (x₀ : ℝ), h⟩
    rw [dite_eq_left h, scaledFiniteDiracIco_toMeasure, measureReal_def, smul_apply,
      Measure.dirac_apply y₀, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    by_cases hmem : y₀ ∈ E
    · have h1 : ({x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E}.indicator
          (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) x₀) = 1 :=
        indicator_of_mem (show x₀ ∈ {x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E} from
          ⟨y₀, hmem, rfl⟩) 1
      have h2 : E.indicator (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) y₀ = 1 := indicator_of_mem hmem 1
      change (c : ℝ) * ({x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E}.indicator
        (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) x₀).toReal =
        (c : ℝ) * (E.indicator (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) y₀).toReal
      rw [h1, h2]
    · have hxnot : x₀ ∉ {x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E} := by
        rintro ⟨y, hyE, hy_eq⟩
        exact hmem (Subtype.ext (show (y₀ : ℝ) = (y : ℝ) from hy_eq.symm) ▸ hyE)
      change (c : ℝ) * ({x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E}.indicator
        (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) x₀).toReal =
        (c : ℝ) * (E.indicator (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) y₀).toReal
      rw [indicator_of_notMem hxnot, indicator_of_notMem hmem]
  · rw [dite_eq_right h, FiniteMeasure.toMeasure_zero, measureReal_zero_apply]
    have hxnot : x₀ ∉ {x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E} := by
      rintro ⟨y, _, hy_eq⟩
      exact h (hy_eq ▸ y.2)
    change (c : ℝ) * ({x : Ico (0 : ℝ) 1 | X t 0 (x : ℝ) ∈ Subtype.val '' E}.indicator
      (1 : Ico (0 : ℝ) 1 → ℝ≥0∞) x₀).toReal = 0
    rw [indicator_of_notMem hxnot]; simp

private lemma lagrangianCharCurve_scaledDirac_zero {T : ℝ} (hT : 0 ≤ T) (c : ℝ≥0)
    (x₀ : Ico (0 : ℝ) 1) :
    let tExit : ℝ := (1 - (x₀ : ℝ)) * (1 + (c : ℝ))
    lagrangianCharCurve isVelocityLaw_canonicalVelocity hT (scaledFiniteDiracIco c x₀)
        (0 : FiniteMeasure (Ioc (0 : ℝ) T)) =
      ⟨fun t : Icc (0 : ℝ) T ↦
          if (t : ℝ) ≤ tExit then (t : ℝ) / (1 + (c : ℝ))
          else (1 - (x₀ : ℝ)) + ((t : ℝ) - tExit),
        Continuous.if_le (continuous_subtype_val.div_const _)
          (continuous_const.add (continuous_subtype_val.sub continuous_const))
          continuous_subtype_val continuous_const fun t ht ↦ by
            have hne : (1 + (c : ℝ)) ≠ 0 := by positivity
            rw [ht]; dsimp only [tExit]; field_simp; ring⟩ := by
  intro tExit
  let ξ : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t : Icc (0 : ℝ) T ↦
        if (t : ℝ) ≤ tExit then (t : ℝ) / (1 + (c : ℝ))
        else (1 - (x₀ : ℝ)) + ((t : ℝ) - tExit),
      Continuous.if_le (continuous_subtype_val.div_const _)
        (continuous_const.add (continuous_subtype_val.sub continuous_const))
        continuous_subtype_val continuous_const fun t ht ↦ by
          have hne : (1 + (c : ℝ)) ≠ 0 := by positivity
          rw [ht]; dsimp only [tExit]; field_simp; ring⟩
  refine (lagrangianCharCurve_unique isVelocityLaw_canonicalVelocity hT ?_).symm
  rw [isGlobalCharCurve_iff]; intro t
  have h1c : 0 < 1 + (c : ℝ) := by positivity
  let g : ℝ → ℝ := fun s ↦ if s ≤ tExit then (1 + (c : ℝ))⁻¹ else 1
  have hint_eq :
      (∫ s in (0 : ℝ)..(t : ℝ),
        canonicalVelocity (remainingMass (scaledFiniteDiracIco c x₀) (1 - IccExtend hT ξ s) +
          ((0 : FiniteMeasure (Ioc (0 : ℝ) T)) : Measure _).real
            {r : Ioc (0 : ℝ) T | (r : ℝ) ≤ s ∧ IccExtend hT ξ s - IccExtend hT ξ r < 1})) =
      ∫ s in (0 : ℝ)..(t : ℝ), g s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton tExit)] with s hne hs
    rw [uIoc_of_le t.2.1] at hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hIcc : IccExtend hT ξ s = ξ ⟨s, hsT⟩ := IccExtend_of_mem hT ξ hsT
    simp only [FiniteMeasure.toMeasure_zero, measureReal_zero_apply, add_zero, hIcc]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hξs : ξ ⟨s, hsT⟩ = s / (1 + (c : ℝ)) := by simp [ξ, hlt.le]
      have hxb : (x₀ : ℝ) < 1 - ξ ⟨s, hsT⟩ := by
        rw [hξs]
        have hdiv : s / (1 + (c : ℝ)) < 1 - (x₀ : ℝ) := (div_lt_iff₀ h1c).mpr (by simpa [tExit])
        linarith
      have hrem : remainingMass (scaledFiniteDiracIco c x₀) (1 - ξ ⟨s, hsT⟩) = c := by
        rw [remainingMass_def, scaledFiniteDiracIco_toMeasure, measureReal_def, smul_apply,
          Measure.dirac_apply x₀, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
        simp [hxb]
      rw [hrem, canonicalVelocity_of_nonneg (NNReal.coe_nonneg c)]; simp [g, hlt.le]
    · have hξs : ξ ⟨s, hsT⟩ = (1 - (x₀ : ℝ)) + (s - tExit) := by simp [ξ, not_le.mpr hgt]
      have hxb : 1 - ξ ⟨s, hsT⟩ ≤ (x₀ : ℝ) := by rw [hξs]; linarith
      have hrem : remainingMass (scaledFiniteDiracIco c x₀) (1 - ξ ⟨s, hsT⟩) = 0 := by
        rw [remainingMass_def, scaledFiniteDiracIco_toMeasure, measureReal_def, smul_apply,
          Measure.dirac_apply x₀, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
        simp [not_lt.mpr hxb]
      rw [hrem, canonicalVelocity_of_nonpos le_rfl]; simp [g, not_le.mpr hgt]
  rw [hint_eq]
  rcases le_or_gt (t : ℝ) tExit with ht_le | ht_gt
  · have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), g s = ∫ _ in (0 : ℝ)..(t : ℝ), (1 + (c : ℝ))⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs; simp [g, hs.2.trans ht_le]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← div_eq_mul_inv]
    change (if (t : ℝ) ≤ tExit then _ else _) = _; rw [ite_eq_left ht_le]
  · have htExit_pos : 0 < tExit := mul_pos (sub_pos.mpr x₀.2.2) h1c
    have hg_int (a b : ℝ) : IntervalIntegrable g volume a b := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
        (measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable
        (ae_of_all _ fun s ↦ ?_)
      dsimp only [g]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h1c.le)]
        exact inv_le_one_of_one_le₀ (by linarith [NNReal.coe_nonneg c])
      · simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 tExit) (hg_int tExit t)]
    have hpart1 : ∫ s in (0 : ℝ)..tExit, g s = 1 - (x₀ : ℝ) := by
      have hcongr : ∫ s in (0 : ℝ)..tExit, g s = ∫ _ in (0 : ℝ)..tExit, (1 + (c : ℝ))⁻¹ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le htExit_pos.le] at hs; simp [g, hs.2]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [tExit]; field_simp
    have hpart2 : ∫ s in tExit..(t : ℝ), g s = (t : ℝ) - tExit := by
      have hcongr : ∫ s in tExit..(t : ℝ), g s = ∫ _ in tExit..(t : ℝ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton tExit)] with s hne hs
        rw [uIoc_of_le ht_gt.le] at hs; simp [g, not_le.mpr hs.1]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hpart1, hpart2]
    change (if (t : ℝ) ≤ tExit then _ else _) = _; rw [ite_eq_right (not_le.mpr ht_gt)]

/-- Explicit Lagrangian solution for `canonicalVelocity`, scaled single-atom initial datum
`scaledFiniteDiracIco c x₀`, and zero boundary influx: the atom moves linearly with speed
`(1 + c)⁻¹` until exiting at `x = 1`. -/
theorem lagrangianSolution_scaledFiniteDiracIco {T : ℝ} (hT : 0 ≤ T) (c : ℝ≥0)
    (x₀ : Ico (0 : ℝ) 1) (t : Icc (0 : ℝ) T) :
    lagrangianSolution isVelocityLaw_canonicalVelocity hT (scaledFiniteDiracIco c x₀)
        (0 : FiniteMeasure (Ioc (0 : ℝ) T)) t =
      if h : (x₀ : ℝ) + (t : ℝ) / (1 + (c : ℝ)) < 1 then
        scaledFiniteDiracIco c
          ⟨(x₀ : ℝ) + (t : ℝ) / (1 + (c : ℝ)),
            ⟨add_nonneg x₀.2.1 (div_nonneg t.2.1 (by positivity)), h⟩⟩
      else 0 := by
  let tExit : ℝ := (1 - (x₀ : ℝ)) * (1 + (c : ℝ))
  have h1c : 0 < 1 + (c : ℝ) := by positivity
  have hξ_eq := lagrangianCharCurve_scaledDirac_zero hT c x₀
  rw [lagrangianSolution_eq_pushforwardState, pushforwardState_scaledDirac_zero]
  have h0 : IccExtend hT (lagrangianCharCurve isVelocityLaw_canonicalVelocity hT
      (scaledFiniteDiracIco c x₀) 0) 0 = 0 := by
    rw [IccExtend_of_mem hT _ (left_mem_Icc.mpr hT), lagrangianCharCurve_zero]
  have ht : IccExtend hT (lagrangianCharCurve isVelocityLaw_canonicalVelocity hT
      (scaledFiniteDiracIco c x₀) 0) (t : ℝ) =
      if (t : ℝ) ≤ tExit then (t : ℝ) / (1 + (c : ℝ))
      else (1 - (x₀ : ℝ)) + ((t : ℝ) - tExit) := by
    rw [IccExtend_of_mem hT _ t.2, hξ_eq]; rfl
  have hX : lagrangianSemiflow isVelocityLaw_canonicalVelocity hT
      (scaledFiniteDiracIco c x₀) 0 (t : ℝ) 0 (x₀ : ℝ) =
      (x₀ : ℝ) + (if (t : ℝ) ≤ tExit then (t : ℝ) / (1 + (c : ℝ))
        else (1 - (x₀ : ℝ)) + ((t : ℝ) - tExit)) := by
    rw [lagrangianSemiflow_def, h0, ht, sub_zero]
  by_cases hlt : (x₀ : ℝ) + (t : ℝ) / (1 + (c : ℝ)) < 1
  · have ht_le : (t : ℝ) ≤ tExit := ((div_lt_iff₀ h1c).mp (by linarith)).le
    have hX_val : lagrangianSemiflow isVelocityLaw_canonicalVelocity hT
        (scaledFiniteDiracIco c x₀) 0 (t : ℝ) 0 (x₀ : ℝ) =
        (x₀ : ℝ) + (t : ℝ) / (1 + (c : ℝ)) := by rw [hX, ite_eq_left ht_le]
    have hX_mem : lagrangianSemiflow isVelocityLaw_canonicalVelocity hT
        (scaledFiniteDiracIco c x₀) 0 (t : ℝ) 0 (x₀ : ℝ) ∈ Ico (0 : ℝ) 1 := by
      rw [hX_val]; exact ⟨add_nonneg x₀.2.1 (div_nonneg t.2.1 h1c.le), hlt⟩
    rw [dite_eq_left hlt, dite_eq_left hX_mem]
    congr 1; exact Subtype.ext hX_val
  · have ht_ge : tExit ≤ (t : ℝ) := (le_div_iff₀ h1c).mp (by linarith [not_lt.mp hlt])
    have hX_ge : 1 ≤ lagrangianSemiflow isVelocityLaw_canonicalVelocity hT
        (scaledFiniteDiracIco c x₀) 0 (t : ℝ) 0 (x₀ : ℝ) := by
      rw [hX]; split_ifs with hle
      · have h_eq : (t : ℝ) = tExit := le_antisymm hle ht_ge
        rw [h_eq]; dsimp only [tExit]; field_simp; linarith
      · linarith
    have hX_not : lagrangianSemiflow isVelocityLaw_canonicalVelocity hT
        (scaledFiniteDiracIco c x₀) 0 (t : ℝ) 0 (x₀ : ℝ) ∉ Ico (0 : ℝ) 1 :=
      fun hmem ↦ hX_ge.not_gt hmem.2
    rw [dite_eq_right hlt, dite_eq_right hX_not]

/-- Explicit solution formula for `α = canonicalVelocity`, `ρ₀ = δ₀`, `μ = 0`, and `T = 2`:
`Φ t = δ_{t/2}` for `t < 2` and `Φ t = 0` for `t = 2`. -/
theorem exampleDelta0_eq_lagrangianSolution (t : Icc (0 : ℝ) 2) :
    lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
        (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
        (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) t =
      if h : (t : ℝ) < 2 then
        finiteDiracIco ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith⟩⟩
      else 0 := by
  have hsc : finiteDiracIco ⟨(0 : ℝ), left_mem_Ico.mpr zero_lt_one⟩ =
      scaledFiniteDiracIco 1 ⟨0, left_mem_Ico.mpr zero_lt_one⟩ :=
    (scaledFiniteDiracIco_one _).symm
  rw [hsc, lagrangianSolution_scaledFiniteDiracIco]
  by_cases ht : (t : ℝ) < 2
  · have hlt : (0 : ℝ) + (t : ℝ) / (1 + ((1 : ℝ≥0) : ℝ)) < 1 := by norm_num; linarith
    rw [dite_eq_left ht, dite_eq_left hlt, scaledFiniteDiracIco_one]; congr 1; ext; norm_num
  · have hnlt : ¬ ((0 : ℝ) + (t : ℝ) / (1 + ((1 : ℝ≥0) : ℝ)) < 1) := by norm_num; linarith
    rw [dite_eq_right ht, dite_eq_right hnlt]

/-- In the single-exit example (`ρ₀ = δ₀`, `μ = 0`, `T = 2`), `‖Φ t - Φ 2‖_♭ = 1` for every
`t < 2`. -/
theorem exampleDelta0_flatSeminorm_eq (t : Icc (0 : ℝ) 2) (ht : (t : ℝ) < 2) :
    flatSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
            (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
            (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) ⟨2, by norm_num⟩ :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) = 1 := by
  rw [exampleDelta0_eq_lagrangianSolution t, exampleDelta0_eq_lagrangianSolution ⟨2, by norm_num⟩,
    dite_eq_left ht, dite_eq_right (lt_irrefl (2 : ℝ)), toSignedMeasure_finiteZero,
    sub_zero, toSignedMeasure_finiteDiracIco, flatSeminorm_signedDiracIco]

/-- The single-exit solution (`ρ₀ = δ₀`, `μ = 0`, `T = 2`) is not continuous at `t = 2` under the
flat norm `flatSeminorm`. -/
theorem exampleDelta0_not_continuous_flatSeminorm :
    ¬ ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) 2, |(t : ℝ) - 2| < δ →
      flatSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
            (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
            (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) ⟨2, by norm_num⟩ :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  intro hcont
  obtain ⟨δ, hδ, hlt⟩ := hcont (1 / 2) (by norm_num)
  let tval : ℝ := 2 - min (δ / 2) 1
  have ht_mem : tval ∈ Icc (0 : ℝ) 2 := ⟨by linarith [min_le_right (δ / 2) 1],
    by linarith [lt_min (half_pos hδ) zero_lt_one]⟩
  have ht_lt : tval < 2 := by linarith [lt_min (half_pos hδ) zero_lt_one]
  have ht_dist : |tval - 2| < δ := by
    have hpos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) zero_lt_one
    rw [show tval - 2 = -min (δ / 2) 1 by ring, abs_neg, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hlt ⟨tval, ht_mem⟩ ht_dist
  rw [exampleDelta0_flatSeminorm_eq ⟨tval, ht_mem⟩ ht_lt] at h1
  norm_num at h1

/-- Exact `phiSeminorm` profile at `t = 2` in the single-exit example (`ρ₀ = δ₀`, `μ = 0`, `T = 2`):
`φ(Φ t - Φ 2) = hatWeight (t / 2)` for `t < 2`, and `0` for `t = 2`. -/
theorem exampleDelta0_phiSeminorm_eq (t : Icc (0 : ℝ) 2) :
    phiSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
            (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
            (0 : FiniteMeasure (Ioc (0 : ℝ) 2)) ⟨2, by norm_num⟩ :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) =
      if (t : ℝ) < 2 then hatWeight ((t : ℝ) / 2) else 0 := by
  rw [exampleDelta0_eq_lagrangianSolution t, exampleDelta0_eq_lagrangianSolution ⟨2, by norm_num⟩,
    dite_eq_right (lt_irrefl (2 : ℝ)), toSignedMeasure_finiteZero, sub_zero]
  by_cases ht : (t : ℝ) < 2
  · rw [dite_eq_left ht, ite_eq_left ht, toSignedMeasure_finiteDiracIco,
      phiSeminorm_signedDiracIco]
  · rw [dite_eq_right ht, ite_eq_right ht, toSignedMeasure_finiteZero, map_zero]

private lemma lagrangianCharCurve_zero_diracOne :
    lagrangianCharCurve isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 3)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1))
        (finiteDiracIoc ⟨(1 : ℝ), by norm_num⟩) =
      ⟨fun t : Icc (0 : ℝ) 3 ↦ if (t : ℝ) ≤ 1 then (t : ℝ) else 1 + ((t : ℝ) - 1) / 2,
        Continuous.if_le continuous_subtype_val
          (continuous_const.add ((continuous_subtype_val.sub continuous_const).div_const _))
          continuous_subtype_val continuous_const fun t ht ↦ by rw [ht]; ring⟩ := by
  let ξ : C(Icc (0 : ℝ) 3, ℝ) :=
    ⟨fun t : Icc (0 : ℝ) 3 ↦ if (t : ℝ) ≤ 1 then (t : ℝ) else 1 + ((t : ℝ) - 1) / 2,
      Continuous.if_le continuous_subtype_val
        (continuous_const.add ((continuous_subtype_val.sub continuous_const).div_const _))
        continuous_subtype_val continuous_const fun t ht ↦ by rw [ht]; ring⟩
  let t₁ : Ioc (0 : ℝ) 3 := ⟨(1 : ℝ), by norm_num⟩
  refine (lagrangianCharCurve_unique isVelocityLaw_canonicalVelocity (by norm_num) ?_).symm
  rw [isGlobalCharCurve_iff]; intro t
  let g : ℝ → ℝ := fun s ↦ if s ≤ 1 then 1 else 1 / 2
  have hint_eq :
      (∫ s in (0 : ℝ)..(t : ℝ),
        canonicalVelocity (remainingMass (0 : FiniteMeasure (Ico (0 : ℝ) 1))
            (1 - IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ s) +
          (finiteDiracIoc t₁ : Measure (Ioc (0 : ℝ) 3)).real
            {r : Ioc (0 : ℝ) 3 | (r : ℝ) ≤ s ∧
              IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ s -
                IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ r < 1})) =
      ∫ s in (0 : ℝ)..(t : ℝ), g s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton (3 : ℝ))] with s hne1 hne3 hs
    rw [uIoc_of_le t.2.1] at hs
    have hs3 : s ∈ Icc (0 : ℝ) 3 := ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hs_lt3 : s < 3 := lt_of_le_of_ne hs3.2 hne3
    have hrem : remainingMass (0 : FiniteMeasure (Ico (0 : ℝ) 1))
        (1 - IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ s) = 0 := by
      rw [remainingMass_def, FiniteMeasure.toMeasure_zero, measureReal_zero_apply]
    have hIs : IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ s = ξ ⟨s, hs3⟩ :=
      IccExtend_of_mem (by norm_num) ξ hs3
    have hI1 : IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ (t₁ : ℝ) = 1 := by
      rw [IccExtend_of_mem (by norm_num) ξ (Ioc_subset_Icc_self t₁.2)]; simp [ξ, t₁]
    rw [hrem, zero_add, finiteDiracIoc_toMeasure, measureReal_def, Measure.dirac_apply t₁]
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hnot : t₁ ∉ {r : Ioc (0 : ℝ) 3 | (r : ℝ) ≤ s ∧
          IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ s -
            IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ r < 1} := fun h ↦ hlt1.not_ge h.1
      simp [hnot, g, hlt1.le]
    · have hmem : t₁ ∈ {r : Ioc (0 : ℝ) 3 | (r : ℝ) ≤ s ∧
          IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ s -
            IccExtend (by norm_num : (0 : ℝ) ≤ 3) ξ r < 1} := by
        refine ⟨hgt1.le, ?_⟩
        rw [hIs, hI1, show ξ ⟨s, hs3⟩ = 1 + (s - 1) / 2 by simp [ξ, not_le.mpr hgt1]]
        linarith [hs_lt3]
      simp [hmem, g, not_le.mpr hgt1]; norm_num
  rw [hint_eq]
  rcases le_or_gt (t : ℝ) 1 with ht_le | ht_gt
  · have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), g s = ∫ _ in (0 : ℝ)..(t : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.2.1] at hs; simp [g, hs.2.trans ht_le]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    change (if (t : ℝ) ≤ 1 then _ else _) = _; rw [ite_eq_left ht_le]
  · have hg_int (a b : ℝ) : IntervalIntegrable g volume a b := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
        (measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable
        (ae_of_all _ fun s ↦ ?_)
      dsimp only [g]; split_ifs <;> norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 1) (hg_int 1 t)]
    have hpart1 : ∫ s in (0 : ℝ)..1, g s = 1 := by
      have hcongr : ∫ s in (0 : ℝ)..1, g s = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs; simp [g, hs.2]
      rw [hcongr]; norm_num
    have hpart2 : ∫ s in (1 : ℝ)..(t : ℝ), g s = ((t : ℝ) - 1) / 2 := by
      have hcongr : ∫ s in (1 : ℝ)..(t : ℝ), g s = ∫ _ in (1 : ℝ)..(t : ℝ), (1 / 2 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hne hs
        rw [uIoc_of_le ht_gt.le] at hs; simp [g, not_le.mpr hs.1]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hpart1, hpart2]
    change (if (t : ℝ) ≤ 1 then _ else _) = _; rw [ite_eq_right (not_le.mpr ht_gt)]

/-- Explicit Lagrangian solution for `α = canonicalVelocity`, `ρ₀ = 0`, `μ = δ₁`, and `T = 3`:
`Φ t = δ_{(t - 1)/2}` for `1 ≤ t < 3` and `Φ t = 0` otherwise. -/
theorem exampleDelta1_eq_lagrangianSolution (t : Icc (0 : ℝ) 3) :
    lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc ⟨(1 : ℝ), by norm_num⟩) t =
      if h : (1 : ℝ) ≤ t ∧ (t : ℝ) < 3 then
        finiteDiracIco ⟨((t : ℝ) - 1) / 2, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      else 0 := by
  let t₁ : Ioc (0 : ℝ) 3 := ⟨(1 : ℝ), by norm_num⟩
  have hξ_eq := lagrangianCharCurve_zero_diracOne
  have hI1 : IccExtend (by norm_num : (0 : ℝ) ≤ 3)
      (lagrangianCharCurve isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 3)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁)) (t₁ : ℝ) = 1 := by
    rw [IccExtend_of_mem (by norm_num) _ (Ioc_subset_Icc_self t₁.2), hξ_eq]; simp [t₁]
  have hIt : IccExtend (by norm_num : (0 : ℝ) ≤ 3)
      (lagrangianCharCurve isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 3)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁)) (t : ℝ) =
      if (t : ℝ) ≤ 1 then (t : ℝ) else 1 + ((t : ℝ) - 1) / 2 := by
    rw [IccExtend_of_mem (by norm_num) _ t.2, hξ_eq]; rfl
  have hx : AEMeasurable (fun x : Ico (0 : ℝ) 1 ↦
      lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) 0 (x : ℝ))
      ((0 : FiniteMeasure (Ico (0 : ℝ) 1)) : Measure _) := by
    rw [FiniteMeasure.toMeasure_zero]; exact aemeasurable_zero_measure
  have hs : AEMeasurable (fun s : Ioc (0 : ℝ) 3 ↦
      lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0)
      ((finiteDiracIoc t₁ : Measure _).restrict {s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ)}) := by
    let ξ := lagrangianCharCurve isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 3)
      (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁)
    rw [show (fun s : Ioc (0 : ℝ) 3 ↦ lagrangianSemiflow isVelocityLaw_canonicalVelocity
          (by norm_num) (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0) =
        fun s : Ioc (0 : ℝ) 3 ↦
          IccExtend (by norm_num) ξ (t : ℝ) - IccExtend (by norm_num) ξ (s : ℝ)
      from funext fun s ↦ by rw [lagrangianSemiflow_def, zero_add]]
    exact (continuous_const.sub ((ξ.IccExtend (by norm_num)).continuous.comp
      continuous_subtype_val)).measurable.aemeasurable
  ext E hE
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [lagrangianSolution_eq_pushforwardState, pushforwardState_apply_real hx hs hE,
    FiniteMeasure.toMeasure_zero, measureReal_zero_apply, zero_add, finiteDiracIoc_toMeasure,
    measureReal_def, Measure.dirac_apply t₁]
  by_cases h : (1 : ℝ) ≤ t ∧ (t : ℝ) < 3
  · let y₀ : Ico (0 : ℝ) 1 := ⟨((t : ℝ) - 1) / 2, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [dite_eq_left h, finiteDiracIco_toMeasure, measureReal_def, Measure.dirac_apply y₀]
    have hX1 : lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (t₁ : ℝ) 0 =
        ((t : ℝ) - 1) / 2 := by
      rw [lagrangianSemiflow_def, zero_add, hIt, hI1]
      rcases eq_or_lt_of_le h.1 with h1 | hgt
      · rw [ite_eq_left h1.symm.le]; linarith
      · rw [ite_eq_right (not_le.mpr hgt)]; ring
    by_cases hmem : y₀ ∈ E
    · have ht1_mem : t₁ ∈ {s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ) ∧
          lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
            (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0 ∈
            Subtype.val '' E} := ⟨h.1, ⟨y₀, hmem, hX1.symm⟩⟩
      rw [show ({s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ) ∧
        lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
          (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0 ∈
          Subtype.val '' E}.indicator (1 : Ioc (0 : ℝ) 3 → ℝ≥0∞) t₁) = 1 from
        indicator_of_mem ht1_mem 1, indicator_of_mem hmem]; rfl
    · have ht1_not : t₁ ∉ {s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ) ∧
          lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
            (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0 ∈
            Subtype.val '' E} := by
        rintro ⟨_, y, hyE, hy_eq⟩
        exact hmem (Subtype.ext (show (y₀ : ℝ) = (y : ℝ) from hX1.symm.trans hy_eq.symm) ▸ hyE)
      rw [show ({s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ) ∧
        lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
          (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0 ∈
          Subtype.val '' E}.indicator (1 : Ioc (0 : ℝ) 3 → ℝ≥0∞) t₁) = 0 from
        indicator_of_notMem ht1_not 1, indicator_of_notMem hmem]
  · rw [dite_eq_right h, FiniteMeasure.toMeasure_zero, measureReal_zero_apply]
    have ht1_not : t₁ ∉ {s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ) ∧
        lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
          (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0 ∈
          Subtype.val '' E} := by
      rintro ⟨ht1_le, y, _, hy_eq⟩
      have ht_eq3 : (t : ℝ) = 3 := le_antisymm t.2.2 (not_lt.mp fun hlt ↦ h ⟨ht1_le, hlt⟩)
      have hX1 : lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
          (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (t₁ : ℝ) 0 = 1 := by
        rw [lagrangianSemiflow_def, zero_add, hIt, hI1, ht_eq3]; norm_num
      linarith [y.2.2]
    rw [show ({s : Ioc (0 : ℝ) 3 | (s : ℝ) ≤ (t : ℝ) ∧
      lagrangianSemiflow isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc t₁) (t : ℝ) (s : ℝ) 0 ∈
        Subtype.val '' E}.indicator (1 : Ioc (0 : ℝ) 3 → ℝ≥0∞) t₁) = 0 from
      indicator_of_notMem ht1_not 1]; simp

/-- Discontinuity under every norm on `SignedMeasure (Ico 0 1)` at `t = 1` for the single-influx
solution (`ρ₀ = 0`, `μ = δ₁`, `T = 3`). -/
theorem exampleDelta1_not_continuous_any_norm (N : AddGroupNorm (SignedMeasure (Ico (0 : ℝ) 1))) :
    let ε := N (signedDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩)
    0 < ε ∧ ∀ δ > 0, ∃ t : Icc (0 : ℝ) 3, |(t : ℝ) - 1| < δ ∧
      N ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (0 : FiniteMeasure (Ico (0 : ℝ) 1))
            (finiteDiracIoc ⟨(1 : ℝ), by norm_num⟩) t :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            (0 : FiniteMeasure (Ico (0 : ℝ) 1))
            (finiteDiracIoc ⟨(1 : ℝ), by norm_num⟩) (⟨1, by norm_num⟩ : Icc (0 : ℝ) 3) :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) = ε := by
  dsimp only
  refine ⟨lt_of_le_of_ne (apply_nonneg N _) (Ne.symm fun h0 ↦
    signedDiracIco_ne_zero _ (N.eq_zero_of_map_eq_zero' _ h0)), fun δ hδ ↦ ?_⟩
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_le : r ≤ 1 / 2 := min_le_right _ _
  let t : Icc (0 : ℝ) 3 := ⟨1 - r, by linarith, by linarith⟩
  refine ⟨t, ?_, ?_⟩
  · have hsub : (t : ℝ) - 1 = -r := by dsimp [t]; ring
    rw [hsub, abs_neg, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · have ht_not : ¬ ((1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 3) := fun h ↦ by
      have : (t : ℝ) < 1 := by dsimp [t]; linarith
      linarith [h.1]
    let tOne : Icc (0 : ℝ) 3 := ⟨1, by norm_num⟩
    have h1_mem : (1 : ℝ) ≤ (tOne : ℝ) ∧ (tOne : ℝ) < 3 := by norm_num [tOne]
    have ht_eq : lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc ⟨(1 : ℝ), by norm_num⟩) t = 0 := by
      rw [exampleDelta1_eq_lagrangianSolution t, dite_eq_right ht_not]
    have h1_eq : lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
        (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (finiteDiracIoc ⟨(1 : ℝ), by norm_num⟩) tOne =
        finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩ := by
      rw [exampleDelta1_eq_lagrangianSolution tOne, dite_eq_left h1_mem]
      congr 1; ext; norm_num [tOne]
    rw [ht_eq, h1_eq, toSignedMeasure_finiteZero, zero_sub, map_neg_eq_map,
      toSignedMeasure_finiteDiracIco]

/-- **Formalization note 4 counterexample (Example 4.11)**: at `T = 1`, `δ = 1 / 2`
(`x₀ = δ / 2 = 1 / 4`), `ε = T / 2 = 1 / 2`, the solution `Φ 1` for `ρ₀ = δ_{1/4}`, `μ = 0` is
`δ_{3/4}`, so `φ(Φ 1 - 0) = 1 / 4 < 1 / 2 = ε`, showing that `φ(Φ_T - 0) = x₀ + T / 2 ≥ ε` fails
when `x₀ + T / 2 > 1 / 2`. -/
theorem erratum4_g_no_good_counterexample :
    let T : ℝ := 1
    let δ : ℝ := 1 / 2
    let ε : ℝ := T / 2
    let x₀ : Ico (0 : ℝ) 1 := ⟨δ / 2, by norm_num⟩
    let ρ₀ := finiteDiracIco x₀
    let Φ := lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : 0 ≤ T) ρ₀
      (0 : FiniteMeasure (Ioc (0 : ℝ) T))
    let Φ₀ := lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : 0 ≤ T)
      (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) T))
    (0 < T ∧ T ≤ 1) ∧ (0 < δ ∧ δ < 1) ∧
    phiSeminorm ((ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure - 0) < δ ∧
    phiSeminorm ((Φ ⟨T, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
      (Φ₀ ⟨T, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) = 1 / 4 ∧
    phiSeminorm ((Φ ⟨T, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
      (Φ₀ ⟨T, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) ≠ (x₀ : ℝ) + T / 2 ∧
    phiSeminorm ((Φ ⟨T, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
      (Φ₀ ⟨T, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  dsimp only
  have hρ₀ : phiSeminorm ((finiteDiracIco ⟨(1 / 2 : ℝ) / 2, by norm_num⟩ :
      Measure (Ico (0 : ℝ) 1)).toSignedMeasure - 0) = 1 / 4 := by
    rw [sub_zero, toSignedMeasure_finiteDiracIco, phiSeminorm_signedDiracIco,
      hatWeight_eq_self ⟨by norm_num, by norm_num⟩]; norm_num
  have hΦ_eq : lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
      (finiteDiracIco ⟨(1 / 2 : ℝ) / 2, by norm_num⟩) (0 : FiniteMeasure (Ioc (0 : ℝ) 1))
      ⟨1, by norm_num⟩ = finiteDiracIco ⟨3 / 4, by norm_num⟩ := by
    rw [← scaledFiniteDiracIco_one, lagrangianSolution_scaledFiniteDiracIco]
    have hlt : ((⟨(1 / 2 : ℝ) / 2, by norm_num⟩ : Ico (0 : ℝ) 1) : ℝ) +
        (1 : ℝ) / (1 + ((1 : ℝ≥0) : ℝ)) < 1 := by norm_num
    rw [dite_eq_left hlt, scaledFiniteDiracIco_one]; congr 1; ext; norm_num
  have hΦ₀_eq : lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
      (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 1)) ⟨1, by norm_num⟩ =
      0 := lagrangianSolution_zero_zero _ _ _
  have hphi_T : phiSeminorm
      ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
          (finiteDiracIco ⟨(1 / 2 : ℝ) / 2, by norm_num⟩) (0 : FiniteMeasure (Ioc (0 : ℝ) 1))
          ⟨1, by norm_num⟩ : Measure _).toSignedMeasure -
        (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
          (0 : FiniteMeasure (Ico (0 : ℝ) 1)) (0 : FiniteMeasure (Ioc (0 : ℝ) 1))
          ⟨1, by norm_num⟩ : Measure _).toSignedMeasure) = 1 / 4 := by
    rw [hΦ_eq, hΦ₀_eq, toSignedMeasure_finiteZero, sub_zero, toSignedMeasure_finiteDiracIco,
      phiSeminorm_signedDiracIco, hatWeight_eq_one_sub ⟨by norm_num, by norm_num⟩]; norm_num
  rw [hρ₀, hphi_T]; norm_num

/-- Repaired non-continuity at `0` under `phiSeminorm` for `0 < T ≤ 1 / 2`: setting
`ε = T / 2`, for every `δ > 0` there is `ρ₀ = δ_{x₀}` with `φ(ρ₀ - 0) = x₀ < δ` and
`φ(Φ_T(ρ₀, 0) - 0) = x₀ + T / 2 ≥ ε`. -/
theorem exampleGNoGood_not_continuous_phiSeminorm {T : ℝ} (hT₀ : 0 < T) (hT₁ : T ≤ 1 / 2) :
    ¬ ∀ ε > 0, ∃ δ > 0, ∀ ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1),
      phiSeminorm ((ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure - 0) < δ →
      phiSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity hT₀.le ρ₀
            (0 : FiniteMeasure (Ioc (0 : ℝ) T)) ⟨T, right_mem_Icc.mpr hT₀.le⟩ :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity hT₀.le
            (0 : FiniteMeasure (Ico (0 : ℝ) 1))
            (0 : FiniteMeasure (Ioc (0 : ℝ) T)) ⟨T, right_mem_Icc.mpr hT₀.le⟩ :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  intro hcont
  obtain ⟨δ, hδ, hlt⟩ := hcont (T / 2) (half_pos hT₀)
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  let x₀ : Ico (0 : ℝ) 1 := ⟨δ' / 2, by linarith, by linarith⟩
  let ρ₀ := finiteDiracIco x₀
  have hx₀_nn : (0 : ℝ) ≤ (x₀ : ℝ) := by change 0 ≤ δ' / 2; linarith
  have hx₀_half : (x₀ : ℝ) ≤ 1 / 2 := by change δ' / 2 ≤ 1 / 2; linarith
  have hρ₀ : phiSeminorm ((ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure - 0) < δ := by
    rw [sub_zero, toSignedMeasure_finiteDiracIco, phiSeminorm_signedDiracIco,
      hatWeight_eq_self ⟨hx₀_nn, hx₀_half⟩]
    exact (half_lt_self hδ').trans_le (min_le_left _ _)
  have hsum_le : (x₀ : ℝ) + T / 2 ≤ 1 / 2 := by change δ' / 2 + T / 2 ≤ 1 / 2; linarith
  have hsum_lt : (x₀ : ℝ) + T / 2 < 1 := by linarith
  have hΦ_eq : lagrangianSolution isVelocityLaw_canonicalVelocity hT₀.le ρ₀
      (0 : FiniteMeasure (Ioc (0 : ℝ) T)) ⟨T, right_mem_Icc.mpr hT₀.le⟩ =
      finiteDiracIco ⟨(x₀ : ℝ) + T / 2, ⟨by linarith, hsum_lt⟩⟩ := by
    change lagrangianSolution isVelocityLaw_canonicalVelocity hT₀.le (finiteDiracIco x₀)
      (0 : FiniteMeasure (Ioc (0 : ℝ) T)) ⟨T, right_mem_Icc.mpr hT₀.le⟩ = _
    rw [← scaledFiniteDiracIco_one, lagrangianSolution_scaledFiniteDiracIco]
    have hcond : (x₀ : ℝ) + T / (1 + ((1 : ℝ≥0) : ℝ)) < 1 := by norm_num; linarith
    rw [dite_eq_left hcond, scaledFiniteDiracIco_one]; congr 1; ext; norm_num
  have hres := hlt ρ₀ hρ₀
  rw [hΦ_eq, lagrangianSolution_zero_zero, toSignedMeasure_finiteZero, sub_zero,
    toSignedMeasure_finiteDiracIco, phiSeminorm_signedDiracIco,
    hatWeight_eq_self ⟨by linarith, hsum_le⟩] at hres
  linarith [show (0 : ℝ) < (x₀ : ℝ) by change 0 < δ' / 2; linarith]

/-- Exact two-Dirac `psiSeminorm` evolution formula for `α = canonicalVelocity`, `μ = 0`, and
single-atom initial data of masses `M ≥ m ≥ 1` at `0 ≤ a ≤ b < 1 / 2` over `0 ≤ t ≤ 1`. -/
theorem exampleHMaybeGood_psiSeminorm_eq {T : ℝ} (hT : 0 ≤ T) {a b : Ico (0 : ℝ) 1}
    (hab : (a : ℝ) ≤ b) (hb : (b : ℝ) < 1 / 2) {m M : ℝ≥0} (hm : 1 ≤ (m : ℝ)) (hmM : m ≤ M)
    (t : Icc (0 : ℝ) T) (ht1 : (t : ℝ) ≤ 1) :
    let a' : ℝ := (a : ℝ) + (t : ℝ) / (1 + (M : ℝ))
    let b' : ℝ := (b : ℝ) + (t : ℝ) / (1 + (m : ℝ))
    psiSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity hT
            (scaledFiniteDiracIco M a) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity hT
            (scaledFiniteDiracIco m b) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) =
      (M : ℝ) * (1 - a') - (m : ℝ) * (1 - b') * (1 - (b' - a')) := by
  intro a' b'
  have ha'1 : a' < 1 := by
    dsimp only [a']
    have hdiv : (t : ℝ) / (1 + (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [show (1 : ℝ) ≤ M from hm.trans hmM, ht1]
    linarith [hab, hb]
  have hb'1 : b' < 1 := by
    dsimp only [b']
    have hdiv : (t : ℝ) / (1 + (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hm, ht1]
    linarith [hb]
  have ha'b' : a' ≤ b' := by
    dsimp only [a', b']
    have hdiv : (t : ℝ) / (1 + (M : ℝ)) ≤ (t : ℝ) / (1 + (m : ℝ)) :=
      div_le_div_of_nonneg_left t.2.1 (by positivity) (by linarith [show (m : ℝ) ≤ M from hmM])
    linarith
  have ha'0 : 0 ≤ a' := add_nonneg a.2.1 (div_nonneg t.2.1 (by positivity))
  have hb'0 : 0 ≤ b' := add_nonneg b.2.1 (div_nonneg t.2.1 (by positivity))
  let x' : Ico (0 : ℝ) 1 := ⟨a', ⟨ha'0, ha'1⟩⟩
  let y' : Ico (0 : ℝ) 1 := ⟨b', ⟨hb'0, hb'1⟩⟩
  have hsol1 : lagrangianSolution isVelocityLaw_canonicalVelocity hT
      (scaledFiniteDiracIco M a) 0 t = scaledFiniteDiracIco M x' := by
    rw [lagrangianSolution_scaledFiniteDiracIco, dite_eq_left ha'1]
  have hsol2 : lagrangianSolution isVelocityLaw_canonicalVelocity hT
      (scaledFiniteDiracIco m b) 0 t = scaledFiniteDiracIco m y' := by
    rw [lagrangianSolution_scaledFiniteDiracIco, dite_eq_left hb'1]
  rw [hsol1, hsol2, toSignedMeasure_scaledFiniteDiracIco, toSignedMeasure_scaledFiniteDiracIco]
  exact (psiSeminorm_twoDirac_eq (a := x') (b := y') ha'b' hm hmM).trans
    (by change ((M : ℝ) - m) * (1 - a') + m * (b' - a') * (2 - b') = _; ring)

/-- **Formalization note 5 counterexample (Example 4.14, equation (4.38))**: for
`a = 0, t = 0, δ = 1 / 4, m = 1, M = 1 + 1 / 16, b = 1 / 16`, all hypotheses of Example 4.14 hold
(`0 ≤ a ≤ b < 1 / 2`, `1 = m ≤ M`, `0 ≤ t ≤ 1`, `2 |M - m| < δ`, `|b - a| < δ`,
`ψ(ρ₂₀ - ρ₁₀) < δ`), while the rational upper bound in equation (4.38) (line 2290) for
`ψ(ρ_{2t} - ρ_{1t})` is strictly negative and thus strictly smaller than `ψ(ρ_{2t} - ρ_{1t})`. -/
theorem erratum5_h_maybe_good_counterexample :
    let a : Ico (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let b : Ico (0 : ℝ) 1 := ⟨1 / 16, by norm_num⟩
    let m : ℝ≥0 := 1
    let M : ℝ≥0 := ⟨1 + 1 / 16, by norm_num⟩
    let δ : ℝ := 1 / 4
    let t : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let claimedRHS : ℝ := 2 * δ * (2 * δ ^ 2 + (4 * (a : ℝ) + 2 * (t : ℝ) - 2) * δ +
      (1 / 2) * (t : ℝ) ^ 2 + ((a : ℝ) + 2) * (t : ℝ) + 8 * (a : ℝ) - 12) / (8 + 4 * δ)
    let lhs := psiSeminorm
      ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
          (scaledFiniteDiracIco M a) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
          (scaledFiniteDiracIco m b) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure)
    2 * |(M : ℝ) - m| < δ ∧ |(b : ℝ) - a| < δ ∧
    psiSeminorm ((M : ℝ) • signedDiracIco a - (m : ℝ) • signedDiracIco b) < δ ∧
    claimedRHS < 0 ∧ claimedRHS < lhs := by
  dsimp only
  let a : Ico (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Ico (0 : ℝ) 1 := ⟨1 / 16, by norm_num⟩
  let m : ℝ≥0 := 1
  let M : ℝ≥0 := ⟨1 + 1 / 16, by norm_num⟩
  have hM_val : (M : ℝ) = 17 / 16 := by change ((1 + 1 / 16 : ℝ)) = 17 / 16; norm_num
  have hm_val : (m : ℝ) = 1 := rfl
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by norm_num [hm_val]
  have hmM_le : m ≤ M := by change (m : ℝ) ≤ (M : ℝ); linarith
  have h0 : psiSeminorm ((M : ℝ) • signedDiracIco a - (m : ℝ) • signedDiracIco b) = 47 / 256 := by
    rw [psiSeminorm_twoDirac_eq (a := a) (b := b) (m := (m : ℝ)) (M := (M : ℝ))
      (by norm_num) hm_ge hmM_le]
    norm_num [a, b, hm_val, hM_val]
  have h1 : psiSeminorm
      ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
          (scaledFiniteDiracIco M a) 0 ⟨0, by norm_num⟩ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num : (0 : ℝ) ≤ 1)
          (scaledFiniteDiracIco m b) 0 ⟨0, by norm_num⟩ :
          Measure (Ico (0 : ℝ) 1)).toSignedMeasure) = 47 / 256 := by
    rw [exampleHMaybeGood_psiSeminorm_eq (by norm_num) (a := a) (b := b) (by norm_num)
      (by norm_num) (m := m) (M := M) hm_ge hmM_le ⟨0, by norm_num⟩ (by norm_num)]
    norm_num [a, b, hm_val, hM_val]
  rw [h0, h1, hM_val, hm_val]; norm_num

/-- True continuity conclusion of the two-Dirac exit-weighted example: for every `t ∈ [0, 1]`
and `ε > 0`, choosing `δ = ε / 5 > 0` ensures `ψ(Φ₁ t - Φ₂ t) < ε` whenever
`ψ(M δ_a - δ_b) < δ` for `0 ≤ a ≤ b < 1 / 2` and `M ≥ 1`. -/
theorem exampleHMaybeGood_continuous {T : ℝ} (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) (ht1 : (t : ℝ) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (a b : Ico (0 : ℝ) 1) (M : ℝ≥0),
      (a : ℝ) ≤ b → (b : ℝ) < 1 / 2 → (1 : ℝ) ≤ M →
      psiSeminorm ((M : ℝ) • signedDiracIco a - signedDiracIco b) < δ →
      psiSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity hT
            (scaledFiniteDiracIco M a) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity hT
            (finiteDiracIco b) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  refine ⟨ε / 5, by positivity, fun a b M hab hb hM hinit ↦ ?_⟩
  have hinit_eq : psiSeminorm ((M : ℝ) • signedDiracIco a - signedDiracIco b) =
      ((M : ℝ) - 1) * (1 - (a : ℝ)) + 1 * ((b : ℝ) - a) * (2 - b) := by
    simpa only [one_smul] using psiSeminorm_twoDirac_eq hab le_rfl hM
  have hM1_nn : 0 ≤ (M : ℝ) - 1 := sub_nonneg.mpr hM
  have hba_nn : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab
  have hM_bound : (M : ℝ) - 1 < 2 * (ε / 5) := by
    have h1 : ((M : ℝ) - 1) * (1 / 2) ≤ ((M : ℝ) - 1) * (1 - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hab, hb]) hM1_nn
    have h2 : 0 ≤ 1 * ((b : ℝ) - a) * (2 - b) := by
      rw [one_mul]; exact mul_nonneg hba_nn (by linarith [hb])
    linarith [hinit_eq, hinit]
  have hba_bound : (b : ℝ) - a < ε / 5 := by
    have h1 : (b : ℝ) - a ≤ 1 * ((b : ℝ) - a) * (2 - b) := by
      rw [one_mul]; exact le_mul_of_one_le_right hba_nn (by linarith [hb])
    have h2 : 0 ≤ ((M : ℝ) - 1) * (1 - (a : ℝ)) := mul_nonneg hM1_nn (by linarith [a.2.2])
    linarith [hinit_eq, hinit]
  have hsol_eq : psiSeminorm
      ((lagrangianSolution isVelocityLaw_canonicalVelocity hT
          (scaledFiniteDiracIco M a) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (lagrangianSolution isVelocityLaw_canonicalVelocity hT
          (finiteDiracIco b) 0 t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) =
      ((M : ℝ) - 1) * (1 - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ)))) +
        1 * (((b : ℝ) + (t : ℝ) / 2) - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ)))) *
          (2 - ((b : ℝ) + (t : ℝ) / 2)) := by
    rw [← scaledFiniteDiracIco_one b,
      exampleHMaybeGood_psiSeminorm_eq hT hab hb le_rfl hM t ht1]
    norm_num; ring
  have h1a' : 1 - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ))) ≤ 1 := by
    have := div_nonneg t.2.1 (by positivity : 0 ≤ 1 + (M : ℝ)); linarith [a.2.1]
  have h2b' : 2 - ((b : ℝ) + (t : ℝ) / 2) ≤ 2 := by linarith [b.2.1, t.2.1]
  have hgap : ((b : ℝ) + (t : ℝ) / 2) - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ))) ≤
      ((b : ℝ) - a) + ((M : ℝ) - 1) / 4 := by
    have hdiff : (t : ℝ) / 2 - (t : ℝ) / (1 + (M : ℝ)) =
        (t : ℝ) * ((M : ℝ) - 1) / (2 * (1 + (M : ℝ))) := by
      have hne : (1 + (M : ℝ)) ≠ 0 := by positivity
      field_simp; ring
    have hnum : (t : ℝ) * ((M : ℝ) - 1) ≤ 1 * ((M : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right ht1 hM1_nn
    have hfrac : (t : ℝ) * ((M : ℝ) - 1) / (2 * (1 + (M : ℝ))) ≤ ((M : ℝ) - 1) / 4 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    linarith
  have hgap_nn : 0 ≤ ((b : ℝ) + (t : ℝ) / 2) - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ))) := by
    have := div_le_div_of_nonneg_left t.2.1 zero_lt_two (by linarith : (2 : ℝ) ≤ 1 + (M : ℝ))
    linarith
  have hp1 : ((M : ℝ) - 1) * (1 - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ)))) ≤ (M : ℝ) - 1 :=
    mul_le_of_le_one_right hM1_nn h1a'
  have hp2 : 1 * (((b : ℝ) + (t : ℝ) / 2) - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ)))) *
      (2 - ((b : ℝ) + (t : ℝ) / 2)) ≤ 2 * (((b : ℝ) - a) + ((M : ℝ) - 1) / 4) := by
    rw [one_mul]
    calc (((b : ℝ) + (t : ℝ) / 2) - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ)))) *
          (2 - ((b : ℝ) + (t : ℝ) / 2))
        ≤ (((b : ℝ) + (t : ℝ) / 2) - ((a : ℝ) + (t : ℝ) / (1 + (M : ℝ)))) * 2 :=
          mul_le_mul_of_nonneg_left h2b' hgap_nn
      _ ≤ (((b : ℝ) - a) + ((M : ℝ) - 1) / 4) * 2 := mul_le_mul_of_nonneg_right hgap zero_le_two
      _ = 2 * (((b : ℝ) - a) + ((M : ℝ) - 1) / 4) := by ring
  linarith

end ExamplesAndErrata

/-! ### 2. Joint intended-domain non-vacuity benchmark -/

section NonVacuityBenchmark

attribute [local instance] Measure.Subtype.measureSpace

private instance instNullSingletonVolumeIco :
    NullSingletonClass (volume : Measure (Ico (0 : ℝ) 1)) :=
  ⟨fun x ↦ by
    rw [Measure.Subtype.volume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ h ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr h)
      volume (measurableSet_singleton x), image_singleton, measure_singleton]⟩

private instance instNullSingletonVolumeIocTwo :
    NullSingletonClass (volume : Measure (Ioc (0 : ℝ) 2)) :=
  ⟨fun x ↦ by
    rw [Measure.Subtype.volume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ h ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr h)
      volume (measurableSet_singleton x), image_singleton, measure_singleton]⟩

private instance instIsFiniteMeasureVolumeIco :
    IsFiniteMeasure (volume : Measure (Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
      exact ENNReal.ofReal_lt_top⟩

private instance instIsFiniteMeasureVolumeIocTwo :
    IsFiniteMeasure (volume : Measure (Ioc (0 : ℝ) 2)) :=
  ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩

/-- Mixed Lebesgue-plus-atomic initial state measure on `[0, 1)` combining Lebesgue volume with
two point masses at `1 / 4` and `3 / 4`. -/
def benchmarkMixedState : FiniteMeasure (Ico (0 : ℝ) 1) :=
  ⟨(volume : Measure (Ico (0 : ℝ) 1)) + Measure.dirac ⟨1 / 4, by norm_num⟩ +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac ⟨3 / 4, by norm_num⟩),
    ⟨by simp [ENNReal.add_lt_top, measure_lt_top]⟩⟩

/-- Mixed Lebesgue-plus-atomic boundary influx measure on `(0, 2]` combining Lebesgue volume with
two point masses at `1` and `3 / 2`. -/
def benchmarkMixedInflux : FiniteMeasure (Ioc (0 : ℝ) 2) :=
  ⟨(volume : Measure (Ioc (0 : ℝ) 2)) + Measure.dirac ⟨1, by norm_num⟩ +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac ⟨3 / 2, by norm_num⟩),
    ⟨by simp [ENNReal.add_lt_top, measure_lt_top]⟩⟩

private lemma hasZeroSingularContinuousPart_volume_add_two_diracs {X : Type*} [MeasureSpace X]
    [MeasurableSingletonClass X] [SigmaFinite (@volume X ‹_›)]
    [NullSingletonClass (@volume X ‹_›)] {c : ℝ≥0∞} (hc : 0 < c) {p₁ p₂ : X}
    (ν : FiniteMeasure X)
    (hν : (ν : Measure X) = (volume : Measure X) + Measure.dirac p₁ + c • Measure.dirac p₂) :
    HasZeroSingularContinuousPart ν := by
  rw [hasZeroSingularContinuousPart_iff_forall_null_disjoint]; intro E hE hvol hdisj
  have hp₁ : p₁ ∈ Measure.positiveSingletons (ν : Measure X) := by
    rw [Measure.mem_positiveSingletons_iff, hν, add_apply, add_apply,
      Measure.dirac_apply_of_mem (mem_singleton p₁)]; exact ne_of_gt (by positivity)
  have hp₂ : p₂ ∈ Measure.positiveSingletons (ν : Measure X) := by
    rw [Measure.mem_positiveSingletons_iff, hν, add_apply, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_singleton p₂), smul_eq_mul, mul_one]
    exact ne_of_gt (lt_of_lt_of_le hc le_add_self)
  have hp₁E : p₁ ∉ E := Set.disjoint_left.mp hdisj.symm hp₁
  have hp₂E : p₂ ∉ E := Set.disjoint_left.mp hdisj.symm hp₂
  rw [hν, add_apply, add_apply, hvol, Measure.dirac_apply' _ hE, indicator_of_notMem hp₁E,
    smul_apply, Measure.dirac_apply' _ hE, indicator_of_notMem hp₂E, smul_zero, zero_add, zero_add]

private lemma volume_add_two_diracs_ne_zero {X : Type*} [MeasureSpace X]
    [MeasurableSingletonClass X] [NullSingletonClass (@volume X ‹_›)] (ν : FiniteMeasure X)
    {c : ℝ≥0∞} {p₁ p₂ : X}
    (hν : (ν : Measure X) = (volume : Measure X) + Measure.dirac p₁ + c • Measure.dirac p₂)
    (hvol : (0 : ℝ≥0∞) < (volume : Measure X) Set.univ) :
    (ν : Measure X).atomicPart ≠ 0 ∧ (ν : Measure X).diffusePart ≠ 0 := by
  have hfin : IsFiniteMeasure (volume : Measure X) := by
    refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (ν : Measure X) Set.univ)⟩
    rw [hν, add_apply, add_apply]; exact le_self_add.trans le_self_add
  have hsf : SFinite (volume : Measure X) := inferInstance
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := congrArg (fun m : Measure X ↦ m {p₁}) h0
    rw [Measure.atomicPart_apply_singleton, FunLike.coe_zero, Pi.zero_apply, hν, add_apply,
      add_apply, Measure.dirac_apply_of_mem (mem_singleton p₁)] at h1; simp at h1
  · have h1 := congrArg (fun m : Measure X ↦ m Set.univ) h0
    rw [Measure.diffusePart_apply _ _ MeasurableSet.univ, univ_inter, FunLike.coe_zero,
      Pi.zero_apply] at h1
    set P := Measure.positiveSingletons (ν : Measure X)
    have hP_null : (volume : Measure X) P = 0 :=
      (Measure.countable_positiveSingletons _).measure_zero _
    have hsplit := measure_add_measure_compl (μ := (volume : Measure X))
      (Measure.measurableSet_positiveSingletons (ν : Measure X))
    rw [hP_null, zero_add] at hsplit
    have hle : (volume : Measure X) Pᶜ ≤ (ν : Measure X) Pᶜ := by
      rw [hν, add_apply, add_apply]; exact le_self_add.trans le_self_add
    rw [h1, nonpos_iff_eq_zero] at hle; rw [hle] at hsplit; exact hvol.ne' hsplit.symm

/-- Joint non-vacuity benchmark on `[0, 1)` and `(0, 2]` with `canonicalVelocity`: simultaneously
satisfies all standing hypotheses (`0 < 2`, `IsVelocityLaw canonicalVelocity 1`, zero singular
continuous parts, nontrivial atomic and diffuse parts on both `ρ₀` and `μ`), and instantiates
global solution regularity, time continuity under `φ`, and almost continuity in initial data on
two distinct mixed initial states at zero `φ`-distance (`benchmarkMixedState` and
`benchmarkMixedState + finiteDiracIco 0`), so the `φ(ρ₁ - ρ₀) < δ` antecedent is strictly
inhabited for every `δ > 0`. -/
theorem regularity_joint_nonvacuity_benchmark :
    let ρ₁ := benchmarkMixedState + finiteDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩
    (0 : ℝ) < 2 ∧
    IsVelocityLaw canonicalVelocity 1 ∧
    HasZeroSingularContinuousPart benchmarkMixedState ∧
    HasZeroSingularContinuousPart benchmarkMixedInflux ∧
    (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).atomicPart ≠ 0 ∧
    (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).diffusePart ≠ 0 ∧
    (benchmarkMixedInflux : Measure (Ioc (0 : ℝ) 2)).atomicPart ≠ 0 ∧
    (benchmarkMixedInflux : Measure (Ioc (0 : ℝ) 2)).diffusePart ≠ 0 ∧
    ρ₁ ≠ benchmarkMixedState ∧
    phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
      (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) = 0 ∧
    (∀ t : Icc (0 : ℝ) 2,
      HasZeroSingularContinuousPart
        (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
          benchmarkMixedState benchmarkMixedInflux t)) ∧
    (∀ t₀ : Icc (0 : ℝ) 2, ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) 2, |(t : ℝ) - t₀| < δ →
      phiSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            benchmarkMixedState benchmarkMixedInflux t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            benchmarkMixedState benchmarkMixedInflux t₀ :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∃ τ > 0, ∀ t : Icc (0 : ℝ) 2,
      phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < δ →
      (t : ℝ) < τ →
      phiSeminorm
        ((lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            ρ₁ benchmarkMixedInflux t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution isVelocityLaw_canonicalVelocity (by norm_num)
            benchmarkMixedState benchmarkMixedInflux t :
            Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε) := by
  intro ρ₁
  have hρ₀_sc : HasZeroSingularContinuousPart benchmarkMixedState :=
    hasZeroSingularContinuousPart_volume_add_two_diracs (by norm_num) benchmarkMixedState rfl
  have hμ_sc : HasZeroSingularContinuousPart benchmarkMixedInflux :=
    hasZeroSingularContinuousPart_volume_add_two_diracs (by norm_num) benchmarkMixedInflux rfl
  have hvol₁ : (volume : Measure (Ico (0 : ℝ) 1)) Set.univ = 1 := by
    rw [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]; norm_num
  have hvol₂ : (volume : Measure (Ioc (0 : ℝ) 2)) Set.univ = 2 := by
    rw [Measure.Subtype.volume_univ measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc]; norm_num
  obtain ⟨hρ₀_atom, hρ₀_diff⟩ := volume_add_two_diracs_ne_zero benchmarkMixedState rfl
    (by rw [hvol₁]; norm_num)
  obtain ⟨hμ_atom, hμ_diff⟩ := volume_add_two_diracs_ne_zero benchmarkMixedInflux rfl
    (by rw [hvol₂]; norm_num)
  have hsub_eq : ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
      (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) =
      signedDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩ := by
    ext E hE
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, signedDiracIco_def,
      Measure.toSignedMeasure_apply_measurable hE,
      show (ρ₁ : Measure (Ico (0 : ℝ) 1)) =
        (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)) +
          Measure.dirac ⟨0, left_mem_Ico.mpr zero_lt_one⟩ from rfl,
      measureReal_def, measureReal_def, measureReal_def, add_apply,
      ENNReal.toReal_add (measure_ne_top _ E) (measure_ne_top _ E), add_sub_cancel_left]
  have hne : ρ₁ ≠ benchmarkMixedState := by
    intro heq
    have h0 : signedDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩ = 0 := by
      rw [← hsub_eq, heq, sub_self]
    have h1 := congrArg (fun ν : SignedMeasure (Ico (0 : ℝ) 1) ↦ ν Set.univ) h0
    simp [signedDiracIco_apply MeasurableSet.univ] at h1
  have hphi0 : phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
      (benchmarkMixedState : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) = 0 := by
    rw [hsub_eq, phiSeminorm_signedDiracIco_zero]
  refine ⟨by norm_num, isVelocityLaw_canonicalVelocity, hρ₀_sc, hμ_sc, hρ₀_atom, hρ₀_diff,
    hμ_atom, hμ_diff, hne, hphi0, fun t ↦ lagrangianSolution_hasZeroSingularContinuousPart
      isVelocityLaw_canonicalVelocity (by norm_num) hρ₀_sc hμ_sc t,
    phiSeminorm_lagrangianSolution_continuous isVelocityLaw_canonicalVelocity (by norm_num)
      benchmarkMixedState benchmarkMixedInflux,
    fun ε hε ↦ exists_pos_phiSeminorm_lagrangianSolution_lt isVelocityLaw_canonicalVelocity
      (by norm_num : (0 : ℝ) ≤ 2) benchmarkMixedInflux benchmarkMixedState ρ₁ hε⟩

end NonVacuityBenchmark

end Papers.arxiv_1903_00797
