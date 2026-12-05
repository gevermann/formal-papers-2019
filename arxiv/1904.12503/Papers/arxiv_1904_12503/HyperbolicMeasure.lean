module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12503.HyperbolicGeometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hyperbolic Measure Estimates for Hyperbolic Random Graphs

This module proves the measure-theoretic Fubini, domination-probability, neighborhood-measure,
and expected-intersecting-arcs estimates of Bläsius–Fischbeck–Friedrich–Katzmann
(`arXiv:1904.12503`, Sections 2, 3.1, and 3.2):

1. One-shot Fubini formula `hrgPointMeasure_real_radial_angle` and exact disk measure
   `hrgPointMeasure_real_disk`.
2. **Lemma `lem:domination-probability` (`hyperbolic_vertex_cover_arxiv.tex:524-565`)**:
   asymptotic formula for `μ(D(u))` when `r(u) ≥ R / 2`.
3. **Gugelmann–Panagiotou–Peter Lemma 3.2** (proved directly under standard Lean axioms):
   lower and upper bounds on `μ(B_u(R) ∩ B_O(R))` for `r(u) ≥ R / 2`.
4. **Lemma `lem:expected-intersecting-arcs` (`hyperbolic_vertex_cover_arxiv.tex:689-730`)**:
   upper bound on `μ(A_r)` for `r ≥ R / 2`.

## Main results

* `Papers.arxiv_1904_12503.hrgPointMeasure_real_radial_angle`
* `Papers.arxiv_1904_12503.hrgPointMeasure_real_disk`
* `Papers.arxiv_1904_12503.domination_probability_asymptotic`
* `Papers.arxiv_1904_12503.neighborhood_measure_bounds`
* `Papers.arxiv_1904_12503.expected_intersecting_arcs_le`
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory Filter Real
open scoped MeasureTheory ENNReal

/-! ### One-Shot Fubini Formula for Radial-Angle Regions under `hrgPointMeasure` -/

/-- Angular fiber Lebesgue measure: for any `φ₀ : ℝ` and `t ∈ [0, π]`,
`volume {φ ∈ Icc 0 (2π) | angularDist φ₀ φ ≤ t} = ENNReal.ofReal (2 * t)`. -/
lemma volume_angularDist_le (φ₀ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    volume (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist φ₀ φ ≤ t}) =
      ENNReal.ofReal (2 * t) := by
  let a := toIcoMod Real.two_pi_pos 0 φ₀
  have ha_mem : a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 φ₀
  have hset_eq : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      angularDist φ₀ φ ≤ t ↔ angularDist a φ ≤ t := by
    intro φ _
    rw [angularDist_eq_abs_angle_toReal, angularDist_eq_abs_angle_toReal]
    have hcoe : ((a : ℝ) : Real.Angle) = ((φ₀ : ℝ) : Real.Angle) := by simp [a]
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hcoe]
  have hcap : Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist φ₀ φ ≤ t} =
      Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t} := by
    ext φ; exact ⟨fun h => ⟨h.1, (hset_eq φ h.1).mp h.2⟩, fun h => ⟨h.1, (hset_eq φ h.1).mpr h.2⟩⟩
  rw [hcap]
  -- Helper characterizing `angularDist a φ ≤ t` for `a, φ ∈ [0, 2π]`
  have hchar : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      angularDist a φ ≤ t ↔ |a - φ| ≤ t ∨ 2 * Real.pi - t ≤ |a - φ| := by
    intro φ hφ
    rw [angularDist_eq_paper ⟨ha_mem.1, ha_mem.2.le⟩ hφ]
    by_cases hpi : |a - φ| ≤ Real.pi
    · rw [abs_of_nonneg (by linarith)]
      exact ⟨fun h => Or.inl (by linarith), by rintro (h | h) <;> linarith⟩
    · push Not at hpi
      rw [abs_of_neg (by linarith)]
      exact ⟨fun h => Or.inr (by linarith), by rintro (h | h) <;> linarith⟩
  by_cases h1 : t ≤ a
  · by_cases h2 : a + t ≤ 2 * Real.pi
    · -- Case 1: `[a - t, a + t] ⊆ [0, 2π]` (modulo `{0, 2π}` at the circle seam)
      have hsub1 : Set.Icc (a - t) (a + t) ⊆
          Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t} := by
        rintro φ ⟨hlo, hhi⟩
        have hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith, by linarith⟩
        exact ⟨hφ, (hchar φ hφ).mpr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))⟩
      have hsub2 : Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t} ⊆
          Set.Icc (a - t) (a + t) ∪ ({0} ∪ {2 * Real.pi}) := by
        rintro φ ⟨hφ, hd⟩
        by_cases h0 : φ = 0
        · exact Or.inr (Or.inl h0)
        · by_cases h2pi : φ = 2 * Real.pi
          · exact Or.inr (Or.inr h2pi)
          · left
            rcases (hchar φ hφ).mp hd with h | h
            · exact ⟨by linarith [(abs_le.mp h).2], by linarith [(abs_le.mp h).1]⟩
            · rcases le_total a φ with hle | hle
              · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
                have : φ < 2 * Real.pi := lt_of_le_of_ne hφ.2 h2pi
                linarith
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
                have : 0 < φ := lt_of_le_of_ne hφ.1 (Ne.symm h0)
                linarith
      have hnull : volume ({(0 : ℝ)} ∪ {2 * Real.pi}) = 0 :=
        measure_union_null volume_singleton volume_singleton
      have hle1 : volume (Set.Icc (a - t) (a + t)) ≤
          volume (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t}) :=
        measure_mono hsub1
      have hle2 : volume (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t}) ≤
          volume (Set.Icc (a - t) (a + t)) :=
        (measure_mono hsub2).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      rw [le_antisymm hle2 hle1, Real.volume_Icc]; congr 1; ring
    · -- Case 2: wraps past `2π`: `[0, a + t - 2π] ∪ [a - t, 2π]`
      push Not at h2
      have hsub_ae : Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t} =
          Set.Icc (0 : ℝ) (a + t - 2 * Real.pi) ∪ Set.Icc (a - t) (2 * Real.pi) := by
        ext φ
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨hφ, hd⟩
          rcases (hchar φ hφ).mp hd with h | h
          · exact Or.inr ⟨by linarith [(abs_le.mp h).2], hφ.2⟩
          · rcases le_total a φ with hle | hle
            · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h; linarith [hφ.2]
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h; exact Or.inl ⟨hφ.1, by linarith⟩
        · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
          · have hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hlo, by linarith [ha_mem.2, htpi]⟩
            refine ⟨hφ, (hchar φ hφ).mpr (Or.inr ?_)⟩
            rw [abs_of_nonneg (by linarith [ha_mem.2, htpi])]; linarith
          · have hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith, hhi⟩
            refine ⟨hφ, (hchar φ hφ).mpr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))⟩
      rw [hsub_ae]
      have h_inter0 :
          volume (Set.Icc (0 : ℝ) (a + t - 2 * Real.pi) ∩ Set.Icc (a - t) (2 * Real.pi)) = 0 := by
        have hsub_pt : Set.Icc (0 : ℝ) (a + t - 2 * Real.pi) ∩ Set.Icc (a - t) (2 * Real.pi) ⊆
            {a - t} := by
          intro x ⟨hx1, hx2⟩
          simp only [Set.mem_singleton_iff]
          linarith [hx1.2, hx2.1]
        exact measure_mono_null hsub_pt volume_singleton
      have hadd := measure_union_add_inter (μ := volume)
        (s := Set.Icc (0 : ℝ) (a + t - 2 * Real.pi)) (t := Set.Icc (a - t) (2 * Real.pi))
        measurableSet_Icc
      rw [h_inter0, add_zero] at hadd
      rw [hadd, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (by linarith) (by linarith [ha_mem.2, ht0])]
      congr 1; ring
  · -- Case 3: wraps below `0`: `[0, a + t] ∪ [2π + a - t, 2π]`
    push Not at h1
    have hsub_ae : Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist a φ ≤ t} =
        Set.Icc (0 : ℝ) (a + t) ∪ Set.Icc (2 * Real.pi + a - t) (2 * Real.pi) := by
      ext φ
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hφ, hd⟩
        rcases (hchar φ hφ).mp hd with h | h
        · exact Or.inl ⟨hφ.1, by linarith [(abs_le.mp h).1]⟩
        · rcases le_total a φ with hle | hle
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h; exact Or.inr ⟨by linarith, hφ.2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h; linarith [hφ.1]
      · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
        · have hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hlo, by linarith⟩
          exact ⟨hφ, (hchar φ hφ).mpr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))⟩
        · have hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ha_mem.1, htpi], hhi⟩
          refine ⟨hφ, (hchar φ hφ).mpr (Or.inr ?_)⟩
          rw [abs_of_nonpos (by linarith [ha_mem.1, htpi])]; linarith
    rw [hsub_ae]
    have h_inter0 :
        volume (Set.Icc (0 : ℝ) (a + t) ∩ Set.Icc (2 * Real.pi + a - t) (2 * Real.pi)) = 0 := by
      have hsub_pt : Set.Icc (0 : ℝ) (a + t) ∩ Set.Icc (2 * Real.pi + a - t) (2 * Real.pi) ⊆
          {a + t} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_singleton_iff]
        linarith [hx1.2, hx2.1]
      exact measure_mono_null hsub_pt volume_singleton
    have hadd := measure_union_add_inter (μ := volume)
      (s := Set.Icc (0 : ℝ) (a + t)) (t := Set.Icc (2 * Real.pi + a - t) (2 * Real.pi))
      measurableSet_Icc
    rw [h_inter0, add_zero] at hadd
    rw [hadd, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith [ha_mem.1, ht0]) (by linarith [ha_mem.1, htpi])]
    congr 1; ring

/-- **One-shot Fubini formula for radial-angle regions**:
for `0 < R`, `0 < α`, `0 ≤ r₀ ≤ R`, `φ₀ : ℝ`, and measurable `g : ℝ → ℝ` with
`0 ≤ g r ≤ π` on `[r₀, R]`,
`(hrgPointMeasure R α).real {p | InDisk R p ∧ r₀ ≤ p.r ∧ angularDist φ₀ p.φ ≤ g p.r} =
  2 * ∫ r in Icc r₀ R, g r * hrgDensity R α r`. -/
theorem hrgPointMeasure_real_radial_angle {R α r₀ : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (_hr₀R : r₀ ≤ R) (φ₀ : ℝ) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bounds : ∀ r ∈ Set.Icc r₀ R, 0 ≤ g r ∧ g r ≤ Real.pi) :
    (hrgPointMeasure R α).real {p | InDisk R p ∧ r₀ ≤ p.r ∧ angularDist φ₀ p.φ ≤ g p.r} =
      2 * ∫ r in Set.Icc r₀ R, g r * hrgDensity R α r := by
  have := isProbabilityMeasure_hrgRadialMeasure hR hα
  have := isProbabilityMeasure_hrgAngleMeasure
  have := isProbabilityMeasure_hrgPointMeasure hR hα
  let A : Set PolarPoint := {p | InDisk R p ∧ r₀ ≤ p.r ∧ angularDist φ₀ p.φ ≤ g p.r}
  let B : Set (ℝ × ℝ) := polarMeasurableEquiv.symm ⁻¹' A
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ R} :=
      (measurableSet_Ici.preimage measurable_fst).inter
        (measurableSet_Iic.preimage measurable_fst)
    have h2 : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.2 ∧ x.2 ≤ 2 * Real.pi} :=
      (measurableSet_Ici.preimage measurable_snd).inter
        (measurableSet_Iic.preimage measurable_snd)
    have h3 : MeasurableSet {x : ℝ × ℝ | r₀ ≤ x.1} :=
      measurableSet_Ici.preimage measurable_fst
    have h4 : MeasurableSet {x : ℝ × ℝ | angularDist φ₀ x.2 ≤ g x.1} :=
      measurableSet_le (measurable_angularDist measurable_const measurable_snd)
        (hg_meas.comp measurable_fst)
    convert (h1.inter h2).inter (h3.inter h4) using 1
    ext ⟨r, φ⟩
    simp only [B, A, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, inDisk_iff,
      polarMeasurableEquiv_symm_r, polarMeasurableEquiv_symm_φ]
    tauto
  have hmap : (hrgPointMeasure R α) A = ((hrgRadialMeasure R α).prod hrgAngleMeasure) B := by
    rw [hrgPointMeasure_eq_map, Measure.map_apply polarMeasurableEquiv.symm.measurable
      (polarMeasurableEquiv.symm.measurableSet_preimage.mp hB_meas)]
  -- Use `Measure.prod_apply hB_meas`!
  rw [Measure.real, hmap, Measure.prod_apply hB_meas]
  have hfiber : ∀ r ∈ Set.Icc r₀ R,
      hrgAngleMeasure (Prod.mk r ⁻¹' B) = ENNReal.ofReal (g r / Real.pi) := by
    intro r hr
    have hslice : Prod.mk r ⁻¹' B =
        Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {φ | angularDist φ₀ φ ≤ g r} := by
      ext φ
      simp only [B, A, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc,
        inDisk_iff, polarMeasurableEquiv_symm_r, polarMeasurableEquiv_symm_φ]
      exact ⟨fun ⟨⟨_, _, hφ1, hφ2⟩, _, hd⟩ => ⟨⟨hφ1, hφ2⟩, hd⟩,
        fun ⟨⟨hφ1, hφ2⟩, hd⟩ => ⟨⟨hr₀.trans hr.1, hr.2, hφ1, hφ2⟩, hr.1, hd⟩⟩
    have hslice_meas : MeasurableSet (Set.Icc (0 : ℝ) (2 * Real.pi) ∩
        {φ | angularDist φ₀ φ ≤ g r}) :=
      measurableSet_Icc.inter
        (measurableSet_le (measurable_angularDist measurable_const measurable_id) measurable_const)
    rw [hslice, hrgAngleMeasure_eq_smul, smul_apply, smul_eq_mul,
      Measure.restrict_apply hslice_meas,
      Set.inter_assoc, Set.inter_comm _ (Set.Icc 0 (2 * Real.pi)),
      ← Set.inter_assoc, Set.inter_self,
      volume_angularDist_le φ₀ (hg_bounds r hr).1 (hg_bounds r hr).2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne']
  have hfiber_zero : ∀ r ∉ Set.Icc r₀ R, hrgAngleMeasure (Prod.mk r ⁻¹' B) = 0 := by
    intro r hr
    have hempty : Prod.mk r ⁻¹' B = ∅ := by
      ext φ
      simp only [B, A, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        inDisk_iff, polarMeasurableEquiv_symm_r, polarMeasurableEquiv_symm_φ]
      intro ⟨⟨_, hrR, _, _⟩, hr0, _⟩
      exact hr ⟨hr0, hrR⟩
    rw [hempty, measure_empty]
  have hden_nn : ∀ r ∈ Set.Icc (0 : ℝ) R, 0 ≤ hrgRadialDensity R α r := by
    intro r hr
    simp_rw [hrgRadialDensity_eq_div]
    have hden_pos : 0 < cosh (α * R) - 1 := by
      linarith [Real.one_lt_cosh.mpr (mul_pos hα hR).ne']
    exact div_nonneg (mul_nonneg hα.le (sinh_nonneg_iff.mpr (mul_nonneg hα.le hr.1))) hden_pos.le
  rw [hrgRadialMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul volume
    (by
      have hcont : Continuous (hrgRadialDensity R α) := continuous_hrgRadialDensity R α
      exact (hcont.measurable.indicator measurableSet_Icc).ennreal_ofReal)
    (measurable_measure_prodMk_left hB_meas)]
  have hsplit : (∫⁻ r, ENNReal.ofReal (Set.indicator (Set.Icc 0 R) (hrgRadialDensity R α) r) *
        hrgAngleMeasure (Prod.mk r ⁻¹' B)) =
      ∫⁻ r in Set.Icc r₀ R, ENNReal.ofReal (hrgRadialDensity R α r * (g r / Real.pi)) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Icc r₀ R
    · have hr0R : r ∈ Set.Icc (0 : ℝ) R := ⟨hr₀.trans hr.1, hr.2⟩
      rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr0R, hfiber r hr,
        ENNReal.ofReal_mul (hden_nn r hr0R)]
    · rw [Set.indicator_of_notMem hr, hfiber_zero r hr, mul_zero]
  dsimp only [Pi.mul_apply]
  rw [hsplit]
  have hcont_rad : Continuous (hrgRadialDensity R α) := continuous_hrgRadialDensity R α
  have hint_prod : IntegrableOn (fun r => hrgRadialDensity R α r * (g r / Real.pi))
      (Set.Icc r₀ R) volume := by
    refine Integrable.mono' (g := fun r => hrgRadialDensity R α r)
      (hcont_rad.continuousOn.integrableOn_Icc)
      ((hcont_rad.measurable.mul (hg_meas.div_const Real.pi)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hnn := hden_nn r ⟨hr₀.trans hr.1, hr.2⟩
    have hg1 : g r / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (hg_bounds r hr).2
    have hg0 : 0 ≤ g r / Real.pi := div_nonneg (hg_bounds r hr).1 Real.pi_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg hnn hg0)]
    nlinarith
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Icc r₀ R)]
      fun r => hrgRadialDensity R α r * (g r / Real.pi) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (hden_nn r ⟨hr₀.trans hr.1, hr.2⟩)
      (div_nonneg (hg_bounds r hr).1 Real.pi_pos.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_ae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ae)]
  have hconst : ∀ r, hrgRadialDensity R α r * (g r / Real.pi) =
      2 * (g r * hrgDensity R α r) := fun r => by
    simp_rw [hrgDensity_eq_mul]
    field_simp [Real.pi_pos.ne']
  simp_rw [hconst]
  rw [integral_const_mul]

/-- Exact radial-disk measure `μ(B_O(r)) = (cosh(α r) - 1) / (cosh(α R) - 1)`. -/
theorem hrgPointMeasure_real_disk {R α r : ℝ} (hR : 0 < R) (hα : 0 < α) (hr : 0 ≤ r)
    (hrR : r ≤ R) :
    (hrgPointMeasure R α).real {p | InDisk R p ∧ p.r ≤ r} =
      (cosh (α * r) - 1) / (cosh (α * R) - 1) := by
  have := isProbabilityMeasure_hrgPointMeasure hR hα
  -- Complement of `{p | InDisk R p ∧ r < p.r}`? Even simpler: integrate `g = π` on `[0, r]`!
  -- Wait: `r₀ = 0`, `R' = r`! Or just compute `1 - μ({p | InDisk R p ∧ r ≤ p.r})`:
  have hcompl := hrgPointMeasure_real_radial_angle hR hα hr hrR (0 : ℝ) measurable_const
    (g := fun _ => Real.pi) (fun _ _ => ⟨Real.pi_pos.le, le_rfl⟩)
  have hfull := hrgPointMeasure_real_radial_angle hR hα le_rfl hR.le (0 : ℝ) measurable_const
    (g := fun _ => Real.pi) (fun _ _ => ⟨Real.pi_pos.le, le_rfl⟩)
  have hset_sub : ∀ r₀, 0 ≤ r₀ → r₀ ≤ R →
      {p | InDisk R p ∧ r₀ ≤ p.r ∧ angularDist 0 p.φ ≤ Real.pi} = {p | InDisk R p ∧ r₀ ≤ p.r} := by
    intro r₀ _ _
    ext p; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, angularDist_le_pi _ _⟩⟩
  rw [hset_sub r hr hrR] at hcompl
  rw [hset_sub 0 le_rfl hR.le] at hfull
  have hcont : Continuous (hrgRadialDensity R α) := continuous_hrgRadialDensity R α
  have hint_eq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ R →
      2 * ∫ x in Set.Icc a b, Real.pi * hrgDensity R α x =
        (cosh (α * b) - cosh (α * a)) / (cosh (α * R) - 1) := by
    intro a b ha hab hbR
    have hsimp : ∀ x, Real.pi * hrgDensity R α x = (1 / 2 : ℝ) * hrgRadialDensity R α x := by
      intro x; simp_rw [hrgDensity_eq_mul]; field_simp [Real.pi_pos.ne']
    simp_rw [hsimp]
    rw [integral_const_mul, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hden : 0 < cosh (α * R) - 1 := by linarith [Real.one_lt_cosh.mpr (mul_pos hα hR).ne']
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => cosh (α * t) / (cosh (α * R) - 1)) (hrgRadialDensity R α x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => cosh (α * t)) (α * sinh (α * x)) x := by
        convert (Real.hasDerivAt_cosh (α * x)).comp x ((hasDerivAt_id x).const_mul α) using 1
        · rfl
        · ring
      simpa [hrgRadialDensity_eq_div] using hd1.div_const (cosh (α * R) - 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
    ring
  -- `InDisk R p` has probability `1`, and `{p | InDisk R p ∧ p.r ≤ r} ∪ {p | InDisk R p ∧ r ≤ p.r}`
  -- intersects on `{p | p.r = r}` which has measure `0`!
  have h_eq_r : (hrgPointMeasure R α).real {p | InDisk R p ∧ p.r = r} = 0 := by
    have hsub : {p | InDisk R p ∧ p.r = r} ⊆
        polarMeasurableEquiv.symm '' (Set.Icc r r ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      intro p ⟨hp, hpr⟩
      exact ⟨(p.r, p.φ), ⟨⟨hpr.ge, hpr.le⟩, hp.2.2.1, hp.2.2.2⟩, by cases p; rfl⟩
    have hmeas0 : (hrgPointMeasure R α)
        (polarMeasurableEquiv.symm '' (Set.Icc r r ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) = 0 := by
      have := isProbabilityMeasure_hrgRadialMeasure hR hα
      have := isProbabilityMeasure_hrgAngleMeasure
      rw [hrgPointMeasure_eq_map, Measure.map_apply polarMeasurableEquiv.symm.measurable]
      · have hpre : polarMeasurableEquiv.symm ⁻¹' (polarMeasurableEquiv.symm ''
            (Set.Icc r r ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) =
            Set.Icc r r ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          Set.preimage_image_eq _ polarMeasurableEquiv.symm.injective
        rw [hpre, Measure.prod_prod]
        have hrad0 : hrgRadialMeasure R α (Set.Icc r r) = 0 := by
          rw [hrgRadialMeasure_eq_withDensity, withDensity_apply _ measurableSet_Icc,
            show Set.Icc r r = {r} from Set.Icc_self r, Measure.restrict_singleton,
            volume_singleton, zero_smul, lintegral_zero_measure]
        rw [hrad0, zero_mul]
      · exact polarMeasurableEquiv.symm.measurableSet_image.mpr
          (measurableSet_Icc.prod measurableSet_Icc)
    rw [Measure.real, measure_mono_null hsub hmeas0, ENNReal.toReal_zero]
  have hunion : {p | InDisk R p ∧ 0 ≤ p.r} =
      {p | InDisk R p ∧ p.r ≤ r} ∪ {p | InDisk R p ∧ r ≤ p.r} := by
    ext p; constructor
    · intro ⟨hp, _⟩
      rcases le_total p.r r with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact ⟨hp, hp.1⟩
  have hinter : {p | InDisk R p ∧ p.r ≤ r} ∩ {p | InDisk R p ∧ r ≤ p.r} =
      {p | InDisk R p ∧ p.r = r} := by
    ext p; constructor
    · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩; exact ⟨hp, le_antisymm h1 h2⟩
    · rintro ⟨hp, h⟩; exact ⟨⟨hp, h.le⟩, ⟨hp, h.ge⟩⟩
  have hA : MeasurableSet {p | InDisk R p} :=
    (measurableSet_Ici.preimage measurable_polarPoint_r).inter
      ((measurableSet_Iic.preimage measurable_polarPoint_r).inter
        ((measurableSet_Ici.preimage measurable_polarPoint_φ).inter
          (measurableSet_Iic.preimage measurable_polarPoint_φ)))
  have hm2 : MeasurableSet {p | InDisk R p ∧ r ≤ p.r} :=
    hA.inter (measurableSet_Ici.preimage measurable_polarPoint_r)
  have hadd := measureReal_union_add_inter (μ := hrgPointMeasure R α)
    (s := {p | InDisk R p ∧ p.r ≤ r}) hm2
  rw [← hunion, hinter, h_eq_r, add_zero, hfull, hcompl,
    hint_eq 0 R le_rfl hR.le le_rfl, hint_eq r R hr hrR le_rfl] at hadd
  have hden_ne : cosh (α * R) - 1 ≠ 0 := (by linarith [Real.one_lt_cosh.mpr (mul_pos hα hR).ne'])
  have : (hrgPointMeasure R α).real {p | InDisk R p ∧ p.r ≤ r} =
      (cosh (α * R) - cosh (α * 0)) / (cosh (α * R) - 1) -
      (cosh (α * R) - cosh (α * r)) / (cosh (α * R) - 1) := by linarith
  rw [this, mul_zero, Real.cosh_zero]
  field_simp [hden_ne]
  ring

/-! ### Density Bounds, Domination Probability, Neighborhood Measure, and Expected Arcs -/

private lemma cosh_mul_sub_one_eq (α R : ℝ) :
    cosh (α * R) - 1 = (1 / 2 : ℝ) * Real.exp (α * R) * (1 - Real.exp (-α * R)) ^ 2 := by
  rw [cosh_eq]
  have : Real.exp (-(α * R)) = Real.exp (α * R) * Real.exp (-α * R) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have : (1 : ℝ) = Real.exp (α * R) * Real.exp (-α * R) := by
    rw [← Real.exp_add]; simp [mul_comm]
  linarith

/-- Upper bound on `hrgDensity R α r` valid for ALL `r : ℝ`. -/
lemma hrgDensity_le {R α r : ℝ} (hR : 0 < R) (hα : 0 < α) :
    hrgDensity R α r ≤
      (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) / (1 - Real.exp (-α * R)) ^ 2 := by
  have h1 : Real.exp (-α * R) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden_pos : 0 < 1 - Real.exp (-α * R) := by linarith
  have hden_eq := cosh_mul_sub_one_eq α R
  have hnum_eq : sinh (α * r) = (1 / 2 : ℝ) * Real.exp (α * r) * (1 - Real.exp (-2 * α * r)) := by
    rw [sinh_eq]
    have : Real.exp (-(α * r)) = Real.exp (α * r) * Real.exp (-2 * α * r) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hfac : hrgDensity R α r = (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) *
      ((1 - Real.exp (-2 * α * r)) / (1 - Real.exp (-α * R)) ^ 2) := by
    simp_rw [hrgDensity_eq_div]
    rw [hnum_eq, hden_eq]
    have hexp : Real.exp (α * r) / Real.exp (α * R) = Real.exp (-α * (R - r)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [← hexp]
    have hne1 : Real.exp (α * R) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : (1 - Real.exp (-α * R)) ^ 2 ≠ 0 := (sq_pos_of_pos hden_pos).ne'
    field_simp [Real.pi_pos.ne', hne1, hne2]
  rw [hfac, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-2 * α * r)])

/-- Exact multiplicative bounds on `hrgDensity R α r` for `R / 2 ≤ r`:
`α / (2π) * e^{-α(R-r)} * (1 - e^{-α R}) ≤ f(r) ≤ α / (2π) * e^{-α(R-r)} / (1 - e^{-α R})^2`. -/
lemma hrgDensity_bounds {R α r : ℝ} (hR : 0 < R) (hα : 0 < α) (hr : R / 2 ≤ r) :
    (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) * (1 - Real.exp (-α * R)) ≤
      hrgDensity R α r ∧
    hrgDensity R α r ≤
      (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) / (1 - Real.exp (-α * R)) ^ 2 := by
  have h1 : Real.exp (-α * R) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden_pos : 0 < 1 - Real.exp (-α * R) := by linarith
  have hden_eq := cosh_mul_sub_one_eq α R
  have hnum_eq : sinh (α * r) = (1 / 2 : ℝ) * Real.exp (α * r) * (1 - Real.exp (-2 * α * r)) := by
    rw [sinh_eq]
    have : Real.exp (-(α * r)) = Real.exp (α * r) * Real.exp (-2 * α * r) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hfac : hrgDensity R α r = (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) *
      ((1 - Real.exp (-2 * α * r)) / (1 - Real.exp (-α * R)) ^ 2) := by
    simp_rw [hrgDensity_eq_div]
    rw [hnum_eq, hden_eq]
    have hexp : Real.exp (α * r) / Real.exp (α * R) = Real.exp (-α * (R - r)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [← hexp]
    have hne1 : Real.exp (α * R) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : (1 - Real.exp (-α * R)) ^ 2 ≠ 0 := (sq_pos_of_pos hden_pos).ne'
    field_simp [Real.pi_pos.ne', hne1, hne2]
  rw [hfac]
  have h2r : Real.exp (-2 * α * r) ≤ Real.exp (-α * R) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hnn : 0 ≤ (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) := by positivity
  constructor
  · have hbr : 1 - Real.exp (-α * R) ≤
    (1 - Real.exp (-2 * α * r)) / (1 - Real.exp (-α * R)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hden_pos)]
      have hcube : (1 - Real.exp (-α * R)) ^ 3 ≤ 1 - Real.exp (-α * R) := by
        have hle1 : 1 - Real.exp (-α * R) ≤ 1 := by linarith [Real.exp_pos (-α * R)]
        nlinarith [sq_nonneg (1 - Real.exp (-α * R))]
      nlinarith
    exact mul_le_mul_of_nonneg_left hbr hnn
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-2 * α * r)])

/-- Private helper computing the exact main-term integral for
`domination_probability_asymptotic`. -/
private lemma domination_main_integral {R α r₀ : ℝ} (hα_lo : 1 / 2 < α) (hr₀R : r₀ ≤ R) :
    2 * ∫ r in Set.Icc r₀ R,
        2 * (Real.exp (-r₀ / 2) - Real.exp (-r / 2)) *
          ((α / (2 * Real.pi)) * Real.exp (-α * (R - r))) =
      (2 / Real.pi) * Real.exp (-r₀ / 2) * (1 - Real.exp (-α * (R - r₀))) -
      (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) *
        (1 - Real.exp (-(α - 1 / 2) * (R - r₀))) := by
  let M : ℝ → ℝ := fun r =>
    2 * (Real.exp (-r₀ / 2) - Real.exp (-r / 2)) * ((α / (2 * Real.pi)) * Real.exp (-α * (R - r)))
  have hcont_M : Continuous M := by dsimp only [M]; fun_prop
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₀R]
  let F : ℝ → ℝ := fun t =>
    (1 / Real.pi) * Real.exp (-r₀ / 2) * Real.exp (-α * (R - t)) -
    (α / ((α - 1 / 2) * Real.pi)) * Real.exp (-α * R + (α - 1 / 2) * t)
  have hF_deriv : ∀ t ∈ Set.uIcc r₀ R, HasDerivAt F (M t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.exp (-α * (R - s))) (α * Real.exp (-α * (R - t))) t := by
      convert (Real.hasDerivAt_exp _).comp t
        (((hasDerivAt_id t).const_sub R).const_mul (-α)) using 1
      · rfl
      · dsimp only [id]; ring
    have h2 : HasDerivAt (fun s => Real.exp (-α * R + (α - 1 / 2) * s))
        ((α - 1 / 2) * Real.exp (-α * R + (α - 1 / 2) * t)) t := by
      convert (Real.hasDerivAt_exp _).comp t
        (((hasDerivAt_id t).const_mul (α - 1 / 2)).const_add (-α * R)) using 1
      · rfl
      · dsimp only [id]; ring
    have hsub := (h1.const_mul ((1 / Real.pi) * Real.exp (-r₀ / 2))).sub
      (h2.const_mul (α / ((α - 1 / 2) * Real.pi)))
    convert hsub using 1
    dsimp only [M]
    have hαh : α - 1 / 2 ≠ 0 := by linarith
    have h2α : α * 2 - 1 ≠ 0 := by linarith
    have hexp : Real.exp (-α * R + (α - 1 / 2) * t) =
        Real.exp (-t / 2) * Real.exp (-α * (R - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : α / ((α - 1 / 2) * Real.pi) * (α - 1 / 2) = α / Real.pi := by
      field_simp [Real.pi_pos.ne', hαh, h2α]
    rw [hexp, ← mul_assoc, ← mul_assoc (α / ((α - 1 / 2) * Real.pi)), hcancel]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_M.intervalIntegrable _ _)]
  dsimp only [F]
  have h1 : Real.exp (-α * (R - R)) = 1 := by simp
  have h2 : Real.exp (-α * R + (α - 1 / 2) * R) = Real.exp (-R / 2) := by congr 1; ring
  have h3 : Real.exp (-α * R + (α - 1 / 2) * r₀) =
      Real.exp (-R / 2) * Real.exp (-(α - 1 / 2) * (R - r₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3]
  have hαh : α - 1 / 2 ≠ 0 := by linarith
  have h2α : α * 2 - 1 ≠ 0 := by linarith
  field_simp [Real.pi_pos.ne', hαh, h2α]
  ring

/-- Private helper bounding the fixed-`R` domination probability error. -/
private lemma domination_probability_bound_fixed {R α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hR8 : 8 ≤ R) {u : PolarPoint} (hu : InDisk R u) (hur : R / 2 ≤ u.r) :
    |(hrgPointMeasure R α).real (domArea R u) -
      (2 / Real.pi) * Real.exp (-u.r / 2) * (1 - Real.exp (-α * (R - u.r)))| ≤
      (32 + 2 * α / (α - 1 / 2)) * Real.exp (-R / 2) := by
  have hR_pos : 0 < R := by linarith
  have hα_pos : 0 < α := by linarith
  have hu_pos : 0 < u.r := by linarith
  have hD_eq : domArea R u =
      {p | InDisk R p ∧ u.r ≤ p.r ∧ angularDist u.φ p.φ ≤ maxAngle R u.r R - maxAngle R p.r R} := by
    ext p
    by_cases hp : InDisk R p
    · simp only [Set.mem_ofPred_eq, hp, true_and]
      exact mem_domArea_iff hR_pos hu hu_pos hp
    · simp [mem_domArea_iff_forall, hp]
  have hg_meas : Measurable fun r => maxAngle R u.r R - maxAngle R r R := by
    simp_rw [maxAngle_eq_ite]
    refine measurable_const.sub ?_
    refine Measurable.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
      measurable_const ?_
    fun_prop
  have hg_bounds : ∀ r ∈ Set.Icc u.r R,
      0 ≤ maxAngle R u.r R - maxAngle R r R ∧ maxAngle R u.r R - maxAngle R r R ≤ Real.pi := by
    intro r hr
    refine ⟨?_, by linarith [maxAngle_le_pi R u.r R, maxAngle_nonneg R r R]⟩
    have hsub_nn : maxAngle R r R ≤ maxAngle R u.r R := by
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · exact le_rfl
      · simp_rw [maxAngle_eq_ite]
        rw [ite_eq_right (fun _ => by linarith), ite_eq_right (fun _ => by linarith)]
        refine Real.arccos_le_arccos ?_
        have hs1 : 0 < sinh u.r := sinh_pos_iff.mpr hu_pos
        have hs2 : 0 < sinh r := sinh_pos_iff.mpr (hu_pos.trans hlt)
        have hsR : 0 < sinh R := sinh_pos_iff.mpr hR_pos
        rw [div_le_div_iff₀ (mul_pos hs1 hsR) (mul_pos hs2 hsR)]
        have hfact : (cosh r - 1) * sinh u.r - (cosh u.r - 1) * sinh r =
            2 * sinh (r / 2) * sinh (u.r / 2) * 2 * sinh ((r - u.r) / 2) := by
          have hc1 : cosh u.r - 1 = 2 * sinh (u.r / 2) ^ 2 := by
            have := Real.cosh_two_mul (u.r / 2); rw [show 2 * (u.r / 2) = u.r by ring] at this
            nlinarith [Real.cosh_sq_sub_sinh_sq (u.r / 2)]
          have hc2 : cosh r - 1 = 2 * sinh (r / 2) ^ 2 := by
            have := Real.cosh_two_mul (r / 2); rw [show 2 * (r / 2) = r by ring] at this
            nlinarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
          have hs1' : sinh u.r = 2 * sinh (u.r / 2) * cosh (u.r / 2) := by
            have := Real.sinh_two_mul (u.r / 2); rwa [show 2 * (u.r / 2) = u.r by ring] at this
          have hs2' : sinh r = 2 * sinh (r / 2) * cosh (r / 2) := by
            have := Real.sinh_two_mul (r / 2); rwa [show 2 * (r / 2) = r by ring] at this
          have hsd : sinh ((r - u.r) / 2) =
              sinh (r / 2) * cosh (u.r / 2) - cosh (r / 2) * sinh (u.r / 2) := by
            rw [show (r - u.r) / 2 = r / 2 - u.r / 2 by ring, sinh_sub]
          rw [hc1, hc2, hs1', hs2', hsd]; ring
        have hnn : 0 ≤ (cosh r - 1) * sinh u.r - (cosh u.r - 1) * sinh r := by
          rw [hfact]
          have := sinh_nonneg_iff.mpr (show 0 ≤ u.r / 2 by linarith)
          have := sinh_nonneg_iff.mpr (show 0 ≤ r / 2 by linarith)
          have := sinh_nonneg_iff.mpr (show 0 ≤ (r - u.r) / 2 by linarith)
          positivity
        have hdiff : (cosh r * cosh R - cosh R) * (sinh u.r * sinh R) -
            (cosh u.r * cosh R - cosh R) * (sinh r * sinh R) =
            cosh R * sinh R * ((cosh r - 1) * sinh u.r - (cosh u.r - 1) * sinh r) := by ring
        have hnn_d : 0 ≤ cosh R * sinh R *
            ((cosh r - 1) * sinh u.r - (cosh u.r - 1) * sinh r) :=
          mul_nonneg (mul_nonneg (cosh_pos R).le hsR.le) hnn
        linarith
    linarith
  rw [hD_eq, hrgPointMeasure_real_radial_angle hR_pos hα_pos hu.1 hu.2.1 u.φ hg_meas hg_bounds]
  have he_aR_le : Real.exp (-α * R) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have : Real.exp (-α * R) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_neg] at this
    exact this.trans ((inv_le_iff_one_le_mul₀ (Real.exp_pos 4)).mpr (by linarith))
  have hinv_den : 1 / (1 - Real.exp (-α * R)) ^ 2 ≤ 1 + 4 * Real.exp (-α * R) := by
    have hpos : 0 < (1 - Real.exp (-α * R)) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (Real.exp (-α * R)), Real.exp_pos (-α * R)]
  have hcont_f : Continuous (hrgDensity R α) := by fun_prop
  have hcont_g : ContinuousOn (fun r => maxAngle R u.r R - maxAngle R r R) (Set.Icc u.r R) := by
    refine continuousOn_const.sub ?_
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hden_ne : sinh r * sinh R ≠ 0 :=
      (mul_pos (sinh_pos_iff.mpr hr_pos) (sinh_pos_iff.mpr hR_pos)).ne'
    have hEq : ∀ᶠ s in nhdsWithin r (Set.Icc u.r R),
        maxAngle R s R = Real.arccos ((cosh s * cosh R - cosh R) / (sinh s * sinh R)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hnot : ¬(s + R ≤ R) := by linarith [hs.1]
      simp only [maxAngle_eq_ite, hnot, ↓reduceIte]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq (by
      have hnot : ¬(r + R ≤ R) := by linarith
      simp only [maxAngle_eq_ite, hnot, ↓reduceIte])
    have hnum : ContinuousAt (fun s => cosh s * cosh R - cosh R) r := by fun_prop
    have hden : ContinuousAt (fun s => sinh s * sinh R) r := by fun_prop
    exact (Real.continuous_arccos.continuousAt.comp (hnum.div hden hden_ne)).continuousWithinAt
  have hint_lhs : IntegrableOn (fun r => (maxAngle R u.r R - maxAngle R r R) * hrgDensity R α r)
      (Set.Icc u.r R) volume :=
    (hcont_g.mul hcont_f.continuousOn).integrableOn_Icc
  let M : ℝ → ℝ := fun r =>
    2 * (Real.exp (-u.r / 2) - Real.exp (-r / 2)) * ((α / (2 * Real.pi)) * Real.exp (-α * (R - r)))
  have hcont_M : Continuous M := by dsimp only [M]; fun_prop
  have hint_M : IntegrableOn M (Set.Icc u.r R) volume := hcont_M.continuousOn.integrableOn_Icc
  have hM_int : 2 * ∫ r in Set.Icc u.r R, M r =
      (2 / Real.pi) * Real.exp (-u.r / 2) * (1 - Real.exp (-α * (R - u.r))) -
      (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) *
        (1 - Real.exp (-(α - 1 / 2) * (R - u.r))) :=
    domination_main_integral hα_lo hu.2.1
  let E : ℝ → ℝ := fun r =>
    ((24 * Real.exp (-3 * R / 4) + 8 * Real.exp (-u.r / 2) * Real.exp (-α * R)) *
      ((α / (2 * Real.pi)) * Real.exp (-α * (R - r))))
  have hcont_E : Continuous E := by dsimp only [E]; fun_prop
  have hint_E : IntegrableOn E (Set.Icc u.r R) volume := hcont_E.continuousOn.integrableOn_Icc
  have hpt : ∀ r ∈ Set.Icc u.r R,
      |(maxAngle R u.r R - maxAngle R r R) * hrgDensity R α r - M r| ≤ E r := by
    intro r hr
    have hr_ge : R / 2 ≤ r := hur.trans hr.1
    have hdens := hrgDensity_bounds hR_pos hα_pos hr_ge
    set f₀ := (α / (2 * Real.pi)) * Real.exp (-α * (R - r))
    have hf₀_nn : 0 ≤ f₀ := by positivity
    have hup : hrgDensity R α r ≤ f₀ * (1 + 4 * Real.exp (-α * R)) := by
      refine hdens.2.trans ?_
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left hinv_den hf₀_nn
      simpa only [one_div] using this
    have hf_le_2f₀ : hrgDensity R α r ≤ 2 * f₀ := by nlinarith
    have hf_nn : 0 ≤ hrgDensity R α r := by nlinarith [hdens.1]
    have hfd : |hrgDensity R α r - f₀| ≤ 4 * Real.exp (-α * R) * f₀ := by
      rw [abs_le]
      exact ⟨by nlinarith [hdens.1, Real.exp_pos (-α * R)], by nlinarith⟩
    set δ := maxAngle R u.r R - maxAngle R r R
    set δ₀ := 2 * (Real.exp (-u.r / 2) - Real.exp (-r / 2))
    have hδd : |δ - δ₀| ≤ 12 * Real.exp (-3 * R / 4) := by
      have hda := domination_angle_asymptotic (by linarith) (by linarith) hr.1 hr.2
      have he1 : Real.exp (-3 * u.r / 2) ≤ Real.exp (-3 * R / 4) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (-3 * r / 2) ≤ Real.exp (-3 * R / 4) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hδ₀_nn : 0 ≤ δ₀ := by
      have : Real.exp (-r / 2) ≤ Real.exp (-u.r / 2) := Real.exp_le_exp.mpr (by linarith [hr.1])
      dsimp only [δ₀]; linarith
    have hδ₀_le : δ₀ ≤ 2 * Real.exp (-u.r / 2) := by
      dsimp only [δ₀]; linarith [Real.exp_pos (-r / 2)]
    have hsplit : δ * hrgDensity R α r - M r =
        (δ - δ₀) * hrgDensity R α r + δ₀ * (hrgDensity R α r - f₀) := by
      dsimp only [M, δ₀, f₀]; ring
    rw [hsplit]
    calc |(δ - δ₀) * hrgDensity R α r + δ₀ * (hrgDensity R α r - f₀)|
        ≤ |(δ - δ₀) * hrgDensity R α r| + |δ₀ * (hrgDensity R α r - f₀)| := abs_add_le _ _
      _ = |δ - δ₀| * hrgDensity R α r + δ₀ * |hrgDensity R α r - f₀| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hf_nn, abs_of_nonneg hδ₀_nn]
      _ ≤ (12 * Real.exp (-3 * R / 4)) * (2 * f₀) +
            (2 * Real.exp (-u.r / 2)) * (4 * Real.exp (-α * R) * f₀) :=
            add_le_add (mul_le_mul hδd hf_le_2f₀ hf_nn (by positivity))
              (mul_le_mul hδ₀_le hfd (abs_nonneg _) (by positivity))
      _ = E r := by dsimp only [E, f₀]; ring
  have hdiff_int : |(2 * ∫ r in Set.Icc u.r R, (maxAngle R u.r R -
        maxAngle R r R) * hrgDensity R α r) -
      (2 * ∫ r in Set.Icc u.r R, M r)| ≤ 2 * ∫ r in Set.Icc u.r R, E r := by
    have hsub : (2 * ∫ r in Set.Icc u.r R, (maxAngle R u.r R - maxAngle R r R) * hrgDensity R α r) -
        (2 * ∫ r in Set.Icc u.r R, M r) =
        2 * ∫ r in Set.Icc u.r R, ((maxAngle R u.r R - maxAngle R r R) * hrgDensity R α r -
          M r) := by
      rw [← mul_sub, ← integral_sub hint_lhs hint_M]
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∫ r in Set.Icc u.r R, ((maxAngle R u.r R - maxAngle R r R) * hrgDensity R α r - M r)|
        ≤ ∫ r in Set.Icc u.r R, |(maxAngle R u.r R - maxAngle R r R) * hrgDensity R α r - M r| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ r in Set.Icc u.r R, E r :=
            setIntegral_mono_on (hint_lhs.sub hint_M).abs hint_E measurableSet_Icc hpt
  have hE_int : 2 * ∫ r in Set.Icc u.r R, E r ≤ 32 * Real.exp (-R / 2) := by
    have hbase : ∫ r in Set.Icc u.r R, (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) ≤
        1 / (2 * Real.pi) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2.1]
      have hd : ∀ t ∈ Set.uIcc u.r R,
          HasDerivAt (fun s => (1 / (2 * Real.pi)) * Real.exp (-α * (R - s)))
            ((α / (2 * Real.pi)) * Real.exp (-α * (R - t))) t := by
        intro t _
        have h1 : HasDerivAt (fun s => Real.exp (-α * (R - s))) (α * Real.exp (-α * (R -
          t))) t := by
          convert (Real.hasDerivAt_exp _).comp t
            (((hasDerivAt_id t).const_sub R).const_mul (-α)) using 1
          · rfl
          · dsimp only [id]; ring
        convert h1.const_mul (1 / (2 * Real.pi)) using 1; ring
      have hc : Continuous (fun s => (α / (2 * Real.pi)) * Real.exp (-α * (R - s))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
      have h1 : Real.exp (-α * (R - R)) = 1 := by simp
      rw [h1]
      have : 0 ≤ (1 / (2 * Real.pi)) * Real.exp (-α * (R - u.r)) := by positivity
      linarith
    have hE_eq : 2 * ∫ r in Set.Icc u.r R, E r =
        2 * (24 * Real.exp (-3 * R / 4) + 8 * Real.exp (-u.r / 2) * Real.exp (-α * R)) *
          ∫ r in Set.Icc u.r R, (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) := by
      dsimp only [E]
      rw [integral_const_mul, ← mul_assoc]
    rw [hE_eq]
    have h1 : Real.exp (-3 * R / 4) ≤ Real.exp (-R / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-u.r / 2) * Real.exp (-α * R) ≤ Real.exp (-R / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hcoef : 2 * (24 * Real.exp (-3 * R / 4) + 8 * Real.exp (-u.r / 2) * Real.exp (-α * R)) ≤
        64 * Real.exp (-R / 2) := by linarith
    have hpi : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      have := Real.two_le_pi
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc 2 * (24 * Real.exp (-3 * R / 4) + 8 * Real.exp (-u.r / 2) * Real.exp (-α * R)) *
          ∫ r in Set.Icc u.r R, (α / (2 * Real.pi)) * Real.exp (-α * (R - r))
        ≤ (64 * Real.exp (-R / 2)) * (1 / (2 * Real.pi)) :=
            mul_le_mul hcoef hbase
              (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (by positivity)
      _ ≤ (64 * Real.exp (-R / 2)) * (1 / 2) := mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = 32 * Real.exp (-R / 2) := by ring
  have hM_err : |(2 * ∫ r in Set.Icc u.r R, M r) -
      (2 / Real.pi) * Real.exp (-u.r / 2) * (1 - Real.exp (-α * (R - u.r)))| ≤
      (2 * α / (α - 1 / 2)) * Real.exp (-R / 2) := by
    rw [hM_int]
    have hsub : (2 / Real.pi) * Real.exp (-u.r / 2) * (1 - Real.exp (-α * (R - u.r))) -
        (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) *
          (1 - Real.exp (-(α - 1 / 2) * (R - u.r))) -
        (2 / Real.pi) * Real.exp (-u.r / 2) * (1 - Real.exp (-α * (R - u.r))) =
        -((2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) *
          (1 - Real.exp (-(α - 1 / 2) * (R - u.r)))) := by ring
    rw [hsub, abs_neg]
    have h1 : 0 ≤ 1 - Real.exp (-(α - 1 / 2) * (R - u.r)) := by
      have : Real.exp (-(α - 1 / 2) * (R - u.r)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hu.2.1])
      linarith
    have h2 : 1 - Real.exp (-(α - 1 / 2) * (R - u.r)) ≤ 1 := by
      linarith [Real.exp_pos (-(α - 1 / 2) * (R - u.r))]
    have hαh : 0 < α - 1 / 2 := by linarith
    rw [abs_of_nonneg (by positivity)]
    have hpi : 2 * α / ((α - 1 / 2) * Real.pi) ≤ 2 * α / (α - 1 / 2) := by
      rw [div_le_div_iff₀ (by positivity) hαh]
      have hmul : 0 < 2 * α * (α - 1 / 2) := by positivity
      have htwo := Real.two_le_pi
      have : 2 * α * (α - 1 / 2) * 1 ≤ 2 * α * (α - 1 / 2) * Real.pi :=
        mul_le_mul_of_nonneg_left (by linarith) hmul.le
      linarith
    calc (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) *
          (1 - Real.exp (-(α - 1 / 2) * (R - u.r)))
        ≤ (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-R / 2) := mul_one _
      _ ≤ (2 * α / (α - 1 / 2)) * Real.exp (-R / 2) :=
            mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
  have htot := (abs_sub_le _ (2 * ∫ r in Set.Icc u.r R, M r) _).trans
    (add_le_add (hdiff_int.trans hE_int) hM_err)
  linarith

/-- **Lemma `lem:domination-probability` (`hyperbolic_vertex_cover_arxiv.tex:524-565`)**:
for `α ∈ (1/2, 1)`, `kbar > 0`, and `u ∈ B_O(R)` with `R / 2 ≤ u.r ≤ R` (`R = hrgRadius kbar n`),
there exists a constant `C(α, kbar)` such that for all sufficiently large `n`,
`|(hrgPointMeasure R α).real (domArea R u) - (2 / π) * exp (-u.r / 2) * (1 - exp (-α * (R -
  u.r)))| ≤ C / n`. -/
theorem domination_probability_asymptotic {α kbar : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hκ : 0 < kbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let R := hrgRadius kbar n
      ∀ u : PolarPoint, InDisk R u → R / 2 ≤ u.r →
        |(hrgPointMeasure R α).real (domArea R u) -
          (2 / Real.pi) * Real.exp (-u.r / 2) * (1 - Real.exp (-α * (R - u.r)))| ≤ C / (n : ℝ) := by
  let C : ℝ := 100 * kbar * (α / (α - 1 / 2) + 1)
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  refine ⟨C, by positivity, ?_⟩
  have hR_tend : Tendsto (hrgRadius kbar) atTop atTop := by
    rw [show hrgRadius kbar = _ from funext (hrgRadius_eq_two_mul_log kbar)]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    refine Real.tendsto_log_atTop.comp ?_
    have : (fun n : ℕ => 8 * (n : ℝ) / (Real.pi * kbar)) =
        fun n : ℕ => (8 / (Real.pi * kbar)) * (n : ℝ) := by ext n; ring
    rw [this]
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [hR_tend.eventually_ge_atTop 8, eventually_ge_atTop 1] with n hR8 hn1
  intro R u hu hur
  have heR_half : Real.exp (-R / 2) = Real.pi * kbar / (8 * (n : ℝ)) := by
    have hpos_arg : 0 < 8 * (n : ℝ) / (Real.pi * kbar) := by positivity
    dsimp only [R, hrgRadius_eq_two_mul_log]
    rw [show -(2 * Real.log (8 * (n : ℝ) / (Real.pi * kbar))) / 2 =
        -Real.log (8 * (n : ℝ) / (Real.pi * kbar)) by ring, Real.exp_neg, Real.exp_log hpos_arg,
      inv_div]
  refine (domination_probability_bound_fixed hα_lo hα_hi hR8 hu hur).trans ?_
  rw [heR_half]
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hfac_le : Real.pi * kbar / (8 * (n : ℝ)) ≤ kbar / (2 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hkn : 0 < kbar * (2 * (n : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpi4 hkn.le
    linarith
  have hcoef_nn : 0 ≤ 32 + 2 * α / (α - 1 / 2) := by positivity
  calc (32 + 2 * α / (α - 1 / 2)) * (Real.pi * kbar / (8 * (n : ℝ)))
      ≤ (32 + 2 * α / (α - 1 / 2)) * (kbar / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac_le hcoef_nn
    _ ≤ C / (n : ℝ) := by
        dsimp only [C]
        rw [show (32 + 2 * α / (α - 1 / 2)) * (kbar / (2 * (n : ℝ))) =
            (16 + α / (α - 1 / 2)) * kbar / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [div_nonneg hα_pos.le hαh.le]) hn_pos.le

/-- Private helper for the lower bound in `neighborhood_measure_bounds`. -/
private lemma neighborhood_measure_lower_fixed {R α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hR8 : 8 ≤ R) {u : PolarPoint} (hu : InDisk R u) (hur : R / 2 ≤ u.r) :
    (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) -
      6 * (α / (α - 1 / 2)) * Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) ≤
      (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) := by
  have hR_pos : 0 < R := by linarith
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have hg_meas : Measurable fun x => maxAngle R u.r x := by
    simp_rw [maxAngle_eq_ite]
    refine Measurable.ite (measurableSet_le (measurable_const.add measurable_id) measurable_const)
      measurable_const ?_
    fun_prop
  let S₃ : Set PolarPoint :=
    {p | InDisk R p ∧ R - u.r / 2 ≤ p.r ∧ angularDist u.φ p.φ ≤ maxAngle R u.r p.r}
  have hS₃_sub : S₃ ⊆ hypBall u R ∩ {p | InDisk R p} := fun p ⟨hp, _, hang⟩ =>
    ⟨(hypDist_le_iff_angularDist_le_maxAngle hR_pos ⟨hu.1, hu.2.1⟩ ⟨hp.1, hp.2.1⟩).mpr hang, hp⟩
  refine le_trans ?_ (measureReal_mono hS₃_sub)
  rw [hrgPointMeasure_real_radial_angle hR_pos hα_pos (by linarith [hu.2.1]) (by linarith) u.φ
    hg_meas (fun x _ => ⟨maxAngle_nonneg R u.r x, maxAngle_le_pi R u.r x⟩)]
  let F_lo : ℝ → ℝ := fun x =>
    (1 - Real.exp (-R / 2)) ^ 2 * (α / Real.pi) * Real.exp ((R - u.r - x) / 2 - α * (R - x))
  have hcont_Flo : Continuous F_lo := by dsimp only [F_lo]; fun_prop
  have hcont_f : Continuous (hrgDensity R α) := by fun_prop
  have hint_S3 : IntegrableOn (fun x => maxAngle R u.r x * hrgDensity R α x)
      (Set.Icc (R - u.r / 2) R) volume := by
    refine Integrable.mono' (g := fun x => Real.pi * hrgDensity R α x)
      ((continuous_const.mul hcont_f).continuousOn.integrableOn_Icc)
      ((hg_meas.mul hcont_f.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hfn : 0 ≤ hrgDensity R α x := by
      simp_rw [hrgDensity_eq_div]
      have hden : 0 < cosh (α * R) - 1 := by
        linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR_pos).ne']
      exact mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hα_pos.le (sinh_nonneg_iff.mpr (by nlinarith [hx.1, hu.2.1])))
          hden.le)
    rw [Real.norm_of_nonneg (mul_nonneg (maxAngle_nonneg _ _ _) hfn)]
    exact mul_le_mul_of_nonneg_right (maxAngle_le_pi _ _ _) hfn
  have hpt_lo : ∀ x ∈ Set.Icc (R - u.r / 2) R, F_lo x ≤ maxAngle R u.r x * hrgDensity R α x := by
    intro x hx
    have h1 := maxAngle_ge_exp_of_ge hR_pos hur hu.2.1 hx.1 hx.2
    have h2 := (hrgDensity_bounds hR_pos hα_pos (r := x) (by linarith [hx.1, hu.2.1])).1
    have h3 : 1 - Real.exp (-R / 2) ≤ 1 - Real.exp (-α * R) := by
      have : Real.exp (-α * R) ≤ Real.exp (-R / 2) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hnn1 : 0 ≤ 1 - Real.exp (-R / 2) := by
      have : Real.exp (-R / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h2' : (α / (2 * Real.pi)) * Real.exp (-α * (R - x)) * (1 - Real.exp (-R / 2)) ≤
        hrgDensity R α x :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2
    have hmul := mul_le_mul h1 h2' (by positivity) (maxAngle_nonneg _ _ _)
    refine le_trans (le_of_eq ?_) hmul
    dsimp only [F_lo]
    have hexp : Real.exp ((R - u.r - x) / 2 - α * (R - x)) =
        Real.exp ((R - u.r - x) / 2) * Real.exp (-α * (R - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hint_le : 2 * ∫ x in Set.Icc (R - u.r / 2) R, F_lo x ≤
      2 * ∫ x in Set.Icc (R - u.r / 2) R, maxAngle R u.r x * hrgDensity R α x :=
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hcont_Flo.continuousOn.integrableOn_Icc hint_S3
        measurableSet_Icc hpt_lo) (by norm_num)
  refine le_trans ?_ hint_le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : R - u.r / 2 ≤ R)]
  let G_lo : ℝ → ℝ := fun t =>
    (1 - Real.exp (-R / 2)) ^ 2 * (α / ((α - 1 / 2) * Real.pi)) *
      Real.exp ((R - u.r - t) / 2 - α * (R - t))
  have hd_lo : ∀ t ∈ Set.uIcc (R - u.r / 2) R, HasDerivAt G_lo (F_lo t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.exp ((R - u.r - s) / 2 - α * (R - s)))
        ((α - 1 / 2) * Real.exp ((R - u.r - t) / 2 - α * (R - t))) t := by
      convert (Real.hasDerivAt_exp _).comp t
        ((((((hasDerivAt_id t).const_sub (R - u.r)).div_const (2 : ℝ)).sub
          (((hasDerivAt_id t).const_sub R).const_mul α)))) using 1
      · rfl
      · dsimp only [id, Pi.sub_apply]; ring
    convert h1.const_mul ((1 - Real.exp (-R / 2)) ^ 2 * (α / ((α - 1 / 2) * Real.pi))) using 1
    dsimp only [F_lo]
    have hcancel : (1 - Real.exp (-R / 2)) ^ 2 * (α / ((α - 1 / 2) * Real.pi)) * (α - 1 / 2) =
        (1 - Real.exp (-R / 2)) ^ 2 * (α / Real.pi) := by
      field_simp [hαh.ne', h2α, Real.pi_pos.ne']
    rw [← mul_assoc, hcancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_lo (hcont_Flo.intervalIntegrable _ _)]
  dsimp only [G_lo]
  have he1 : Real.exp ((R - u.r - R) / 2 - α * (R - R)) = Real.exp (-u.r / 2) := by congr 1; ring
  have he2 : Real.exp ((R - u.r - (R - u.r / 2)) / 2 - α * (R - (R - u.r / 2))) =
      Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * u.r / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1, he2]
  have hval : 2 * ((1 - Real.exp (-R / 2)) ^ 2 * (α / ((α -
    1 / 2) * Real.pi)) * Real.exp (-u.r / 2) -
      (1 - Real.exp (-R / 2)) ^ 2 * (α / ((α - 1 / 2) * Real.pi)) *
        (Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * u.r / 2))) =
      (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) *
        ((1 - Real.exp (-R / 2)) ^ 2 * (1 - Real.exp (-(α - 1 / 2) * u.r / 2))) := by ring
  rw [hval]
  set δ := Real.exp (-(α - 1 / 2) * R / 4)
  have hdecay1 : Real.exp (-R / 2) ≤ δ := Real.exp_le_exp.mpr (by nlinarith)
  have hdecay3 : Real.exp (-(α - 1 / 2) * u.r / 2) ≤ δ := Real.exp_le_exp.mpr (by nlinarith)
  have hprod_ge : 1 - 3 * δ ≤
      (1 - Real.exp (-R / 2)) ^ 2 * (1 - Real.exp (-(α - 1 / 2) * u.r / 2)) := by
    have hsq_ge : 1 - 2 * δ ≤ (1 - Real.exp (-R / 2)) ^ 2 := by
      have hsq : 1 - 2 * Real.exp (-R / 2) ≤ (1 - Real.exp (-R / 2)) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (-R / 2))]
      linarith
    have h1_ge : 1 - δ ≤ 1 - Real.exp (-(α - 1 / 2) * u.r / 2) := by linarith
    have hδ_nn : 0 ≤ δ := (Real.exp_pos _).le
    have hsq_le1 : (1 - Real.exp (-R / 2)) ^ 2 ≤ 1 := by
      have : Real.exp (-R / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : 0 ≤ Real.exp (-R / 2) := (Real.exp_pos _).le
      nlinarith
    have hsub_le : (1 - Real.exp (-R / 2)) ^ 2 * δ ≤ δ := by
      have := mul_le_mul_of_nonneg_right hsq_le1 hδ_nn; linarith
    calc 1 - 3 * δ = (1 - 2 * δ) - δ := by ring
      _ ≤ (1 - Real.exp (-R / 2)) ^ 2 - (1 - Real.exp (-R / 2)) ^ 2 * δ := by linarith
      _ = (1 - Real.exp (-R / 2)) ^ 2 * (1 - δ) := by ring
      _ ≤ (1 - Real.exp (-R / 2)) ^ 2 * (1 - Real.exp (-(α - 1 / 2) * u.r / 2)) :=
          mul_le_mul_of_nonneg_left h1_ge (sq_nonneg _)
  have hmain_pos : 0 ≤ (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left hprod_ge hmain_pos
  have hpi_ge1 : 2 * α / ((α - 1 / 2) * Real.pi) ≤ 2 * (α / (α - 1 / 2)) := by
    rw [show 2 * (α / (α - 1 / 2)) = 2 * α / (α - 1 / 2) by ring,
      div_le_div_iff₀ (by positivity) hαh]
    have hmul : 0 < 2 * α * (α - 1 / 2) := by positivity
    have htwo := Real.two_le_pi
    have : 2 * α * (α - 1 / 2) * 1 ≤ 2 * α * (α - 1 / 2) * Real.pi :=
      mul_le_mul_of_nonneg_left (by linarith) hmul.le
    linarith
  have hstep2 : 3 * ((2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) * δ) ≤
      6 * (α / (α - 1 / 2)) * Real.exp (-u.r / 2) * δ := by
    have hA := mul_le_mul_of_nonneg_right hpi_ge1
      (mul_nonneg (Real.exp_pos (-u.r / 2)).le (Real.exp_pos (-(α - 1 / 2) * R / 4)).le)
    linarith
  linarith

/-- Private helper for the upper bound in `neighborhood_measure_bounds`. -/
private lemma neighborhood_measure_upper_fixed {R α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hR8 : 8 ≤ R) {u : PolarPoint} (hu : InDisk R u) (hur : R / 2 ≤ u.r) :
    (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) ≤
      (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) +
        (2 + 8 * (α / (α - 1 / 2)) + 8 / (3 / 2 - α)) * Real.exp (-u.r / 2) *
          Real.exp (-(α - 1 / 2) * R / 4) := by
  have hR_pos : 0 < R := by linarith
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  have h32α : 0 < 3 / 2 - α := by linarith
  have h2α : α * 2 - 1 ≠ 0 := by linarith
  have h32α2 : 3 - α * 2 ≠ 0 := by linarith
  have hu_pos : 0 < u.r := by linarith
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have he_aR_le : Real.exp (-α * R) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have : Real.exp (-α * R) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_neg] at this
    exact this.trans ((inv_le_iff_one_le_mul₀ (Real.exp_pos 4)).mpr (by linarith))
  have hinv_den : 1 / (1 - Real.exp (-α * R)) ^ 2 ≤ 1 + 4 * Real.exp (-α * R) := by
    have hpos : 0 < (1 - Real.exp (-α * R)) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (Real.exp (-α * R)), Real.exp_pos (-α * R)]
  have hinv_le2 : 1 / (1 - Real.exp (-α * R)) ^ 2 ≤ 2 := by linarith
  have hdecay2 : Real.exp (-α * R) ≤ Real.exp (-(α - 1 / 2) * R / 4) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hdecay4 : Real.exp (-(α - 1 / 2) * u.r) ≤ Real.exp (-(α - 1 / 2) * R / 4) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hg_meas : Measurable fun x => maxAngle R u.r x := by
    simp_rw [maxAngle_eq_ite]
    refine Measurable.ite (measurableSet_le (measurable_const.add measurable_id) measurable_const)
      measurable_const ?_
    fun_prop
  let S₁ : Set PolarPoint := {p | InDisk R p ∧ p.r ≤ R - u.r}
  let S₂ : Set PolarPoint :=
    {p | InDisk R p ∧ R - u.r ≤ p.r ∧ angularDist u.φ p.φ ≤ maxAngle R u.r p.r}
  have hS_sub : hypBall u R ∩ {p | InDisk R p} ⊆ S₁ ∪ S₂ := by
    intro p ⟨hdist, hp⟩
    rcases le_total p.r (R - u.r) with hle | hge
    · exact Or.inl ⟨hp, hle⟩
    · exact Or.inr ⟨hp, hge,
        (hypDist_le_iff_angularDist_le_maxAngle hR_pos ⟨hu.1, hu.2.1⟩ ⟨hp.1, hp.2.1⟩).mp hdist⟩
  have hS_hi : (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) ≤
      (hrgPointMeasure R α).real S₁ + (hrgPointMeasure R α).real S₂ :=
    (measureReal_mono hS_sub).trans (measureReal_union_le S₁ S₂)
  have hS1_hi : (hrgPointMeasure R α).real S₁ ≤
      2 * Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) := by
    dsimp only [S₁]
    rw [hrgPointMeasure_real_disk hR_pos hα_pos (by linarith [hu.2.1]) (by linarith)]
    have hnum : cosh (α * (R - u.r)) - 1 ≤ (1 / 2 : ℝ) * Real.exp (α * (R - u.r)) := by
      rw [cosh_eq]
      have : Real.exp (-(α * (R - u.r))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.2.1])
      linarith
    have hden_eq := cosh_mul_sub_one_eq α R
    have hden_ge : (1 / 4 : ℝ) * Real.exp (α * R) ≤ cosh (α * R) - 1 := by
      rw [hden_eq]
      have : (1 / 2 : ℝ) ≤ (1 - Real.exp (-α * R)) ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (α * R)]
    have hfrac : (cosh (α * (R - u.r)) - 1) / (cosh (α * R) - 1) ≤ 2 * Real.exp (-α * u.r) := by
      rw [div_le_iff₀ (by linarith [Real.exp_pos (α * R)])]
      have heq : 2 * Real.exp (-α * u.r) * ((1 / 4 : ℝ) * Real.exp (α * R)) =
          (1 / 2 : ℝ) * Real.exp (α * (R - u.r)) := by
        have : Real.exp (-α * u.r) * Real.exp (α * R) = Real.exp (α * (R - u.r)) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      nlinarith [Real.exp_pos (-α * u.r)]
    have hexp_eq : Real.exp (-α * u.r) = Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * u.r) := by
      rw [← Real.exp_add]; congr 1; ring
    refine hfrac.trans ?_
    rw [hexp_eq]
    nlinarith [Real.exp_pos (-u.r / 2)]
  have hS2_hi : (hrgPointMeasure R α).real S₂ ≤
      (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) +
        (8 * (α / (α - 1 / 2)) + 8 / (3 / 2 - α)) * Real.exp (-u.r / 2) *
          Real.exp (-(α - 1 / 2) * R / 4) := by
    rw [hrgPointMeasure_real_radial_angle hR_pos hα_pos (by linarith [hu.2.1]) (by linarith) u.φ
      hg_meas (fun x _ => ⟨maxAngle_nonneg R u.r x, maxAngle_le_pi R u.r x⟩),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
    let F_hi : ℝ → ℝ := fun x =>
      ((1 / (1 - Real.exp (-α * R)) ^ 2) * (α / Real.pi)) *
        Real.exp ((R - u.r - x) / 2 - α * (R - x)) +
      ((4 * α / Real.pi) * Real.exp ((3 / 2 - α) * (R - x) - (3 / 2) * u.r))
    have hcont_Fhi : Continuous F_hi := by dsimp only [F_hi]; fun_prop
    have hcont_f : Continuous (hrgDensity R α) := by fun_prop
    have hint_S2 : IntegrableOn (fun x => maxAngle R u.r x * hrgDensity R α x)
        (Set.Ioc (R - u.r) R) volume := by
      refine Integrable.mono' (g := fun x => Real.pi * hrgDensity R α x)
        (((continuous_const.mul hcont_f).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self)
        ((hg_meas.mul hcont_f.measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hfn : 0 ≤ hrgDensity R α x := by
        simp_rw [hrgDensity_eq_div]
        have hden : 0 < cosh (α * R) - 1 := by
          linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR_pos).ne']
        exact mul_nonneg (by positivity)
          (div_nonneg (mul_nonneg hα_pos.le (sinh_nonneg_iff.mpr (by nlinarith [hx.1, hu.2.1])))
            hden.le)
      rw [Real.norm_of_nonneg (mul_nonneg (maxAngle_nonneg _ _ _) hfn)]
      exact mul_le_mul_of_nonneg_right (maxAngle_le_pi _ _ _) hfn
    have hpt_hi : ∀ x ∈ Set.Ioc (R - u.r) R, maxAngle R u.r x * hrgDensity R α x ≤ F_hi x := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1, hu.2.1]
      have h1 := maxAngle_le_exp hu_pos hu.2.1 hx_pos hx.2 (by linarith [hx.1])
      have h2 := hrgDensity_le hR_pos hα_pos (r := x)
      have hfn : 0 ≤ hrgDensity R α x := by
        simp_rw [hrgDensity_eq_div]
        have hden : 0 < cosh (α * R) - 1 := by
          linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR_pos).ne']
        exact mul_nonneg (by positivity)
          (div_nonneg (mul_nonneg hα_pos.le (sinh_nonneg_iff.mpr (by positivity))) hden.le)
      have hmul := mul_le_mul h1 h2 hfn (by positivity)
      refine hmul.trans ?_
      have he1 : Real.exp ((R - u.r - x) / 2) * Real.exp (-α * (R - x)) =
          Real.exp ((R - u.r - x) / 2 - α * (R - x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp ((R - u.r - x) / 2) * Real.exp (R - u.r - x) * Real.exp (-α * (R - x)) =
          Real.exp ((3 / 2 - α) * (R - x) - (3 / 2) * u.r) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hsplit : 2 * Real.exp ((R - u.r - x) / 2) * (1 + 2 * Real.exp (R - u.r - x)) *
          (α / (2 * Real.pi) * Real.exp (-α * (R - x)) / (1 - Real.exp (-α * R)) ^ 2) =
          (1 / (1 - Real.exp (-α * R)) ^ 2) * (α / Real.pi) *
            Real.exp ((R - u.r - x) / 2 - α * (R - x)) +
          (1 / (1 - Real.exp (-α * R)) ^ 2) * ((2 * α / Real.pi) *
            Real.exp ((3 / 2 - α) * (R - x) - (3 / 2) * u.r)) := by
        rw [← he1, ← he2]
        field_simp [Real.pi_pos.ne']
      rw [hsplit]
      dsimp only [F_hi]
      have hsecond : (1 / (1 - Real.exp (-α * R)) ^ 2) *
          ((2 * α / Real.pi) * Real.exp ((3 / 2 - α) * (R - x) - (3 / 2) * u.r)) ≤
          (4 * α / Real.pi) * Real.exp ((3 / 2 - α) * (R - x) - (3 / 2) * u.r) := by
        have hstep := mul_le_mul_of_nonneg_right hinv_le2
          (show 0 ≤ (2 * α / Real.pi) * Real.exp ((3 / 2 - α) * (R - x) -
            (3 / 2) * u.r) by positivity)
        exact hstep.trans (le_of_eq (by ring))
      linarith
    have hint_le : 2 * ∫ x in Set.Ioc (R - u.r) R, maxAngle R u.r x * hrgDensity R α x ≤
        2 * ∫ x in Set.Ioc (R - u.r) R, F_hi x :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hint_S2
          (hcont_Fhi.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          measurableSet_Ioc hpt_hi)
        (by norm_num)
    refine hint_le.trans ?_
    rw [← intervalIntegral.integral_of_le (by linarith : R - u.r ≤ R)]
    let G_hi : ℝ → ℝ := fun t =>
      (1 / (1 - Real.exp (-α * R)) ^ 2) * (α / ((α - 1 / 2) * Real.pi)) *
        Real.exp ((R - u.r - t) / 2 - α * (R - t)) -
      (4 * α / ((3 / 2 - α) * Real.pi)) * Real.exp ((3 / 2 - α) * (R - t) - (3 / 2) * u.r)
    have hd_hi : ∀ t ∈ Set.uIcc (R - u.r) R, HasDerivAt G_hi (F_hi t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => Real.exp ((R - u.r - s) / 2 - α * (R - s)))
          ((α - 1 / 2) * Real.exp ((R - u.r - t) / 2 - α * (R - t))) t := by
        convert (Real.hasDerivAt_exp _).comp t
          ((((((hasDerivAt_id t).const_sub (R - u.r)).div_const (2 : ℝ)).sub
            (((hasDerivAt_id t).const_sub R).const_mul α)))) using 1
        · rfl
        · dsimp only [id, Pi.sub_apply]; ring
      have h2 : HasDerivAt (fun s => Real.exp ((3 / 2 - α) * (R - s) - (3 / 2) * u.r))
          (-(3 / 2 - α) * Real.exp ((3 / 2 - α) * (R - t) - (3 / 2) * u.r)) t := by
        convert (Real.hasDerivAt_exp _).comp t
          (((((hasDerivAt_id t).const_sub R).const_mul (3 / 2 -
            α)).sub_const ((3 / 2) * u.r))) using 1
        · rfl
        · dsimp only [id]; ring
      have hcomb := (h1.const_mul ((1 / (1 - Real.exp (-α * R)) ^ 2) * (α / ((α -
        1 / 2) * Real.pi)))).sub
        (h2.const_mul (4 * α / ((3 / 2 - α) * Real.pi)))
      convert hcomb using 1
      dsimp only [F_hi]
      have hc1 : (1 / (1 - Real.exp (-α * R)) ^ 2) * (α / ((α - 1 / 2) * Real.pi)) * (α - 1 / 2) =
          (1 / (1 - Real.exp (-α * R)) ^ 2) * (α / Real.pi) := by
        field_simp [hαh.ne', h2α, Real.pi_pos.ne']
      have hc2 : 4 * α / ((3 / 2 - α) * Real.pi) * -(3 / 2 - α) = -(4 * α / Real.pi) := by
        field_simp [h32α.ne', h32α2, Real.pi_pos.ne']
      rw [← mul_assoc, hc1, ← mul_assoc (4 * α / ((3 / 2 - α) * Real.pi)), hc2]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_hi (hcont_Fhi.intervalIntegrable _ _)]
    dsimp only [G_hi]
    have he1 : Real.exp ((R - u.r - R) / 2 - α * (R - R)) = Real.exp (-u.r / 2) := by congr 1; ring
    have he2 : Real.exp ((R - u.r - (R - u.r)) / 2 - α * (R - (R - u.r))) =
        Real.exp (-α * u.r) := by congr 1; ring
    have he3 : Real.exp ((3 / 2 - α) * (R - R) - (3 / 2) * u.r) = Real.exp (-(3 / 2) * u.r) := by
      congr 1; ring
    have he4 : Real.exp ((3 / 2 - α) * (R - (R - u.r)) - (3 / 2) * u.r) =
        Real.exp (-α * u.r) := by congr 1; ring
    rw [he1, he2, he3, he4]
    have hterm1 : 2 * ((1 / (1 - Real.exp (-α * R)) ^ 2) * (α / ((α - 1 / 2) * Real.pi)) *
          (Real.exp (-u.r / 2) - Real.exp (-α * u.r))) ≤
        (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) +
          8 * (α / (α - 1 / 2)) * Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) := by
      have hsub_le : Real.exp (-u.r / 2) - Real.exp (-α * u.r) ≤ Real.exp (-u.r / 2) := by
        linarith [Real.exp_pos (-α * u.r)]
      have hstep1 : 2 * ((1 / (1 - Real.exp (-α * R)) ^ 2) * (α / ((α - 1 / 2) * Real.pi)) *
            (Real.exp (-u.r / 2) - Real.exp (-α * u.r))) ≤
          (1 + 4 * Real.exp (-α * R)) * ((2 * α / ((α -
            1 / 2) * Real.pi)) * Real.exp (-u.r / 2)) := by
        have hsub_nn : 0 ≤ Real.exp (-u.r / 2) - Real.exp (-α * u.r) := by
          have : Real.exp (-α * u.r) ≤ Real.exp (-u.r / 2) := Real.exp_le_exp.mpr (by nlinarith)
          linarith
        have ha : (1 / (1 - Real.exp (-α * R)) ^ 2) * (Real.exp (-u.r / 2) - Real.exp (-α * u.r)) ≤
            (1 + 4 * Real.exp (-α * R)) * Real.exp (-u.r / 2) :=
          mul_le_mul hinv_den hsub_le hsub_nn (by positivity)
        have hb := mul_le_mul_of_nonneg_left ha
          (show 0 ≤ 2 * α / ((α - 1 / 2) * Real.pi) by positivity)
        calc 2 * ((1 / (1 - Real.exp (-α * R)) ^ 2) * (α / ((α - 1 / 2) * Real.pi)) *
              (Real.exp (-u.r / 2) - Real.exp (-α * u.r)))
            = 2 * α / ((α - 1 / 2) * Real.pi) *
                ((1 / (1 - Real.exp (-α * R)) ^ 2) * (Real.exp (-u.r / 2) - Real.exp (-α * u.r))) :=
                by ring
          _ ≤ 2 * α / ((α - 1 / 2) * Real.pi) *
                ((1 + 4 * Real.exp (-α * R)) * Real.exp (-u.r / 2)) := hb
          _ = (1 + 4 * Real.exp (-α * R)) * ((2 * α / ((α - 1 / 2) * Real.pi)) *
                Real.exp (-u.r / 2)) := by ring
      have hpi_ge1 : 2 * α / ((α - 1 / 2) * Real.pi) ≤ 2 * (α / (α - 1 / 2)) := by
        rw [show 2 * (α / (α - 1 / 2)) = 2 * α / (α - 1 / 2) by ring,
          div_le_div_iff₀ (by positivity) hαh]
        have hmul : 0 < 2 * α * (α - 1 / 2) := by positivity
        have htwo := Real.two_le_pi
        have : 2 * α * (α - 1 / 2) * 1 ≤ 2 * α * (α - 1 / 2) * Real.pi :=
          mul_le_mul_of_nonneg_left (by linarith) hmul.le
        linarith
      have hA : 4 * Real.exp (-α * R) * ((2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2)) ≤
          8 * (α / (α - 1 / 2)) * Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) := by
        have hB := mul_le_mul hdecay2 hpi_ge1 (by positivity) (Real.exp_pos _).le
        have hC := mul_le_mul_of_nonneg_right hB (Real.exp_pos (-u.r / 2)).le
        linarith
      linarith
    have hterm2 : 2 * ((4 * α / ((3 / 2 - α) * Real.pi)) *
          (Real.exp (-α * u.r) - Real.exp (-(3 / 2) * u.r))) ≤
        (8 / (3 / 2 - α)) * Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) := by
      have hsub_le : Real.exp (-α * u.r) - Real.exp (-(3 / 2) * u.r) ≤ Real.exp (-α * u.r) := by
        linarith [Real.exp_pos (-(3 / 2) * u.r)]
      have hpi_c : 8 * α / ((3 / 2 - α) * Real.pi) ≤ 8 / (3 / 2 - α) := by
        rw [div_le_div_iff₀ (by positivity) h32α]
        have hmul : 0 < 8 * (3 / 2 - α) := by positivity
        have htwo := Real.two_le_pi
        have h1 : α ≤ Real.pi := by linarith
        have := mul_le_mul_of_nonneg_left h1 hmul.le
        linarith
      have hexp_eq : Real.exp (-α * u.r) = Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * u.r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : 2 * ((4 * α / ((3 / 2 - α) * Real.pi)) *
            (Real.exp (-α * u.r) - Real.exp (-(3 / 2) * u.r))) ≤
          (8 * α / ((3 / 2 - α) * Real.pi)) * Real.exp (-α * u.r) := by
        have hb := mul_le_mul_of_nonneg_left hsub_le
          (show 0 ≤ 8 * α / ((3 / 2 - α) * Real.pi) by positivity)
        calc 2 * ((4 * α / ((3 / 2 - α) * Real.pi)) *
              (Real.exp (-α * u.r) - Real.exp (-(3 / 2) * u.r)))
            = (8 * α / ((3 / 2 - α) * Real.pi)) *
                (Real.exp (-α * u.r) - Real.exp (-(3 / 2) * u.r)) := by ring
          _ ≤ (8 * α / ((3 / 2 - α) * Real.pi)) * Real.exp (-α * u.r) := hb
      refine h1.trans ?_
      rw [hexp_eq]
      have h2 := mul_le_mul hpi_c hdecay4 (Real.exp_pos _).le (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-u.r / 2)).le
      linarith
    linarith
  linarith

/-- **Gugelmann–Panagiotou–Peter Lemma 3.2 (proved under standard Lean axioms)**:
neighborhood measure bounds for `α ∈ (1/2, 1)`, `kbar > 0`, and `u ∈ B_O(R)` with `R / 2 ≤ u.r ≤
  R`. -/
theorem neighborhood_measure_bounds {α kbar : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hκ : 0 < kbar) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let R := hrgRadius kbar n
      ∀ u : PolarPoint, InDisk R u → R / 2 ≤ u.r →
        |(hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) -
          (2 * α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2)| ≤
          C * Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) := by
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  have h32α : 0 < 3 / 2 - α := by linarith
  let C : ℝ := 100 * (α / (α - 1 / 2) + 1 / (3 / 2 - α) + 1)
  refine ⟨C, by positivity, ?_⟩
  have hR_tend : Tendsto (hrgRadius kbar) atTop atTop := by
    rw [show hrgRadius kbar = _ from funext (hrgRadius_eq_two_mul_log kbar)]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    refine Real.tendsto_log_atTop.comp ?_
    have : (fun n : ℕ => 8 * (n : ℝ) / (Real.pi * kbar)) =
        fun n : ℕ => (8 / (Real.pi * kbar)) * (n : ℝ) := by ext n; ring
    rw [this]
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [hR_tend.eventually_ge_atTop 8] with n hR8
  intro R u hu hur
  have hlo := neighborhood_measure_lower_fixed hα_lo hα_hi hR8 hu hur
  have hhi := neighborhood_measure_upper_fixed hα_lo hα_hi hR8 hu hur
  rw [abs_le]
  have hprod_nn : 0 ≤ Real.exp (-u.r / 2) * Real.exp (-(α - 1 / 2) * R / 4) := by positivity
  constructor
  · have hC_ge : 6 * (α / (α - 1 / 2)) ≤ C := by
      dsimp only [C]
      linarith [div_nonneg hα_pos.le hαh.le, div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) h32α.le]
    have hmul := mul_le_mul_of_nonneg_right hC_ge hprod_nn
    linarith
  · have hC_ge : 2 + 8 * (α / (α - 1 / 2)) + 8 / (3 / 2 - α) ≤ C := by
      dsimp only [C]
      have h8 : (8 : ℝ) / (3 / 2 - α) = 8 * (1 / (3 / 2 - α)) := by ring
      rw [h8]
      linarith [div_nonneg hα_pos.le hαh.le, div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) h32α.le]
    have hmul := mul_le_mul_of_nonneg_right hC_ge hprod_nn
    linarith

/-- **Lemma `lem:expected-intersecting-arcs` (`hyperbolic_vertex_cover_arxiv.tex:689-730`)**:
for `0 < R`, `α ∈ (1/2, 1)`, and `R / 2 ≤ r ≤ R`,
`μ(A_r) ≤ (2α / ((1 - α) π (1 - e^{-α R})^2)) * e^{-(α - 1/2) R - (1 - α) r} *
  (1 - e^{-(1 - α)(R - r)} + 2 e^{-(2r - R)})`. -/
theorem expected_intersecting_arcs_le {R α r : ℝ} (hR : 0 < R) (hα_lo : 1 / 2 < α)
    (hα_hi : α < 1) (hr : R / 2 ≤ r) (hrR : r ≤ R) :
    (hrgPointMeasure R α).real (intersectingArcsArea R r) ≤
      (2 * α / ((1 - α) * Real.pi * (1 - Real.exp (-α * R)) ^ 2)) *
        Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
        (1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R))) := by
  have hα_pos : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have h3α : 0 < 3 - α := by linarith
  have hden_pos : 0 < 1 - Real.exp (-α * R) := by
    have : Real.exp (-α * R) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hg_meas : Measurable fun x => maxAngle R x x := by
    simp_rw [maxAngle_eq_ite]
    refine Measurable.ite (measurableSet_le (measurable_id.add measurable_id) measurable_const)
      measurable_const ?_
    fun_prop
  have hAr_eq : intersectingArcsArea R r =
      {p | InDisk R p ∧ r ≤ p.r ∧ angularDist 0 p.φ ≤ maxAngle R p.r p.r} := rfl
  rw [hAr_eq, hrgPointMeasure_real_radial_angle hR hα_pos (by linarith) hrR (0 : ℝ) hg_meas
    (fun x _ => ⟨maxAngle_nonneg R x x, maxAngle_le_pi R x x⟩)]
  -- Bound the integrand pointwise using `maxAngle_diag_le` and `hrgDensity_bounds`!
  let F : ℝ → ℝ := fun x =>
    (α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) *
      Real.exp (-((α - 1 / 2) * R)) *
      (Real.exp (-(1 - α) * x) + 2 * Real.exp R * Real.exp (-(3 - α) * x))
  have hcont_F : Continuous F := by dsimp only [F]; fun_prop
  have hcont_lhs : ContinuousOn (fun x => maxAngle R x x * hrgDensity R α x) (Set.Icc r R) := by
    have hcont_f : Continuous (hrgDensity R α) := by fun_prop
    refine ContinuousOn.mul ?_ hcont_f.continuousOn
    -- `maxAngle R x x = 2 * arcsin (sinh (R / 2) / sinh x)` on `[r, R]`, which is continuous!
    have hEq : ∀ x ∈ Set.Icc r R,
        maxAngle R x x = 2 * Real.arcsin (sinh (R / 2) / sinh x) := by
      intro x hx
      have hsin := sin_half_maxAngle_diag hR (hr.trans hx.1) hx.2
      have := Real.arcsin_sin (x := maxAngle R x x / 2)
        (by linarith [maxAngle_nonneg R x x, Real.pi_pos])
        (by linarith [maxAngle_le_pi R x x])
      rw [hsin] at this
      linarith
    refine ContinuousOn.congr ?_ hEq
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hden_ne : sinh x ≠ 0 := (sinh_pos_iff.mpr hx_pos).ne'
    exact (continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp
      (continuousAt_const.div Real.continuous_sinh.continuousAt hden_ne))).continuousWithinAt
  have hle_pt : ∀ x ∈ Set.Icc r R, maxAngle R x x * hrgDensity R α x ≤ F x := by
    intro x hx
    have h1 := maxAngle_diag_le hR (hr.trans hx.1) hx.2
    have h2 := (hrgDensity_bounds hR hα_pos (hr.trans hx.1)).2
    have hmul := mul_le_mul h1 h2 (by
      simp_rw [hrgDensity_eq_div]
      have hden : 0 < cosh (α * R) - 1 := by linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR).ne']
      exact mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hα_pos.le (sinh_nonneg_iff.mpr (by nlinarith [hx.1]))) hden.le))
      (by positivity)
    refine hmul.trans (le_of_eq ?_)
    dsimp only [F]
    have he1 : Real.exp ((R - 2 * x) / 2) * Real.exp (-α * (R - x)) =
        Real.exp (-((α - 1 / 2) * R)) * Real.exp (-(1 - α) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp ((R - 2 * x) / 2) * Real.exp (R - 2 * x) * Real.exp (-α * (R - x)) =
        Real.exp (-((α - 1 / 2) * R)) * (Real.exp R * Real.exp (-(3 - α) * x)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hne_pi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hne_d : (1 - Real.exp (-α * R)) ^ 2 ≠ 0 := (sq_pos_of_pos hden_pos).ne'
    calc 2 * Real.exp ((R - 2 * x) / 2) * (1 + 2 * Real.exp (R - 2 * x)) *
          (α / (2 * Real.pi) * Real.exp (-α * (R - x)) / (1 - Real.exp (-α * R)) ^ 2)
        = (α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) *
          (Real.exp ((R - 2 * x) / 2) * Real.exp (-α * (R - x)) +
            2 * (Real.exp ((R - 2 * x) / 2) * Real.exp (R - 2 * x) * Real.exp (-α * (R - x)))) := by
          field_simp [hne_pi, hne_d]
      _ = (α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) * Real.exp (-((α - 1 / 2) * R)) *
          (Real.exp (-(1 - α) * x) + 2 * Real.exp R * Real.exp (-(3 - α) * x)) := by
          rw [he1, he2]; ring
  have hint_le : 2 * ∫ x in Set.Icc r R, maxAngle R x x * hrgDensity R α x ≤
      2 * ∫ x in Set.Icc r R, F x :=
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_F.continuousOn.integrableOn_Icc
        measurableSet_Icc hle_pt)
      (by norm_num)
  refine hint_le.trans ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrR]
  -- Integrate `F` explicitly by FTC!
  let G : ℝ → ℝ := fun x =>
    (α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) * Real.exp (-((α - 1 / 2) * R)) *
      (-(1 / (1 - α)) * Real.exp (-(1 - α) * x) -
        (2 / (3 - α)) * Real.exp R * Real.exp (-(3 - α) * x))
  have hG_deriv : ∀ x ∈ Set.uIcc r R, HasDerivAt G (F x) x := by
    intro x _
    have hd1 : HasDerivAt (fun t => Real.exp (-(1 - α) * t))
        (-(1 - α) * Real.exp (-(1 - α) * x)) x := by
      convert (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (-(1 - α))) using 1
      · rfl
      · dsimp only [id]; ring
    have hd2 : HasDerivAt (fun t => Real.exp (-(3 - α) * t))
        (-(3 - α) * Real.exp (-(3 - α) * x)) x := by
      convert (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (-(3 - α))) using 1
      · rfl
      · dsimp only [id]; ring
    have hcomb := (hd1.const_mul (-(1 / (1 - α)))).sub
      (hd2.const_mul ((2 / (3 - α)) * Real.exp R))
    convert hcomb.const_mul
      ((α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) * Real.exp (-((α - 1 / 2) * R))) using 1
    dsimp only [F]
    have hc1 : -(1 / (1 - α)) * -(1 - α) = 1 := by field_simp [h1α.ne']
    have hc2 : (2 / (3 - α)) * Real.exp R * -(3 - α) = -(2 * Real.exp R) := by
      field_simp [h3α.ne']
    rw [← mul_assoc (-(1 / (1 - α))), hc1, one_mul,
      ← mul_assoc ((2 / (3 - α)) * Real.exp R), hc2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_F.intervalIntegrable _ _)]
  dsimp only [G]
  have h_eval :
      2 * ((α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) * Real.exp (-((α - 1 / 2) * R)) *
        (-(1 / (1 - α)) * Real.exp (-(1 - α) * R) -
          2 / (3 - α) * Real.exp R * Real.exp (-(3 - α) * R)) -
      (α / (Real.pi * (1 - Real.exp (-α * R)) ^ 2)) * Real.exp (-((α - 1 / 2) * R)) *
        (-(1 / (1 - α)) * Real.exp (-(1 - α) * r) -
          2 / (3 - α) * Real.exp R * Real.exp (-(3 - α) * r))) =
      (2 * α / ((1 - α) * Real.pi * (1 - Real.exp (-α * R)) ^ 2)) *
        Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
        (1 - Real.exp (-(1 - α) * (R - r)) +
          (2 * (1 - α) / (3 - α)) * Real.exp (-(2 * r - R)) *
            (1 - Real.exp (-(3 - α) * (R - r)))) := by
    have heA : Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) =
        Real.exp (-((α - 1 / 2) * R)) * Real.exp (-(1 - α) * r) := by
          rw [← Real.exp_add]; congr 1; ring
    have heB : Real.exp (-(1 - α) * r) * Real.exp (-(1 - α) * (R - r)) =
        Real.exp (-(1 - α) * R) := by rw [← Real.exp_add]; congr 1; ring
    have heC : Real.exp (-(1 - α) * r) * Real.exp (-(2 * r - R)) =
        Real.exp R * Real.exp (-(3 - α) * r) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have heD : Real.exp (-(1 - α) * r) * Real.exp (-(2 * r - R)) *
        Real.exp (-(3 - α) * (R - r)) = Real.exp R * Real.exp (-(3 - α) * R) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [heA]
    have hmul : Real.exp (-(1 - α) * r) *
        (1 - Real.exp (-(1 - α) * (R - r)) +
          2 * (1 - α) / (3 - α) * Real.exp (-(2 * r - R)) *
            (1 - Real.exp (-(3 - α) * (R - r)))) =
        Real.exp (-(1 - α) * r) - Real.exp (-(1 - α) * R) +
          2 * (1 - α) / (3 - α) *
            (Real.exp R * Real.exp (-(3 - α) * r) - Real.exp R * Real.exp (-(3 - α) * R)) := by
      calc _ = Real.exp (-(1 - α) * r) -
              Real.exp (-(1 - α) * r) * Real.exp (-(1 - α) * (R - r)) +
              2 * (1 - α) / (3 - α) *
                (Real.exp (-(1 - α) * r) * Real.exp (-(2 * r - R)) -
                  Real.exp (-(1 - α) * r) * Real.exp (-(2 * r - R)) *
                    Real.exp (-(3 - α) * (R - r))) := by ring
        _ = _ := by rw [heB, heD, heC]
    have hne_pi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hne_d : (1 - Real.exp (-α * R)) ^ 2 ≠ 0 := (sq_pos_of_pos hden_pos).ne'
    calc _ = (2 * α / ((1 - α) * Real.pi * (1 - Real.exp (-α * R)) ^ 2)) *
          Real.exp (-((α - 1 / 2) * R)) *
          (Real.exp (-(1 - α) * r) - Real.exp (-(1 - α) * R) +
            2 * (1 - α) / (3 - α) *
              (Real.exp R * Real.exp (-(3 - α) * r) - Real.exp R * Real.exp (-(3 - α) * R))) := by
          field_simp [hne_pi, hne_d, h1α.ne', h3α.ne']; ring
      _ = _ := by rw [← hmul]; ring
  rw [h_eval]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (2 * (1 - α) / (3 - α)) ≤ 2 := by
    rw [div_le_iff₀ h3α]; linarith
  have h2 : 1 - Real.exp (-(3 - α) * (R - r)) ≤ 1 := by linarith [Real.exp_pos (-(3 - α) * (R - r))]
  have h3 : 0 ≤ 1 - Real.exp (-(3 - α) * (R - r)) := by
    have : Real.exp (-(3 - α) * (R - r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have h4 : 2 * (1 - α) / (3 - α) * Real.exp (-(2 * r - R)) *
      (1 - Real.exp (-(3 - α) * (R - r))) ≤ 2 * Real.exp (-(2 * r - R)) := by
    have ha : 2 * (1 - α) / (3 - α) * (1 - Real.exp (-(3 - α) * (R - r))) ≤ 2 := by
      have hnn : 0 ≤ 2 * (1 - α) / (3 - α) := div_nonneg (mul_nonneg (by norm_num) h1α.le) h3α.le
      nlinarith
    nlinarith [Real.exp_pos (-(2 * r - R))]
  linarith

end Papers.arxiv_1904_12503
